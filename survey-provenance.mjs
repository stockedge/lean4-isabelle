const exampleCommand = /^(\s*)((?:(?:#guard_msgs|set_option|open)\b.*?\bin\s*)*)((?:(?:public|private|protected|noncomputable|partial|unsafe)\s+)*)example\b/

export function surveyMapDeclarationName(line) {
  return line.match(/^l\d+ (.+?) #\[.*\] (?:true|false)$/)?.[1]
}

export function removeGeneratedSurveyLemmas(theory, mapLines, generatedNames) {
  const generated = new Set(generatedNames)
  const mapped = mapLines.map(line => ({ line, id: line.match(/^(l\d+) /)?.[1], name: surveyMapDeclarationName(line) }))
  if (mapped.some(row => !row.id || !row.name)) throw Error('cannot account for generated survey map line')
  const removedIds = new Set(mapped.filter(row => generated.has(row.name)).map(row => row.id))
  const pieces = theory.replace(/\nend\s*$/, '\n').split(/(?=^lemma l\d+:)/m)
  const header = pieces.shift()
  const blocks = pieces.filter(block => !removedIds.has(block.match(/^lemma (l\d+):/m)?.[1]))
  const foundIds = new Set(pieces.map(block => block.match(/^lemma (l\d+):/m)?.[1]).filter(Boolean))
  if ([...removedIds].some(id => !foundIds.has(id))) throw Error('generated survey lemma is absent from theory')
  return { theory: `${header}${blocks.join('')}end\n`, mapLines: mapped.filter(row => !generated.has(row.name)).map(row => row.line),
    removed: [...removedIds] }
}

export function rewriteSurveyExamples(source, candidates) {
  const lines = source.split(/\r?\n/)
  const selected = candidates.filter(([, kind]) => kind === 'example')
  let nextName = 0
  for (const [line] of selected) {
    const index = line - 1
    if (index < 0 || index >= lines.length) throw Error(`example line outside source: ${line}`)
    const match = exampleCommand.exec(lines[index])
    if (!match) throw Error(`cannot rewrite parser example at line ${line}`)
    const [, indent, wrappers, modifiers] = match
    const hasDefinitionModifier = /(?:^|\s)(?:noncomputable|partial|unsafe)\s/.test(modifiers)
    const generatedModifier = hasDefinitionModifier ? '' : 'noncomputable '
    const preserved = modifiers.includes('public') || modifiers.includes('private') || modifiers.includes('protected')
      ? modifiers + generatedModifier
      : modifiers || generatedModifier
    const name = `SurveyExample${++nextName}`
    lines[index] = lines[index].replace(exampleCommand,
      `${indent}${wrappers}${preserved}def ${name}`)
  }
  return lines.join('\n')
}

export function guardedDiagnosticCases(source, candidates) {
  const lines = source.split(/\r?\n/)
  const cases = []
  for (const [line, kind] of candidates) {
    if (!['theorem', 'lemma', 'example'].includes(kind)) continue
    const sameLine = lines[line - 1] || ''
    const ownGuard = /^\s*#guard_msgs(?:\s*\([^)]*\))?\s+in\b.*\b(?:theorem|lemma|example)\b/.test(sameLine)
      ? { line: line - 1, text: sameLine } : undefined
    const directGuard = ownGuard || guardForCommand(lines, line - 1)
    const mutualGuard = directGuard ? undefined : guardForMutualMember(lines, line - 1)
    const guard = directGuard || mutualGuard
    if (!guard) continue
    const expectedError = expectedErrorBeforeGuard(lines, guard.line)
    if (mutualGuard && expectedError) {
      const declarationName = (lines[line - 1] || '').match(/\b(?:theorem|lemma)\s+([^\s({:]+)/)?.[1]
      const diagnosticTarget = expectedError.match(/`([^`]+)`/)?.[1]
      if (!declarationName || !diagnosticTarget) continue
      if (declarationName !== diagnosticTarget) {
        cases.push({ line, kind, guardedBy: guard.line + 1, outcome: 'guarded-sibling-unverified',
          diagnosticTarget, expectedError })
        continue
      }
    }
    if (expectedError) {
      cases.push({ line, kind, guardedBy: guard.line + 1, outcome: 'expected-error', expectedError })
    } else {
      cases.push({ line, kind, guardedBy: guard.line + 1, outcome: 'guarded-unverified',
        guardMode: guard.text.trim() })
    }
  }
  return cases
}

function guardForCommand(lines, commandIndex) {
  let index = commandIndex - 1
  while (index >= 0) {
    const text = lines[index].trim()
    if (!text) { index--; continue }
    if (/^#guard_msgs(?:\s*\([^)]*\))?\s+in\s*$/.test(text)) return { line: index, text }
    if (/^(?:(?:variable|omit|include|set_option|open)\b.*\bin)\s*$/.test(text)) { index--; continue }
    return undefined
  }
}

function guardForMutualMember(lines, commandIndex) {
  for (let index = commandIndex - 1; index >= 0; index--) {
    if (/^\s*end\b/.test(lines[index])) return undefined
    if (!/^\s*mutual\s*$/.test(lines[index])) continue
    for (let prior = index - 1; prior >= 0; prior--) {
      const text = lines[prior].trim()
      if (!text) continue
      if (/^#guard_msgs(?:\s*\([^)]*\))?\s+in\s*$/.test(text)) return { line: prior, text }
      if (/^(?:(?:variable|omit|include|set_option|open)\b.*\bin)\s*$/.test(text)) continue
      return undefined
    }
    return undefined
  }
  return undefined
}

function expectedErrorBeforeGuard(lines, guardIndex) {
  let end = guardIndex - 1
  while (end >= 0 && lines[end].trim() === '') end--
  const inline = lines[end]?.match(/\/--?\s*error:\s*(.+?)\s*-\//)?.[1]
  if (inline) return inline
  if (end < 0 || lines[end].trim() !== '-/') return undefined
  let start = end - 1
  while (start >= 0 && lines[start].trim() !== '/--') start--
  if (start < 0) return undefined
  return lines.slice(start + 1, end).map(text => text.match(/^\s*error:\s*(.+)$/)?.[1]).find(Boolean)
}

export function separateGeneratedExtIff(sources, sourceText = '') {
  const generated = []
  const generatedKeys = new Set()
  const sourceLines = sourceText.split(/\r?\n/)
  for (const source of sources) {
    if (!source.name.endsWith('_iff')) continue
    const parent = source.name.slice(0, -'_iff'.length)
    if (!sources.some(candidate => candidate.line === source.line && candidate.name === parent)) continue
    const declaration = extDeclarationAt(sourceLines, source.line)
    if (declaration !== parent) continue
    generated.push({ ...source, reason: 'same-line-ext-attribute-companion', derivedFrom: parent })
    generatedKeys.add(`${source.line}\0${source.name}`)
  }
  return { sources: sources.filter(source => !generatedKeys.has(`${source.line}\0${source.name}`)), generated }
}

function extDeclarationAt(lines, line) {
  const sourceLine = lines[line - 1] || ''
  const attribute = sourceLine.match(/^\s*@\[ext([^\]]*)\]\s*(?:(?:public|private|protected|noncomputable|unsafe)\s+)*(theorem|lemma|structure|class)\s+([\p{L}_][\p{L}\p{N}_'.]*)/u)
  if (!attribute || !/^\s*(?:high\s*)?(?:\(iff\s*:=\s*true\))?\s*$/.test(attribute[1])) return undefined
  const [, , kind, shortName] = attribute
  const namespace = []
  for (const prior of lines.slice(0, line - 1)) {
    const start = prior.match(/^\s*namespace\s+([\p{L}_][\p{L}\p{N}_'.]*)\s*(?:--.*)?$/u)
    if (start) { namespace.push(start[1]); continue }
    const end = prior.match(/^\s*end(?:\s+([\p{L}_][\p{L}\p{N}_'.]*))?\s*(?:--.*)?$/u)
    if (end) {
      if (!end[1]) namespace.pop()
      else {
        const index = namespace.lastIndexOf(end[1])
        if (index >= 0) namespace.splice(index)
      }
    }
  }
  const fullName = shortName.startsWith('_root_.') ? shortName.slice('_root_.'.length) :
    [...namespace, shortName].filter(Boolean).join('.')
  return kind === 'structure' || kind === 'class' ? `${fullName}.ext` : fullName
}
