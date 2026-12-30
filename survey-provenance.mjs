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

export function separateGeneratedExtIff(sources, sourceText = '') {
  const generated = []
  const generatedKeys = new Set()
  const sourceLines = sourceText.split(/\r?\n/)
  for (const source of sources) {
    if (!source.name.endsWith('.ext_iff')) continue
    const parent = `${source.name.slice(0, -'.ext_iff'.length)}.ext`
    if (!sources.some(candidate => candidate.line === source.line && candidate.name === parent)) continue
    if (!sourceLines[source.line - 1]?.includes('@[ext]')) continue
    generated.push({ ...source, reason: 'same-line-ext-attribute-companion', derivedFrom: parent })
    generatedKeys.add(`${source.line}\0${source.name}`)
  }
  return { sources: sources.filter(source => !generatedKeys.has(`${source.line}\0${source.name}`)), generated }
}
