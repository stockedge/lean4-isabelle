export function verifyGeneratedDatatypeClosure(text) {
  const declarationLines = text.split(/\r?\n/).filter(line => /^datatype bridge_data\d+\b/.test(line))
  const declared = new Set()
  for (const line of declarationLines) {
    const typeName = line.match(/^datatype (bridge_data\d+)\b/)?.[1]
    if (typeName) declared.add(typeName)
    for (const pattern of [/\bBridgeC\d+_\d+\b/g, /\bbridge_field\d+_\d+\b/g])
      for (const match of line.matchAll(pattern)) declared.add(match[0])
  }
  for (const pattern of [/\bbridge_data\d+\b/g, /\bBridgeC\d+_\d+\b/g, /\bbridge_field\d+_\d+\b/g]) {
    for (const match of text.matchAll(pattern)) {
      if (!declared.has(match[0])) return { ok: false, reason: `generated datatype identifier is undeclared: ${match[0]}` }
    }
  }
  return { ok: true }
}

export function assertGeneratedDatatypeClosure(text, label = 'generated theory') {
  const result = verifyGeneratedDatatypeClosure(text)
  if (!result.ok) throw new Error(`${label}: ${result.reason}`)
}
