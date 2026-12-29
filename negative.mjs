export function rejectedFalse(name, theory, log) {
  const lines=theory.split(/\r?\n/)
  const index=lines.indexOf('lemma l0: "False"')
  if(index<0 || !/^\s+by\s/.test(lines[index+1]||'')) return false
  const failure='Failed to apply initial proof method (line '+(index+2)+' of "'
  return log.split(/\r?\n/).some(line=>line.includes(failure) && line.endsWith('/'+name+'.thy"):'))
}
