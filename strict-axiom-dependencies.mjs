const builtinAxioms = new Set(['Classical.choice','propext','Quot.sound'])
const auditedReasons = new Set(['axiom-dependency','axiom-use-mismatch'])
const categories = ['sorryAx','builtin','custom','unknown']

export function classifyStrictAxiomDependency(name){
  if(typeof name!=='string'||name.trim().length===0)return 'unknown'
  if(name==='sorryAx')return 'sorryAx'
  if(builtinAxioms.has(name))return 'builtin'
  return 'custom'
}

export function summarizeStrictAxiomDependencies(markers){
  const summary={markerCounts:{'axiom-dependency':0,'axiom-use-mismatch':0},categories:{}}
  for(const category of categories)summary.categories[category]={references:0,
    byReason:{'axiom-dependency':0,'axiom-use-mismatch':0},names:new Map()}
  for(const marker of markers){
    if(!marker||!auditedReasons.has(marker.reason))continue
    summary.markerCounts[marker.reason]++
    if(!Array.isArray(marker.deps)||marker.deps.length===0){
      summary.categories.unknown.references++
      summary.categories.unknown.byReason[marker.reason]++
      const key=Array.isArray(marker.deps)?'<empty dependency list>':'<missing dependency list>'
      const names=summary.categories.unknown.names
      names.set(key,(names.get(key)||0)+1)
      continue
    }
    for(const name of marker.deps){
      const category=classifyStrictAxiomDependency(name)
      const key=typeof name==='string'&&name.trim().length?name:'<invalid dependency name>'
      const bucket=summary.categories[category]
      bucket.references++
      bucket.byReason[marker.reason]++
      bucket.names.set(key,(bucket.names.get(key)||0)+1)
    }
  }
  for(const category of categories){
    summary.categories[category].names=Object.fromEntries(
      [...summary.categories[category].names].sort(([left],[right])=>left<right?-1:left>right?1:0))
  }
  return summary
}
