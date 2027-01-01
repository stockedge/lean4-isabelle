export function surveyHolTimeout({strictProofTerms=false,scope,group=[]}={}){
  return strictProofTerms || scope==='division' || group.some(item=>
    item.modularPower || item.interpretation || item.largeArithmetic) ? 180 : 35
}
