// Stable full-survey partitioning. Legacy campaigns use their historical modulo
// layout; balanced-v1 is opt-in and keeps source indices/theory IDs unchanged.
export const balancedSurveyShardCount = 20
export const balancedSurveyLayout = 'balanced-v1'
export const dedicatedSurveyThreshold = 800

export function surveyShardAssignments(rows, shardCount, layout = 'modulo') {
  if (!Array.isArray(rows) || !Number.isSafeInteger(shardCount) || shardCount < 1)
    throw new Error('invalid survey partition input')
  const candidates = rows.map((row, index) => ({ index, file: row.file, weight: row.candidates?.length ?? 0 }))
    .filter(row => row.weight > 0)
  if (layout === 'modulo')
    return new Map(candidates.map(row => [row.file, row.index % shardCount]))
  if (layout !== balancedSurveyLayout || shardCount !== balancedSurveyShardCount)
    throw new Error(`unsupported survey layout ${layout} with ${shardCount} shards`)

  const heavy = candidates.filter(row => row.weight > dedicatedSurveyThreshold)
    .sort((a, b) => b.weight - a.weight || a.index - b.index)
  if (heavy.length >= shardCount) throw new Error('too many files for dedicated balanced shards')
  const assignment = new Map(heavy.map((row, shard) => [row.file, shard]))
  const loads = Array(shardCount).fill(0)
  for (const row of heavy) loads[assignment.get(row.file)] = row.weight
  const remaining = candidates.filter(row => row.weight <= dedicatedSurveyThreshold)
    .sort((a, b) => b.weight - a.weight || a.index - b.index)
  for (const row of remaining) {
    let shard = heavy.length
    for (let candidate = heavy.length + 1; candidate < shardCount; candidate++)
      if (loads[candidate] < loads[shard]) shard = candidate
    assignment.set(row.file, shard)
    loads[shard] += row.weight
  }
  return assignment
}
