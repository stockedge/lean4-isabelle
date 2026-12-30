export function adaptSurveyBatchWidth(width, { timedOut, groupSize }) {
  if (!Number.isSafeInteger(width) || width < 1 ||
      !Number.isSafeInteger(groupSize) || groupSize < 1) {
    throw new RangeError('survey batch widths must be positive safe integers')
  }
  if (!timedOut || width === 1 || groupSize === 1) return width
  return Math.min(width, Math.max(1, Math.floor(groupSize / 2)))
}

export function surveyBatchCompleted(exitCode) {
  return exitCode === 0
}
