export function adaptSurveyBatchWidth(width, { timedOut, groupSize, consecutiveTimeouts = 1 }) {
  if (!Number.isSafeInteger(width) || width < 1 ||
      !Number.isSafeInteger(groupSize) || groupSize < 1 ||
      !Number.isSafeInteger(consecutiveTimeouts) || consecutiveTimeouts < 1) {
    throw new RangeError('survey batch widths must be positive safe integers')
  }
  if (!timedOut || consecutiveTimeouts < 2 || width === 1 || groupSize === 1) return width
  return Math.max(1, Math.floor(width / 2))
}

export function retryBatchEnd(items, start, widths, defaultWidth = 20) {
  if (!Number.isSafeInteger(start) || start < 0 || start >= items.length ||
      !Number.isSafeInteger(defaultWidth) || defaultWidth < 1) {
    throw new RangeError('retry batch start and width must be valid')
  }
  const file = items[start].r.file
  const adapted = widths.has(file)
  const width = widths.get(file) ?? defaultWidth
  let end = start
  while (end < items.length && end - start < width) {
    const nextFile = items[end].r.file
    if (adapted && nextFile !== file) break
    if (!adapted && widths.has(nextFile)) break
    end++
  }
  const batchFile = end - start === width && items.slice(start, end).every(item => item.r.file === file)
    ? file : null
  return { file: batchFile, end }
}

export function surveyBatchCompleted(exitCode) {
  return exitCode === 0
}
