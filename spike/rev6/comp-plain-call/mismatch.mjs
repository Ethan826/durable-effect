// Which invocations logged error 570. The SDK prints the id on the line that
// starts a record and "(570)" on a later line, so lines are grouped first.
export const mismatched = (text) => {
  const ids = new Set();
  let id = null;
  for (const line of text.split("\n")) {
    if (line.startsWith("[restate]")) id = line.match(/\[(inv_\w+)\]/)?.[1] ?? null;
    if (line.includes("(570)") && id) ids.add(id);
  }
  return ids;
};
