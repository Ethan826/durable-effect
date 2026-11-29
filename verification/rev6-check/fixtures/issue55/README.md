Histories from issue #55, produced by the model at commit 61508a9 under
`{ limits: { readings: [0] } }`. Each file holds the program, the choice
path and the history (HISTORY.md format). Under revision 6's statements
as amended on 2026-11-29, none of them violates S13 or S15: in the S13
cases the SDK cancels the call when it observes the first cancel signal
(the history's `sdkIssue` event names it), and in the S15 cases the
executor cancels a call its fiber never awaited, at that fiber's exit.
