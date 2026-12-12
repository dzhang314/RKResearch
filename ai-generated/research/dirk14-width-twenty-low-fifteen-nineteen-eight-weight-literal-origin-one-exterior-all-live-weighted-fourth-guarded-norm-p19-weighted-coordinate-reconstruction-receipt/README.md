# Exact weighted-coordinate bank reconstruction receipt

The one authorized invocation used immutable reconstruction
source manifest
`bb1a6cb31864d5ba02291ae34c174571121cd7434a5301b6343e446a8094e744`
and exact paired ledger manifest
`87ba3416c2ea5e20d557a97465347ed4854a246751b5061a02dcfda5e76cd93a`.
The evaluator source, exact 97 ledger files and complete
ordered dual ledger were independently validated.
No weighted-value rerun was needed to reconstruct this bank.

The process completed in 11.455 s under its 60 s cap, with
empty stderr. Both inverse transforms matched for each
of the five arrays. The independent re-evaluation at all
2,280 representative points matched all 11,400 coordinates.
Each resulting polynomial has measured degree 6360 in
characteristic 19. The five labels and individual coefficient
hashes, and the combined ordered bank hash, are in
`BANK.json`.

The literal reconstruction stdout is exactly the concatenation
of these files in order, with no additional separators:
`stdout-head.txt`, `S1.stdout`, `Sr.stdout`, `Su.stdout`, `Ssum.stdout`, `Sprod.stdout`, `stdout-tail.txt`.
It is 80,248 bytes, SHA-256
`109a67ac2a69bcfc9d377902f9a2d0800a132f972347d324cd69e9accc80315f`.
Each coordinate file is the full original polynomial record
including its label, degree, complete ascending coefficient
array, and terminating linefeed. The original empty stderr
is recorded exactly. Retain all source/pair links for replay.

No inverse in the simple-good CRT algebra, role recovery,
projective fifth test, degree sieve, or new exclusion has
been computed. This is an exact coefficient receipt only.
