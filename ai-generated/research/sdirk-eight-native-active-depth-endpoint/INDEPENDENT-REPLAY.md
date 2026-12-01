# Independent build check

The exact 28-module source plan was regenerated and matched the frozen
DAG. In pinned Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`),
the fully cold attempt passed the earlier modules but hit the 30-second
per-file cap rebuilding the existing `RKCert.SDIRK6Elimination` ancestor.
This was a timeout, not an elaboration error.

A fresh projected build then rebuilt **all 14 modules from
`ScalarWordMoments` through the final endpoint** in their declared
order, using previously built released ancestors. The separately
compiled public consumer printed only `propext`, `Classical.choice`
and `Quot.sound` for all eight reviewed declarations, including
`HasOrder.seven_strict_edges`.
