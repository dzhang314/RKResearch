# All 40 exact boxed determinant tests, ordinary portable kernel

This is an Init-only arithmetic proof bank, no compiler axiom. A
three-layer cache checks exact equality of (1) literal constant
contact rows, (2) their denominator-cleared Cramer basis, and (3) the
four-by-four sampled cubic matrix before checking the two interval
nonzeros. The lookup proof transports these equalities back to
the *unmodified* exact portable determinant evaluator. No value
is trusted merely because a script printed it.

The 20 independent source leaves cover every ordered distinct pair
of actual fixed-grid indices 0 through 4 in both different scalar
chronologies (40 cases). Each proof uses ordinary `decide`.
The aggregate theorem `all_square_box_pairs` reports only
`[propext, Quot.sound]` on the pinned baseline. The matching
actual-root interval and branch transports are separate Mathlib modules.

Full bank checked on exact stock 4.36.0 from the pinned Lean release
611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9. The evaluator, generic
transfer, and original fine boxes are in the sibling rounded-interval
packet and separately portable on 4.34.1, 4.35.0, 4.36.0, and
4.37.0-rc1. This packet does not claim that the full generated bank
has run on all four. Mathlib is not needed for this bank.

Run from the repository root, allowing about two minutes on one core:

```bash
B=ai-generated/research/erk12-eighteen-native-qzero-square-bank
A=ai-generated/research/erk12-eighteen-native-qzero-rounded-interval/ERK12QZeroSquareArithmetic.lean
I=ai-generated/research/erk12-eighteen-minimum-qzero-square-exact/interval_replay.py
bash "$B/replay.sh" "$(command -v lean)" "$A" "$I" /path/to/new-output
```

The command independently derives all generator bytes from the
exact Python interval replay, verifies the frozen files, and checks
the evaluator, memo logic, one leaf per pair, then its aggregator.
GNU `timeout` caps each source at 28 seconds, Lean is single-threaded,
and the script stops on the first unexpected error.
