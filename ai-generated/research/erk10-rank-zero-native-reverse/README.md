# Native strict reverse-bank deletion and literal rank-zero chronology

This standalone Init Lean module formalizes the deletion and chronology
step of the [real rank-zero Lobatto exit](../erk10-quartic-rank-zero-lobatto-exit/README.md).
It also applies to the seventh paid test in the
[balanced rank-one exit](../erk10-balanced-lobatto-causal-grid/README.md),
though its four-interior argument is specifically the rank-zero chart.

Indices are natural numbers in **actual reverse physical order**.
Index 0 is the true old terminal; an unrelated active ghost at that
numerical clock is not the terminal. The width is an explicit finite
bound. The literal matrix row becomes a list of its preceding taps;
parallel taps remain separate summands after redirecting, so their
original sum order and only the stated zero laws are needed.

- **Earliest actual reverse representative.** Sites.rep_activeGhost,
  rep_idempotent and rep_none_iff construct and characterize the
  representative, retaining every actual live coordinate and removing
  **all** truly dormant ghosts. A live peer is never merged with its
  same-clock ghost.
- **Strict retained equations and finite reindexing.**
  compact_compress_strict proves strictness after rerouting and
  renaming to consecutive slots. compact_compress_normalized_test
  preserves original tests of the form p(y)ℓ+q(y)u on every retained
  row, with target likewise from the two families. There is no result
  about an omitted row's equation. The rank-zero six tests and rank-one
  seventh test are just instances.
- **Literal cardinal taps and the four-slot entrance.**
  actual_cardinal_chronology accepts the exact corrected interior
  cardinal reads and actual ghost taps. In reverse index convention
  the original forward tap vanishes if its donor is not strictly
  later in reverse. The theorem activates all four true interior
  lives and sends every active same-clock ghost after the barrier
  (before the earliest original forward interior).
  four_effective gives an actual four-element active distinct
  front after the physical terminal, using the ordered inclusion
  of the four literal retained interiors. Physical origin is after
  the barrier in reverse; a ghost peer is excluded by its actual
  nonzero tap, **not** an effective count alone.
  effective_starts_terminal_penultimate also keeps physical 13
  immediately after physical 14.
- **Return to the unmodified bank.** Sites.lift_calibration lifts
  a calibrated ordinary prefix to every original coordinate through
  its last calibrated representative. A dropped active ghost would
  have an earlier retained ghost contradicting the ordinary prefix;
  dropped dormant inputs vanish by their separate premise.
  original_zero_of_diagonal proves strict propagation on all
  original rows. Its cancellation guard allows an actual zero
  clock if the tested vector vanishes there.

The rank/primitive proof of the four interior cardinal inputs,
support classification, paid test formation, scalar four-site lock
and original scalar moment contradiction are still mathematical inputs.
This is not a native HasOrder exclusion of the whole chart, and
does not claim forward rooted-order preservation under ghost deletion.

Run Lean on ERK10RankZeroReverseBank.lean. The checked transcript
covers stock 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1, with only
standard Lean axioms where used. Its decidable smoke example
retains an active terminal-label ghost, removes a dormant ghost
early, and coalesces a later same-clock ghost.
