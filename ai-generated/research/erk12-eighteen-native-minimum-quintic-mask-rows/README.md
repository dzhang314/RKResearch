# Original quintic raw row fit and no single-clock terminal-zero row

Both are statements on the untouched width-18 tableau and spaces.

- RawQuinticRowFit: in the original minimum aligned, delayed, growing
  weighted-visible chart, every actual E5 annihilator restricts to h times
  **one** degree-at-most-four polynomial on every internal raw coordinate.
  The fit includes h-silent raw coordinates, where the row reads zero.
  The physical origin is excluded, regardless of its weight.
- QuinticLocalizedNoEigen: the original terminal-zero E5 annihilator has
  no nonzero row supported on one numerical clock. On that fibre the
  entire actual E6 read is realized already in E5 by evaluating just the
  true scalar and head polynomials there. The localized row consequently
  belongs to the true terminal-zero E6 h band, where localization is
  impossible. This does not require distinct physical clock labels,
  including at unit.

Pinned Lean 4.36.0 / Mathlib fc4f59e: the files are independent.
RawQuinticRowFit imports the public MinimumRawQuinticBand and
MinimumActiveRawSextic. QuinticLocalizedNoEigen imports the public
MinimumLiveHead, MinimumInvariantAnnihilator, MinimumAlignedDelayed.
Worker single-thread times 1.57 and 1.45 seconds. The second file has
benign deprecated and unused-section-instance linter messages.
Only propext, Classical.choice and Quot.sound are used.
