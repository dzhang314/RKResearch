# ERK12: exact silent internal raw core

The original aligned growing-visible minimum tableau has every literal h-silent internal zero-weight axis in its invariant core; in fact the whole supported coordinate space lies there. The physical origin is expressly excluded, even if it has zero weight. Conversely, when all core columns are h-silent, the intersection of the core with the original raw mask is exactly this coordinate space. This is checked using the native actual F6 raw kernel and real original origin anchor, not a replacement tableau.

Direct project imports MinimumCoreScoreSilence and MinimumInternalRawKernel. Verified pinned Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, standard axioms only. One minor lint. No dormancy placement or width obstruction is claimed.
