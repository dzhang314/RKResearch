# Original reflected residual normalization and true greatest pivot

The normalized actual reflected residual at degree k is the strict
transpose on the original y^k b row minus the actual original
y^(k+1) b/(k+1) term. At native order at least two, the first reflected
moment pays a nonzero y b read. Select its greatest original physical
index, so strictness kills the transpose contribution there. The true
quadratic normalized residual is then -y^2 b/2 and nonzero at that
literal pivot. No penultimate-stage, sign, marker, or singleton
hypothesis is needed. Results are over characteristic-zero fields.

Both exact Lean 4.36.0 source and fresh import passed with only
propext, Classical.choice and Quot.sound.
