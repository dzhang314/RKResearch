# Erratum to the hand calculation modulo 11

The displayed hand witness in the original README has an arithmetic
error in the specialized coefficient of the shifted old-square column.
The symbolic formulas are unchanged. At the stated formal point use
C₁ = 6 − 9 − 1 = 7 modulo 11, so C₀ + C₁δ = 6 + 7δ.
The reduced shifted column is 6 + 10δ, not 10 + 3δ.

The corrected three coefficient rows are (7, 6, 2), (0, 10, 2),
and (0, 6, 8). Their determinant is 3 modulo 11, still nonzero.
The shifted column also multiplies back to the original old-square
column: X²δ(6 + 10δ) = 4 + 4X in the stated old quotient.
Neither the degree-103 cap nor the separate rank-eight argument changes.
This formal witness proves nonidentity only, not admissibility or
exclusion. The pinned README is preserved unmodified.
