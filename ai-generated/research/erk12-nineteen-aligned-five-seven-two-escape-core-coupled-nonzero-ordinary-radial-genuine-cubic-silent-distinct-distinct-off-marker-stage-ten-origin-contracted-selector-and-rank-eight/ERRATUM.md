# Erratum to the hand calculation modulo 11

The displayed hand witness in the original README has an arithmetic
error in the specialized coefficient of the shifted old-square column.
The symbolic formulas are unchanged. At the stated formal point use
(C_1=6-9-1=7) modulo 11, so (C_0+C_1\delta=6+7\delta).
The reduced shifted column is (6+10\delta), not (10+3\delta).

The corrected three coefficient rows are ((7,6,2)), ((0,10,2)),
and ((0,6,8)). Their determinant is (3\pmod{11}), still nonzero.
The shifted column also multiplies back to the original old-square
column: (X^2\delta(6+10\delta)=4+4X) in the stated old quotient.
Neither the degree-103 cap nor the separate rank-eight argument changes.
This formal witness proves nonidentity only, not admissibility or
exclusion. The pinned README is preserved unmodified.
