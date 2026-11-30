# Native strict SDIRK7 singular paid-square bridge

This packet proves the actual square identity used by the 30-degree
rear-A singular-front arithmetic in
strict-sdirk7-eight-real-singular-ghosts. It does not prove the
spectral guards or the exclusion of that entire chart.

Notation: \(\Phi=(A/\gamma-I)g\) with actual scaled quadratic
seed \(g=2(A/\gamma)x-x^2\); \(r\) is minus the normalized actual
reflected quadratic defect row, i.e. the forward-clock \(bR\)
convention. The new theorem
\(\texttt{actual\_suffix\_singular\_square}\) starts with literal
\(\mathrm{HasOrder}\ 7\), lower triangularity, and common nonzero
diagonal. It uses actual weighted-seed invisibility, \(b(0)=0\),
all seven remaining physical weights nonzero, nonzero rear
\(\kappa(v)\), and a nonzero chosen scale \(t\) for the positive
address clocks. For the main degree-30 case \(t=T\), and the old
exact finite calculation earns all the stated guards. The actual two
head values of \(\Phi\) come from
\(\texttt{actual\_singular\_front\_advance}\), using front
\(\kappa(u)=0\) and literal front chronology.

For \(X_i=t x_i\) at the seven positive-address coordinates, let
\(D_i\) be its product of differences from the other six, and \(W_i\)
the same omitted-node polynomial's mean with horizon \(zt\).
The actual degree-six moment law gives \(b_i D_i=W_i\) with no
division, separation or positivity premise. The normalized adjoint
annihilates the actual grade-four tree space. Its first coordinate
vanishes because invisibility and the other live weights make the
normalized seed literally supported at physical zero. Testing the
same omitted-node polynomial gives the undivided affine formula
\[
 D_i r_i=m_6+(X_i-\sum_j X_j)m_5,\quad m_k=\sum_j r_j X_j^k .
\]
This uses only the first five zero moments and the polynomial's
leading two coefficients. No invertibility of a Vandermonde matrix
is needed.

The actual weighted advance belongs to the paid grade-three dual
row space. Nonzero rear kappa and the already earned literal last two
weights make \(r,rC\) span it (agreement at the last two physical
slots is the native dual uniqueness theorem). Hence \(b_i\Phi_i\)
equals \(r_i\) times an affine function in the normalized clock.
Combining the two terminal reads and the two head reads yields the
polynomial square without a further denominator. Specifically the
terminal and head numerators are the original \(\hat R_i,M_i\).
The pointwise identity is
\[
 \hat R_i M_i = (X_1-X_0)\hat R_0\hat R_1 D_i b_i\Phi_i
\]
with suffix indexing starting at 0. Each summand of the published
square is therefore a common scalar times \(b_i\Phi_i^2\), and
these sum to zero by the genuine grade \(3+3+1=7\) ordinary payment.
Neither nonzero \(D_i,W_i,\hat R_i\), nor separation of the seven
clock labels, is needed for this last identity. It remains valid
when some of those factors vanish.

## Proof check

Under the already frozen strict SDIRK7 packages (including
strict-sdirk7-native-hidden-simple and
strict-sdirk7-native-singular-ghost-zg), add these modules in order:

1. SDIRKSevenFractionFreeSquare and SDIRKSevenCardinalAffine, the
   generic purely algebraic square and cardinal extraction.
2. SDIRKSevenSingularGhostFrontAdvance and
   SDIRKSevenSingularAdjointSquareReads, the physical paid reads.
3. SDIRKSevenActualSingularSquare, the original HasOrder join.

All proof statements listed in axiom-receipt.txt are standard only.
Exact pinned Lean 4.36.0 (611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9),
reviewed Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. One direct
lean -j1 -M2200 per module in the order above. No optional compiler
receipt is part of this bridge.

