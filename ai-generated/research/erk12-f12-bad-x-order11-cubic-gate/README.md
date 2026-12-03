# A cubic adjoint gate and two true chronological reads for earlier-contact order eleven

This is a reduction toward an ordinary-order-eleven continuation
of the exact [signed bad-x 19/10](../erk12-f12-bad-x-relaxed-nineteen-ten/)
old bank, not a verified order-eleven tableau. Keep its actual
six measured old labels, distinct live raw coefficients with
raw \(x\) third and raw \(1\) terminal, the genuine low/high
source grades, and the actual lower \(X(U_5-J_5)\) identity.
Write \(K_6=XU_5\), \(T=1-X\). The seven raw rows are indexed
\(0,\dots,6\) in causal order. There is no input \(T^5\)
reverse condition or higher ordinary-order claim.

The two true lower primitive columns retain the moments
through degree five, and the high one through degree four.
For lower primitives on the seven raw labels use
\(\lambda_i W_i(L)=\mu_i(L)+a_L\nu_i\), with
\(\mu_i=I(\kappa_i L)\), \(\nu_i=1/R_7'(c_i)\).
For the high one add \(b_Lc_i\nu_i\).
The top-coefficient identity for the seven-site cardinals
is the reason these preserve the originally paid moments.

Let \(e_i=\eta_i/\lambda_i\) at the raw coordinates.
The scalar covariance normalization makes \(e_6=0\) and
\(e_5=-T_5^2/2\). Put \(k_i=\lambda_i K_6(c_i)\).
Three original marks require
\(\sum_i e_i k_i c_i^j=0\) for \(j=0,1,2\).
Since \(k_2=0\) at the actual earlier contact and the other
five off-unit sites are off-old and live, the original
three columns \(0,1,3\) have a nonzero Vandermonde pivot.
Consequently \(e=e^{(0)}+r e^{(4)}+s\delta_2\) where
\(r=e_4,\ s=e_2\). This uses the actual scalar weights and
does not assign an artificial weighted contact mass.

## The original two lower tests, and the cubic

Define \(A_j=\sum_i e_i\nu_i c_i^j\) and
\(L_j=\sum_i e_i\mu_i(L_x)c_i^j\).
When \(A_0\ne0\) (the actual interpolated adjoint is of
degree six), the first genuine lower mark fixes
\(a_{L_x}=-L_0/A_0\).
The next two genuine marks require
\[
                  F_j=L_jA_0-L_0A_j=0,\qquad j=1,2.
\]
Each \(F_j=p_j(r)s+q_j(r)\), where \(\deg p_j\le1\),
\(\deg q_j\le2\). Indeed all \(s\) coefficients come
from the **same physical contact \(x\)**, so their
\(s^2\) term cancels exactly. Thus
\(p_1q_2-p_2q_1=0\) is a true cubic-or-lower equation
in \(r\). With \(p_1\ne0\) or \(p_2\ne0\) at the
selected root, recover \(s\) from that original
linear equation and check both original equations.
If both affine slopes vanish, retain the original
constants and the potentially free \(s\); if \(A_0=0\)
this lower-degree adjoint lies outside the divided
step. No degree or separation assumption on the cubic
roots is implicit.

The other lower source is covered without a second
artificial shape restriction. Its genuine linear
combination with \(L_x\) is \(L_*=X(U_5-J_5)\), with
nonzero coefficient on the second source in the fixed
old bank. Set the first marked payout of \(L_*\) to zero.
On the six off-unit raw coordinates its weighted payout
then equals \(k_i\): both pay the same \(T^j\) sums for
\(1\le j\le5\), by exact scalar order eleven and the
continuous \(XT\)-Jacobi orthogonality; both pay zero
on \(e\). Those six true reads form a basis on the six
raw points, since a linear relation with the actual
degree-six \(e\) interpoland could be divided by \(T\)
to make a degree-five polynomial vanish at six points.
Thus all three genuine marks on the second lower source
are inherited from \(L_x\) and \(K_6\). The high primitive
has only its first two direct marks through order eleven;
these determine its two genuine relaxed payouts if
\(\det\!\begin{pmatrix}A_0&A_1\\A_1&A_2\end{pmatrix}\ne0\).
Any zero of that determinant must be treated as an
undivided high solve, not an accepted candidate.

## Two actual chronological compatibilities

When the active guards hold, put
\(M_{ji}=\lambda_jN_{ji}/\lambda_i\) and solve the
two normalized reverse powers and first adjoint:
\[
 \begin{aligned}
 T M&=T^2/2+e, & T^2M&=T^3/3+e A, & eM&=e B ,
 \end{aligned}
\]
with \(A,B\) affine in \(T\).
The penultimate and preceding original raw columns
determine \(A,B\), since after the penultimate
only the terminal with \(T=0=e\) is available.
In column 3, two original off-unit receivers solve
the \(T,T^2\) tests; the \(e\) test is the first
uneliminated scalar compatibility. In column 2
three off-unit receivers solve those three tests.
For the two original profiles \(K_6,W(L_x)\),
use their weighted forms \(k,\lambda W(L_x)\)
to demand \(d_3F_7=\eta T N F_7=0\).
The resulting live two-by-two early-profile pivot
fixes the remaining two unknown first-column values
of each action. Column 1 has four nonterminal receivers:
use \(T,T^2,e,T^3\) and leave \(eT\) as the second
uneliminated compatibility. Column 0 has five and
solves all five. The terminal taps then pay
\(d_0=0\) by the actual normalized column sums.
All receiver solves require their actual pivots.

These genuine payments, if realized, suffice through order
eleven on the original tableau. Through six all evaluated
profiles are nominal; the actual size-seven discrepancy is
spanned by \(K_6,W(L_x)\). Its three direct \(e\) marks
and the affine \(d_2,\eta N\) readings are paid as above.
Size eight adds the true clock mark, true unary transport,
and high source. The \(\eta T N\) and \(d_3\) paired
closures plus the high two direct marks pay \(\eta F_9=0\)
and \(d_2F_8=0\). The original marked-root covariance then
telescopes on a single child of size at least six, since
two such children would cost at least thirteen vertices.
The reduced equations alone are not an existence assertion.

## Replay

Python 3 and SymPy check the exact cancellation and the
top-coefficient degree of the two primitive polynomials.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B symbolic.py | cmp - symbolic.log
