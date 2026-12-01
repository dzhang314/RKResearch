# Positive scalar masses exclude the nonresonant two-horizon R5 splice

Use the literal F8 forward decoder and the R5 two-horizon old
reverse bank of the [square ingress](../erk12-f8-r5-nine-positive-squares/README.md),
but allow arbitrary guarded old clock values and arbitrary strict
scalar taps. The scalar clocks lie in \([0,1]\) with **all scalar
masses positive**, exact through degree eleven, and with both
endpoints nontransmitting and both original horizons matched.
Old pair masses may have either sign, but are nonzero. The genuine
four-row quadratic frame is invertible; the first literal horizon
\(r_1\ne0\) is cubic, and the fifth row is precisely \(I_{r_2}D_4\)
at a distinct literal \(r_2\ne0\). The five old negative fusions and
two forward endpoint fusions are the actual normalized column
equalities of the square ingress, not clock coincidences.

If \(r_2\ne3r_1/2\), this chart cannot pay ordinary order twelve.
More precisely the following already conflict: ordinary through
eleven together with the true size-twelve square with an added leaf
on a supported size-five defect. This is **not** a veto of ordinary
eleven alone. No sign assertion about a singular or zero inverse old
mass is used. Signed/exterior scalar quadrature and exact resonance
are not excluded.

Write \(D_4\) for the degree-two decoder on the first four old stages,
and \(D_5\) for the degree-two literal interpolant at \(0,r_1,r_2\).
For any actual old input \(W\), both decoders agree at \(0,r_1\),
so
\[
                   D_5W-D_4W=\theta(W)P,\qquad
                   P(Y)=Y(Y-r_1).
\]
At each of the two true physical horizons \(r_i\), the next old
primitive is \(I_{r_i}D_4 W\). For \(r_2\) this is its actual
incoming row by definition; for \(r_1\) it follows from its
four literal reads on \(1,c,c^2,e\). Thus, if the cubic old
discrepancy is \(kB\) with \(B=Y(Y-r_1)(Y-r_2)\), the next
old discrepancy evaluated at \(r_i\) is
\(k I_{r_i} B+\theta(W) I_{r_i}P\).

There is an actual nominal-zero cubic combination \(W\) with
\(k=0\) but \(\theta(W)\ne0\). If both early nonzero rows
are dirty, use \(Ce\): it is killed by the three literal
\(D_5\) reads, but it is not a multiple of \(e\) on the
first four rows, since their two dirty clocks differ. If
only the second row is dirty, use \(Le\): the third
truthful quadratic row at a nonzero clock requires a
nonzero tap at the second row, and hence a nonzero
\(Le\) there. Again this is not a multiple of \(e\)
and the truthful cubic horizon reads kill it.
These are actual length-three combinations
\(C Lc-C^3 1/2\) and \(L^2c-Lc^2/2\), not nominal
unrealized modes.

Take a genuine size-five source proportional to
\(h(X)=X(X-1)(2X-1)\). Its one-path tests on \(B\) and
clock prefixes force \({\cal E}_h=0\) on the corresponding
\(B\)-multiples through degree five already at ordinary
eleven. Indeed place zero, one, or two leaves with the
source in the context of a truthful-through-two scalar
primitive, as in the ingress. For the nominal-zero mode
above, the size-six unary source above this \(h\), and the
size-seven real sibling-leaf parent \([h,\bullet]\),
give no additional \(kB\) contributions: \(k=0\).
These are respectively ordinary trees of sizes ten and
eleven when followed by the same length-three outside
word. The size-five contributions are on the old
next primitive \(LW\) and its true clocked version
\(XLW,\ X=1-Y\); the scalar value defects are zero.
Hence the following two equalities are necessary:
\[
 \begin{split}
 A_1^h I_{r_1}P+A_2^h I_{r_2}P &=0,\\
 A_1^h(1-r_1)I_{r_1}P+A_2^h(1-r_2)I_{r_2}P &=0 .
 \end{split}
\]
Here \(A_i^h={\cal E}_h(D_i)\) for the degree-two literal
decoder coefficients \(D_i\) at the two horizons; reducing
modulo \(B\) is justified by the paid moments and the
actual zero at reverse origin. The determinant is
\((r_1-r_2)I_{r_1}P I_{r_2}P\), with
\(I_{r_1}P=-r_1^3/6\) and
\(I_{r_2}P=r_2^2(2r_2-3r_1)/6\).
Under the stated nonresonance it follows that \(A_1^h=A_2^h=0\).

In the **true** raw quadratic defect read weighted by \(Y\), the
only remaining old difference can be at the literal old reverse
origin, which has \(Y=0\). The other content cancels between equal
old pairs. Thus this square equals exactly
\[
                         \sum_j\lambda_j y_j(k_j^h)^2 .
\]
It is strictly positive: at the last nonendpoint scalar node its
\(C_h\) coordinate is zero by chronology (subsequent endpoints
cannot supply a weighted source), so
\(k_j^h=-I_{1-y_j}h=-y_j^2(1-y_j)^2/2\ne0\).
All scalar contributions are nonnegative by the positivity and
\([0,1]\) guards. But the genuine root with two size-five children,
with and without one extra leaf, forces this \(Y\)-weighted square
to vanish, since \(Y=1-X\) and the linear terms are separately
paid by the true single-child leaf tests through size twelve.
Contradiction.

The included symbolic check replays the switching determinant
and explicitly retains the resonance \(r_2=3r_1/2\).
Run python3 -B verify.py and sha256sum -c MANIFEST.sha256.
