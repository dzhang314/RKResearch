# No separated ninth after the reciprocal-quintic origin-jet eight

This exact obstruction is independent of the reported positive
[scalar-plus-eight](../dirk14-diffuse-d2-reciprocal-quintic-scalar-eight/README.md).
It applies to **any** first eight at the same rational cofactor shape
and the two stated original weighted grade actions. It does not exclude
a nonzero leading-shift reciprocal-quintic head, a different flag,
a repeat, a raw zero helper, or all twenty-stage DIRK14 tableaux.

## Two true input actions force the literal ninth height

Use \(X=\eta Y\) with \(\eta\ne0\) and the normalizations
\(a_{ij}=\mathcal M_{ij}b_j/(\eta b_i)\) on the live reverse block.
The existing eight physical reverse rows are an origin and seven
distinct nonzero proper clocks. At the seven proper clocks the
real cofactor has, up to one common nonzero normalization, the form
\[
                   c(Y)=\frac{Y^4}{\ell q_0(Y)},
       \qquad \ell\ne0,\qquad \deg q_0\le1,
\]
with \(q_0\) live there; the origin cofactor is zero.
The normalization is fixed once on the eight actual rows,
not selected freely at the ninth.

The retained scalar defects for \(Y^4,Y^5\) are
\(c(Y)P_4(Y)\), \(c(Y)P_5(Y)\) with
\(\deg P_4\le3,\deg P_5\le4\). Require the original
\(\mathcal M/\eta\) images of the actual weighted inputs
\(b_i c_i q_0(Y_i)\) and \(b_i c_i Y_i q_0(Y_i)\) to have
cofactor numerators of degree at most four, including at the
proposed ninth. In the actual eight both directions are already
paid; they come from \(G,YG\). In general these are explicit
premises on the retained grade transfer.

On the eight earlier donors the two inputs' normalized values
are exactly \(Y^4/\ell\) and \(Y^5/\ell\), also at their origin.
Their resulting numerator polynomials on the earlier rows
are \(Y q_0/5+P_4/\ell\) and \(Y^2 q_0/6+P_5/\ell\).
The seven proper sites determine both output polynomials
uniquely at the allowed degree, and also fix both scalar
defect polynomials. No later adjustment of an output
numerator can change these particular targets.

Consider a separated proper ninth \(y\ne0\), with actual live
cofactor \(c_*\), actual self \(\gamma=a_{ii}\), and
\(\delta=c_*q_0(y)-y^4/\ell\). By literal lower triangularity,
the differences between the two true inputs and their scalar
representatives occur only on their own new self coordinate,
with values \(\delta,y\delta\). The two sought actions
and the actual \(Y^4,Y^5\) scalar reads give the **undivided**
equalities
\[
                       \gamma\delta=y\delta/5,\qquad
                       \gamma y\delta=y^2\delta/6.
\]
They are valid even at \(q_0(y)=0\). Since \(y\ne0\), a nonzero
\(\delta\) would require incompatible self values. Therefore
\(\delta=0\), forcing \(q_0(y)\ne0\) and the same cofactor law
at the actual next stage. This is not a claim that \(c_*\)
is freely adjustable to that law after scalar attachment.

## Exact scalar quadrature prohibits the eighth proper match

Assume the actual scalar quadrature is exact through degree
thirteen on fourteen distinct real sites, including the old
weighted endpoint \(1\), the origin, and the eight proper
matched sites. Neither endpoint belongs to the matched set.
Use the physical coordinate \(X\). Let \(S_8\) be the proper
matched hull and \(L=S_8 R_6\) the full scalar hull.
By the cofactor equalities, at all eight matches the true
cardinal integrals satisfy \(I_i X_i^3=\Theta Q(X_i)\)
for one nonzero \(\Theta\) and affine \(Q\). Here
\(I_i=\int_0^1 L(X)/(X-X_i)\,dX\); uniqueness of the
fourteen-node scalar rule gives the original cardinal
weights without assuming any individual signs.

For every \(h\in P_4\), \(X^3h\in P_7\). Lagrange
interpolation on the eight matched clocks gives
\[
 \int_0^1 R_6(X)X^3h(X)\,dX
    =\Theta\sum_i\frac{Q(X_i)h(X_i)}{S_8'(X_i)}=0.
\]
The last sum is the leading seventh coefficient of the
Lagrange interpolant of \(Qh\). Its degree is at most five,
so the coefficient is zero. This bound is on the actual
cardinal tests, even with signed original weight.

But \(R_6=X(X-1)Q_4\) for a monic quartic \(Q_4\).
Testing \(h=Q_4\) now yields
\[
                         \int_0^1 X^4(X-1)Q_4(X)^2\,dX=0,
\]
strictly impossible over the reals. The continuous sign is
negative for any nonzero real polynomial \(Q_4\); no positive
discrete mass is used. Thus no additional raw separated
receiver can enter this chart with that actual scalar rule,
however the three unused orientations or later rows are chosen.

The standalone exact replay verifies the two undivided
identities, polynomial degree budgets, and positivity of the
real quadratic form for the negative square (all five exact
rational principal minors).

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
