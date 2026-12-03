# The original first eight forbid a proportional third ninth-tap print

Keep the first eight actual old rows of the
[original half-trapezoid bank](../dirk14-degree-seven-half-trapezoid-old/README.md),
in their unscaled coordinate. Allow an arbitrary ninth old row.
Let \(u,v\) be the first two *appended* physical clean rows, with
\(u,v\) distinct and neither \(0\) nor \(1\).
Each integrates \(P_5\) and annihilates the actual
\(h,ch,c^2h,g\) on its available donors, and both clean
rows have actual \(h=g=0\).
Define the three measured reads
\[
   \rho_6=Ac^6-c^7/7,\qquad Ad=A(c^3h),\qquad Ae_9,
\]
where \(e_9\) is the coordinate vector of the **literal
ninth donor**, not a decoder surrogate. Their first
and second measured triples cannot be proportional.
This includes all ninth geometries and no assumption on
their coefficients except actual causality. It does not
exclude a rank-five chart where \(e_9\) is not an earned
size-seven discrepancy and its print need not be proportional.

## Four genuine null functionals

On the first eight fixed physical rows make the evaluation
matrix with ordered columns
\[
             1,c,\ldots,c^6,\ h,ch,c^2h,c^3h,\ g .
\]
Its rational rank is eight. Use the exact free-column
rational nullspace basis in the given column order
(free variable \(1\) in turn, the others \(0\)).
For clarity its four scalar parts \(P_i(X)\) are
\(X(X-1)\) times, respectively,
\[
\begin{aligned}
 &-(3675X^4-7175X^3+4590X^2-1150X+108)/1773,\\
 &-(13965X^4-28644X^3+19806X^2-5552X+568)/4137,\\
 &-2(838635X^4-1772477X^3+1277928X^2-377872X+40248)/434385,\\
 &8(14700X^4-32837X^3+26043X^2-8737X+1023)/12411 .
\end{aligned}
\]
The replay reconstructs the basis using the actual
old \(c,h,g\) evaluations. Put
\(E(z)=(P_i(z))_{i=1}^4\) and
\(J(z)=(\int_0^z P_i(X)\,dX)_{i=1}^4\).
Its exact symbolic evaluation is
\[
    \det[E(u),E(v),J(u),J(v)]
     =-\frac{8u^4 v^4(u-1)^4(v-1)^4(u-v)^4}{7037037}.
\]
This determinant has no polar away from the three
stated clock collisions.

## Why the actual ninth geometry cancels completely

In the chosen full evaluation columns the ideal target
for an actual clean row is the vector whose scalar
part is the primitive of \(1,c,\ldots,c^6\), with
zero nuisance actions, including the high \(c^3h\)
column. Its actual difference from this target is
supported on just the high input columns \(c^6,c^3h\),
with values \(\rho_6,Ad\). This follows from the exact
lower equations and the actual definitions, not from
assuming purity through size eight.

If the first triple were zero, its own physical
ninth coefficient would be zero, and its two high
differences would vanish. Applying the four null
functionals to the remaining actual first-eight-plus-self
row gives a multiple of \(E(u)\) equal to \(J(u)\),
contrary to the displayed determinant. Hence the first
triple is nonzero. If the second were \(k\) times the
first, subtract \(k\) times the **actual first row**
from the second. The physical ninth coefficient
cancels exactly by the \(Ae_9\) equality; both high
differences cancel by the other two equalities.
On the ten retained physical donors, the first
eight are killed by the four null functionals.
The remaining actual clean taps therefore give
\[
                   \alpha E(u)+\beta E(v)=J(v)-kJ(u).
\]
No coefficient depends on the ninth's assumed height,
self, low rank or clock in this original equation.
It is impossible by the nonzero determinant.

In particular, in the two-off-pair chart with both
inherited old sites old-only, any additional grade-seven
old discrepancy with kernel of projection to the first
eight rows is a multiple of \(e_9\), provided the later
measured clean rows are genuinely pure through seven.
If that class is present, its size-eight primitive print
is \(Ae_9\), with the inherited printed values zero by
chronology. The grade-eight one-line constraint of the
two-pair fold then requires exactly the impossible
triple proportionality. This last application is
conditional on the actual grade-eight rank and
old-only conditions; the determinant above itself
uses only the stated literal old rows.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
