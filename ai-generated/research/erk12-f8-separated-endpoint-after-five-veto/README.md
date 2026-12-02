# The after-five receiving origin requires a nonplain fifth cofactor

This is the **one-old** separated F8 topology with zero
scalar quadratic defects, distinct live scalar labels, eleven
scalar sites including the active origin and silent endpoint,
and the genuine receiving reverse origin **after five**
nonzero scalar receivers. Both actual rank-one and rank-two
cubic entries are covered. If the through-four cutoff is
quadratic, the through-five cutoff cannot remain plain
\(P_3\). There is no lower donor-rank assumption, positivity
assumption, or restriction to interior clocks. Full \(\chi\)
and later placements are separate.

## Two actual covectors, not a receiving-matrix model

The [earlier actual word frame](../erk12-f8-separated-endpoint-after-four-veto)
uses only the first three nonzero receivers. Thus in either
cubic rank case, \(R=1/\gamma,YR,Y^2R\) are genuine
nominal-zero inputs through four, with their true old Euler
\(d\)-correction. Here \(d=\mathcal L Y-Y^2/2\) is a live
pure-old direction (its old Euler value is \(-1/2\), whereas
all scalar values are zero), and the old origin is zero on
all inputs under consideration.

Let \(y_1,\dots,y_5\) be exactly the five earlier nonzero
scalars in physical chronology. They are pairwise distinct
and nonzero. Write their monic nodal as
\(E_5(X)=\prod_{i=1}^5(X-y_i)\), put \(e=E_5(0)\ne0\), and define
\(S_k=\sum_i\gamma_i y_i^k/E_5'(y_i)\), \(1\le k\le5\).
The actual five-dimensional power matrix is invertible, so
not all \(S_k\) vanish.

First interpolate \(\gamma_i(\mathcal L v)_i\) on the five
earlier rows with \(I_4\), and subtract the actual receiving
zero:
\[
      \ell(v)=I_4[\gamma_i(\mathcal L v)_i](0)
                        -\gamma_0(\mathcal L v)_0 .
\]
Second use the five earlier rows' true leading sum
\[
                \nu(v)=\sum_{i=1}^5
                    \gamma_i(\mathcal L v)_i/E_5'(y_i).
\]
Both are genuine linear functionals on the originally
readable donor values; no matrix inverse is assumed.
Both kill \(d\) by the true cutoff of \(f=\mathcal L d\),
and kill actual \(R,YR,Y^2R\) by plain fifth. The old
origin contributes zero to those inputs and the power
tests. Hence the scalar donor representations are
\[
 \ell_i=\frac{\gamma_i(A+B y_i)}{E_5'(y_i)},\qquad
 \nu_i=\frac{\gamma_i C(y_i-y_5)}{E_5'(y_i)} .
\]
The affine form follows by the five-row Vandermonde
nullspace of the three paid moments. The factor \(Y-y_5\)
in \(\nu\) follows from **strict physical chronology**:
none of its five earlier row reads sees the fifth donor
itself. No analogous zero is assumed for \(\ell\).

For each true \(Y^k\) primitive, \(1\le k\le4\), the nominal
component is \(Y^{k+1}/(k+1)\). Its actual error cofactor
has degree at most three, so its leading sum and receiving
difference both vanish. Using the explicit cardinal at
zero yields the two actual recurrences
\[
 (A+e u_k)S_k+B S_{k+1}=0,\qquad
 -Cy_5 S_k+(C-u_k)S_{k+1}=0,\qquad u_k=\frac1{k+1}.
\]
Indeed, \(\ell(Y^k)=-e u_k S_k\) and
\(\nu(Y^k)=u_k S_{k+1}\). These formulas keep the
old Euler cancellation and do not set the active
origin ratio to zero.

## Exact support dispatch and propagation

If \(C=0\), only \(S_1\) can be live.
If \(C\ne0\), any live \(S_k\) with \(k\le4\) forces
\(S_{k+1}\) live by the second recurrence and \(y_5\ne0\).
If also \(B\ne0\), the first recurrence forces \(S_1\ne0\),
since a zero at \(S_1\) would propagate all the way to
\(S_5=0\). Then all four pairs are nonzero. This is
impossible because the two-by-two determinant
\[
                    (A+e u)(C-u)+BC y_5
\]
has degree two with leading term \(-e u^2\ne0\)
and cannot vanish at all four distinct \(u_k\).
If \(C\ne0,B=0\), the first recurrence permits at
most one live \(S_k\) among \(S_1,\dots,S_4\).
Because the support propagates forward, only \(S_5\)
may be live, or exactly \(S_4,S_5\) are live.
In the latter case \(k=3\) gives \(C=1/4\), and
\(k=4\) gives \(S_5=5y_5 S_4\).
This covers all zero choices of the two actual coefficients.

The functional with true masses
\(\gamma_i y_i/E_5'(y_i)\) has values \(S_1,\ldots,S_5\)
on \(1,Y,\ldots,Y^4\). Apply it to each physical
cardinal polynomial. The three possible supports
give, up to a nonzero factor:
\[
  \gamma_i=y_i^{-2},\qquad
  \gamma_i=y_i^{-1},\qquad
  \gamma_i=(y_i-\sigma_1+5y_5)/y_i,\quad
     \sigma_1=\sum_j y_j ,
\]
respectively. This is the actual scalar profile, not
a count of possible nominal models.

All three profiles propagate to every later nonzero
scalar by the original fifth cutoff, exactly as in the
[after-four propagation](../erk12-f8-separated-endpoint-after-four-veto):
use \(YR\) proportional to \(Y^3\) or \(Y^2\) for the
first two profiles, or use \(Y(Y-\sigma_1+5y_5)R\)
proportional to \(Y^2\) for the third. These identities
hold at the separate zero as well because of the
factor \(Y\); the old difference has its actual \(d\)
correction. Thus the first ratio change is forbidden.
The true degree-eleven scalar quadrature then
contradicts the propagated profile by the genuine
test \(T^3(T-1)\) or \(T^2(T-1)\). The nine nonendpoint
barycentric leading sum is zero, while the continuous
integral is \(-1/20\) or \(-1/12\), respectively.

This is bounded to this physical timing and plain
fifth. It is not a global 20-stage obstruction.

## Replay

Requires Python 3 and SymPy.

    python3 -B verify.py | cmp - verify.log
    sha256sum -c MANIFEST.sha256
