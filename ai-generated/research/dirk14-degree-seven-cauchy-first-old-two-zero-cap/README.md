# The first Cauchy old clean copy cannot erase both actual high prints

This is an exact structural necessity in the degree-seven
Cauchy donor architecture of the
[independent detector reduction](../dirk14-degree-seven-cauchy-two-gate-shape-rank/README.md).
Let \(r\ne0,1\) be the actual Cauchy pole (it avoids the
seven seed clocks), \(\alpha\) its genuine projective control,
and \(u\ne0,1\) the first actual clean append after the
Cauchy pilot. The first-nine annihilator of the true \(F_6\)
is \(E_0,E_1,\beta,\beta C,\nu\), with the actual live
\(\beta C d\) on \(d=c^3h,\ h=Ac^2-c^3/3\).
The first pure append is pure through rooted size seven
and uses just those available first-nine detectors and
its own diagonal. Under these assumptions it is impossible
for **both** its actual \(\rho_6=Ac^6-c^7/7\) and \(Ad\)
to vanish. The result allows all real \(r,u\) in that
separated endpoint chart and makes no order or stage bound.

## The two actual print minors

Use the same four input polynomials \(Q_0,Q_1,L,V\)
and the actual selector
\[
 F(P)=\alpha P(r)-\int_0^1\frac{P(X)-P(r)}{X-r}\,dX .
\]
The integrand is the unique polynomial quotient.
The evidence that \(\nu(P)=F(P)\) on \(P_7\) is the
true signed seed degree-six quadrature, not a formal
point evaluation on arbitrary old defect vectors.
The genuine pilot satisfies
\[
          Q=F(JQ_0)F(Q_1)-F(JQ_1)F(Q_0)=0 ,
\]
where \(J\) denotes the primitive from zero.

If \(Ad(u)=0\), the \(\beta C\) coefficient in the
first actual clean row vanishes, since the other
detectors kill \(d\), its own lower pure value on \(d\)
is zero, and \(\beta C d\ne0\).
The actual row is already scalar on \(P_5\). With
\(\rho_6(u)=0\) its primitive is correct on all
of \(P_6\). On \(Q_0,Q_1,L,V\), the remaining
\(E_0,E_1,\beta\) terms vanish. Thus the two actual
columns \(F,E_u\) must produce \(J_u\) on all
four probes. In particular the \(Q_0,Q_1,L\)
and \(Q_0,Q_1,V\) minors must both vanish.
The replay derives both from the literal integrals
and divides out the common nonzero
\(u^4(u-1)^4\), naming the quotients
\(m_L=f_1\alpha+f_0,\ m_V=g_1\alpha+g_0\).

## Exact elimination with original leading guards

Their cross product is
\[
  f_1g_0-f_0g_1=
  -\frac{r(r-1)(r-u)}9 D(u)\bigl(rD(u)-uA(u)\bigr),
\quad
    D=7u^2-7u+2,\quad A=5u^2-4u+1.
\]
Here \(r(r-1)\ne0\) by the Cauchy endpoint guard
and \(D=7(u-1/2)^2+1/4>0\) in the reals.
Thus \(r=u\) or \(r=uA/D\), without dividing
by the leading \(f_1\).
In particular a negative \(r\) and positive \(u\)
already cannot satisfy the cross product.

Write the original \(Q=q_2\alpha^2+q_1\alpha+q_0\)
and put
\[
        \widehat Q=q_2f_0^2-q_1f_0f_1+q_0f_1^2 .
\]
It must be zero even if \(f_1=0\): the original
\(m_L=0\) then also gives \(f_0=0\). At \(r=u\)
the exact value is \(49u^4(u-1)^4D/27\ne0\).
For \(r=uA/D\) the exact value is
\[
 \frac{49u^4(u-1)^4 A(u)^2 B(u)^2 C(u)^2}{27D(u)^5},
 \quad B=5u^2-6u+2,\quad C=5u^2-5u+1 .
\]
The endpoint factors are guarded, and \(A,B\)
are strictly positive by completing their squares.
Only the two real roots of \(C\) remain.
For either of them \(r=(5u-1)/3\).
At this exact specialization \(m_L\) loses
both coefficients, rather than supplying a pivot.
The original \(m_V=-(\alpha+78u-39)/127575\)
has live leading coefficient, so
\(\alpha=39-78u\). The **original** pilot \(Q\)
then equals \(9/400\), contrary to zero.
Thus even the leading drop and the possible
collision of the appended clock with the
actual Cauchy pole are addressed.

This uses the first actual old pure append and
the seed's real detector frame only; it is
independent of a later scalar rule, of chronology
among the eight new rows, and of their weights.
A different old bank, a first append at an old
endpoint, or a degenerate \(\beta C d\) is
outside the theorem. The predecessor defining the
actual detector transport is public at `a62354b1`.
All polynomial identities are replayed standalone.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 SYMPY_GROUND_TYPES=flint python -B replay.py | diff -u expected.txt -
