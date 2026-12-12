# The regular cyclic fourth double has a scalar quartic trace

**Scoped theorem.** In a real ordinary lower triangular twenty-stage
Runge–Kutta tableau of order fourteen with actual ranks
\[
 (e_6,\ldots,e_{12})=(12,14,15,16,18,19,20),\qquad
                         \dim U=0,\quad f_5=4,
\]
take the strict-support cyclic case. Grade is rooted size minus
one, \(M_j=\operatorname{Ann}E_{13-j}\), and \(U\) is the maximal
clock-invariant subspace of \(M_4\). If the genuine affine
coefficient \(m\) of the \(M_2\) generator has no zero on
\(R=\operatorname{supp}\xi\), the actual trace \(E_4|_R\)
is exactly the scalar \(\mathcal P_4\) trace. This is a
regular-quartic restriction, not an exclusion of the regular
chart or a theorem for an actual pole.

## 1. Fifteen actual labels and the signed barycentric row

By the
[strict cyclic ingress](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-equal-support-and-strict-pole-ingress/README.md),
\(M_4=\xi\mathcal P_3(C)\),
\(M_5=\xi\mathcal P_4(C)\), \(M_6=\xi\mathcal P_5(C)\),
and \(q=\xi m(C)\) generates \(M_2\), with \(m\)
affine. The genuine \(q\odot E_5\) is supported on
\(R\) and lies in \(B_*=\xi\mathcal P_6(C)\).
There are no actual pole coordinates, so
\(E_5|_R\subset\mathcal P_6/m\).
The true unit sixth gain gives \(E_6=E_5+CE_5\)
and \(E_6|_R\subset\mathcal P_7/m\) of rank at most
eight. The forbidden scalar-sixth case is the
[pinned scalar-sixth theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-strict-scalar-sixth-complete/README.md);
since \(\mathcal P_6\) is contained, the rank is
exactly eight. The supported annihilator has rank
seven, so \(|R|=15\). A repeated numerical label
within \(R\) would give an \(E_6\) relation by the
actual rational trace, which is impossible by the
local relation clause of the ingress. Thus these
are fifteen distinct actual clocks \(c_i\), without
any sign, range or ordering assumption.

Let \(\Omega(x)=\prod_{i\in R}(x-c_i)\).
By the true signed moments through twelve there is
a nonzero affine \(L\) with
\[
                         \xi_i=\frac{L(c_i)}{\Omega'(c_i)}
                              \qquad(i\in R).
\tag{1}
\]
Indeed the rank-thirteen \(\mathcal P_{12}\) moment
matrix on these actual labels leaves a rank-two
annihilator. Lagrange interpolation shows
\(\sum_{i\in R}F(c_i)/\Omega'(c_i)=0\) for degree
at most thirteen and equals the leading coefficient
for degree fourteen. Thus \(1/\Omega'(c_i)\)
and \(c_i/\Omega'(c_i)\) are its independent basis
vectors. For a real \(\rho\notin\{c_i:i\in R\}\)
the same identity in partial fractions gives
\[
             \sum_{i\in R}\frac{1}{(c_i-\rho)\Omega'(c_i)}
                              =-\frac{1}{\Omega(\rho)} .
\tag{2}
\]
In detail \(1/\Omega(\rho)=\sum_i
 1/[(\rho-c_i)\Omega'(c_i)]\), by the simple
pole decomposition (multiply by \(\Omega\) and
evaluate at its fifteen roots). Reversing the
linear denominator gives the minus sign in (2).

## 2. Genuine grade-nine tests, not a grade-ten test at the pole

For any actual \(f\in E_4\) its true
\(q\odot f\in M_6\) follows from \(4+7=11\).
Thus the actual value trace is \(V=P/m\)
with \(\deg P\le5\).
The entrywise square \(f^{\odot2}\in E_8\)
and \(C f^{\odot2}\in E_9\) are genuinely paid.
For \(k=0,1,2,3\) pair the square with
\(C^k\xi\in M_4\); for \(k=4\) pair
\(C f^{\odot2}\) with \(C^3\xi\in M_4\).
In all cases these are true tests at or below
grade nine. This proves
\[
           \sum_{i\in R}\frac{L(c_i)c_i^k V(c_i)^2}
                                    {\Omega'(c_i)}=0,
                                  \qquad 0\le k\le4 .
\tag{3}
\]
No bare \(\xi\) pairing above grade nine is used.

If \(m=d(x-\rho)\) is nonconstant, the real
\(\rho\) is outside the actual support and
\(d\ne0\). Put \(F=L P^2/d^2\), of degree
at most eleven. The \(x-\rho\) combination
of the first two tests of (3) gives
\[
          \sum_{i\in R}\frac{F(c_i)}
                             {(c_i-\rho)\Omega'(c_i)}=0 .
\]
Polynomial division leaves an ordinary polynomial
of degree at most ten, whose barycentric sum
vanishes, and the pole term \(F(\rho)/(x-\rho)\).
By (2), \(F(\rho)=0\).
If \(P(\rho)\ne0\), then \(L(\rho)=0\) and \(L\)
is nonzero affine with nonzero slope. Therefore
\(F/(x-\rho)\) is a polynomial whose value at
\(\rho\) is nonzero. The unweighted \(k=0\)
test of (3), now the same simple-pole computation
for that polynomial, is impossible by (2).
Thus \(P(\rho)=0\), \(m\mid P\), and \(V\)
is an actual scalar quartic polynomial on \(R\).

If \(m\) is constant and \(V\) had degree
five, choose \(k=4-\deg L\in\{3,4\}\).
The numerator \(x^k L V^2\) in (3) has
degree exactly fourteen and nonzero leading
coefficient. Its barycentric sum cannot be
zero by the degree-fourteen identity. Thus
again \(\deg V\le4\).
The scalar grades already give all of
\(\mathcal P_4\), establishing the claimed
exact trace.

This source-only theorem repairs the
quartic ingress in the regular case.
It is independent of the visible or
hidden cubic distinction and does not
import the older last-double \(M_3\) band
or run any arithmetic gate.
