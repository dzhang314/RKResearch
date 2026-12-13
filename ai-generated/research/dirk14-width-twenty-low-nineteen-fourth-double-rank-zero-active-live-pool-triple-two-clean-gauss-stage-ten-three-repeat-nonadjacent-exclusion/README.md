# A nonadjacent second clean is impossible in the stage-ten Gauss three-repeat branch

**Exact scope.** Take the original real ordinary width-twenty
DIRK14 tuple \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(\dim U=0,\ f_5=3\), strict cyclic support \(R=\operatorname{supp}\xi\),
hidden cubic, and a genuine affine \(M_2\) zero at a live-signed-pool
triple of clock \(\rho\). Use the fixed Gauss two-clean
allocation with literal unweighted exterior ghost, physical
\(i,j<a<t<\omega\), and the ordinarily weighted pole \(\omega\).
Suppose physical \(a\) is stage ten with the three repeated
classes \(0,a,\rho\) in its inclusive prefix after separating
the actual pure \(s\) coordinate. Then the second proper clean
\(t\) cannot be nonadjacent to \(a\). This includes physical
\(t=12\) with exactly one intervening row; fewer repeats and
other first-clean positions are not addressed.

## 1. Two genuine inputs with zero first-clean prefix

Use the
[true grade-six commutator cut](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-stage-ten-three-repeat-commutator/README.md).
The three pairs through \(a\) are the literal ghost \(O\)
and off-pole \(R\) origin \(o\), the exterior \(a\) and
off-pole \(R\) peer \(a'\), and the unweighted pole peers
\(i,j\). There are also the actual \(s\) coordinate and
three off-pole \(R\) singleton raws of distinct clocks
different from \(0,a,\rho\), with monic hull \(W_3\).
At least two of these last three are genuinely live
\(v=P(c)\ne0\), by that cut. Here \(P\) is the original
monic Gauss complementary quartic and \(v\in F_4\)
is the true fourth head. The weighted external \(a\)
has \(F_7|_a=0\); at \(O\) all true pure values vanish.

The first input is the genuine grade-six nodal field
\(p(c)-p(c_s)e_s\) with
\[
                       p=X(X-a)(X-\rho)W_3 .
\]
It is zero on every original row through \(a\).
For the second input let
\(S_{12}=\xi_i+\xi_j\), \(S=S_{12}+\xi_\omega\ne0\).
Let the genuine \(z_\rho\in F_6\) be supported on the
actual two unweighted peers with nonzero entries there and
\(\xi^\mathsf Tz_\rho=0\).

* If \(S_{12}\ne0\), take the scalar \(Q_5\) of degree
  at most five with values on the six distinct clocks
  \[
   Q_5(0)=Q_5(a)=0,\quad
   Q_5(w)=-P(w)w(w-a)\ (W_3(w)=0),\quad
   Q_5(\rho)=-S P(\rho)\rho(\rho-a)/S_{12}.
  \]
  The field \(Q_5(c)+C(C-aI)v\) is zero at the first two
  ordinary labels and both corresponding \(R\) peers,
  as well as at the three other singleton raws. At the
  pole pair its signed sum is zero by its last interpolation
  condition and the actual first pole moment
  \(\xi_i v_i+\xi_j v_j=S P(\rho)\).
  Thus the two pole values are proportional to the exact
  supported \(z_\rho\); subtract that pure direction and
  separately clear the literal physical \(s\) coordinate
  with \(e_s\).
* If \(S_{12}=0\), take \(Q_5=X(X-a)W_3\).
  Its only possible nonzero values through \(a\), apart
  from \(s\), are the equal values at \(i,j\).
  The two true values of \(z_\rho\) there are equal,
  since \(\xi_i=-\xi_j\) and \(\xi^\mathsf Tz_\rho=0\).
  Clear both by this one pure direction and clear \(s\)
  separately.

In both cases the resulting second input is true \(E_6\)
with model \(Q_5\), and is zero through the actual \(a\).
We do not lower the grade of \(z_\rho\) to five.
The polynomial \(Q_5\) is nonzero: in the nonzero-pair-sum
case its specified \(\rho\) value is nonzero, and in the
zero-pair-sum case it is the displayed monic polynomial.

## 2. Actual next diagonal and the five-root determinant

If \(t\) is nonadjacent, the very next physical row
after \(a\) is a true off-pole \(R\) raw; call its
clock \(d\). It differs from all six nominal labels just
used, since the same clocks \(0,a,\rho\) already have
actual \(R\) representatives and all off-pole \(R\)
clocks are singleton. Its possible coincidence with a
later exterior label such as numerical \(t\) does not
affect this distinctness. In particular \(p(d)\ne0\).
The original \(K=CA-AC-A^2\) kills the first input by
the true grade-six cut. At this first possible support
its actual value is \(-A_{dd}^2 p(d)\), so \(A_{dd}=0\).
Consequently the actual \(A\) advances of **both**
inputs are zero on every physical row through \(d\):
the input is zero through \(a\), and the only next
diagonal is zero. No row after \(d\) is used.

Write \(Jq(X)=\int_0^X q\).
The two true pure errors after subtracting \(Jp(c),JQ_5(c)\)
are in \(F_7=Z+v\mathcal P_3(C)\). At the original exterior
endpoints \(O,a\) these pure errors are zero and the
actual \(A\) reads are zero. Thus their scalar primitives
are zero at \(0,a\). Their derivatives \(p,Q_5\) are
also zero there by the actual models just constructed
at those two clock labels, which are shared by the
off-pole \(R\) peers. Hence
\[
         Jp=X^2(X-a)^2 T_3,\qquad
         JQ_5=X^2(X-a)^2 T_2,
              \qquad \deg T_3=3,\quad 0\ne T_2\in\mathcal P_2 .
\tag{1}
\]
The exact degree of \(T_3\) follows from the monic degree-six
\(p\), and \(T_2\ne0\) from \(Q_5\ne0\) in characteristic zero.

At the two original off-pole \(R\) peers \(o,a'\) of
these exact endpoint clocks, the pure \(Z\) part vanishes
and \(v=P(0),P(a)\ne0\). The true zero \(A\) reads and
(1) show that each actual degree-three head-error
coefficient vanishes at both \(0,a\). Denote the two
coefficients by \(X(X-a)L_1(X),X(X-a)L_2(X)\), with
\(\deg L_1,\deg L_2\le1\).
Now read through \(d\) at the three actual \(W_3\) roots
and the one new actual off-pole clock \(d\).
Substituting \(v=P\) there and dividing only by the
nonzero \(X(X-a)\) shows that both
\[
          X(X-a)T_3+P L_1,\qquad X(X-a)T_2+P L_2
\tag{2}
\]
vanish at those four distinct nodes. Thus
\(D=T_3 L_2-T_2 L_1\) vanishes at all four, without
dividing by a potentially zero head value.

There is a fifth root of \(D\) at \(\rho\).
Sum the two actual zero \(A\) reads at \(i,j\) against their
individual signed \(\xi\) entries. The genuine \(Z\)
pole part drops out and the true \(\xi\)-weighted \(v\)
sum is \(S P(\rho)\ne0\). Using (1) and cancelling
\(\rho(\rho-a)\ne0\) gives, for \(j=1,2\),
\[
        S_{12}\rho(\rho-a)\,T^{(j)}(\rho)
                         + S P(\rho) L_j(\rho)=0 ,
          \qquad T^{(1)}=T_3,\quad T^{(2)}=T_2 .
\tag{3}
\]
Thus \(L_1(\rho),L_2(\rho)\) have the same scalar
proportionality to the respective \(T\) values (also
when \(S_{12}=0\)). Hence \(D(\rho)=0\).
The five points are distinct and \(\deg D\le4\);
therefore \(D\) is the zero polynomial.

## 3. The polynomial identity is impossible

If \(L_2=0\), then \(T_2\ne0\) and \(D=0\) force
\(L_1=0\); the first of (2) then gives four distinct
roots of the nonzero cubic \(T_3\), impossible.
If \(L_1=0\), the identity likewise implies \(L_2=0\).
Thus both are nonzero. Degree comparison in
\(T_3 L_2=T_2 L_1\) now makes \(L_2\) a nonzero
constant (linear would give degree four versus at
most three), \(L_1\) genuinely linear, and \(T_2\)
degree two. Put \(N=L_1/L_2\), a nonconstant affine
polynomial. We have
\[
                            Jp=N\,JQ_5 .
\tag{4}
\]
If \(S_{12}=0\), (3) would make \(L_2(\rho)=0\),
contradicting its nonzero constant value.

If \(S_{12}\ne0\), use at least two of the true live
\(W_3\) roots \(w\). At each, \(p(w)=0\), its actual
interpolation gives \(Q_5(w)=-P(w)w(w-a)\), and its
original \(AF\) read gives
\((JQ_5)(w)=-P(w)w(w-a)L_2\).
Differentiating (4) at each such clock gives
\[
       0=-P(w)w(w-a)\,[N(w)+N' L_2].
\]
All three front factors are nonzero at these two
distinct true live clocks. A nonconstant affine
\(N\) cannot give the same value \(-N' L_2\) at
both. This is the contradiction for nonzero \(S_{12}\).

Thus the proposed nonadjacent physical order is impossible
in this exact stage-ten three-repeat leaf. Together with
the
[separate adjacent exclusion](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-stage-ten-three-repeat-adjacent-exclusion/README.md)
this removes the leaf for every later physical \(t\).
It uses no statement about a second post-\(a\) diagonal,
any intervening entry beyond the first off-pole \(d\),
or a numerical Lobatto rule. No replay or unrestricted
stage-count change is claimed.
