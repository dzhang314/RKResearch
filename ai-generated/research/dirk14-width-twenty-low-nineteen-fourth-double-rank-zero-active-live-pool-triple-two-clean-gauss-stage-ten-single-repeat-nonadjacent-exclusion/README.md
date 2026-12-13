# The stage-ten Gauss single-repeat prefix cannot have a nonadjacent second clean

**Exact scope.** Take an original real ordinary width-twenty
DIRK14 tableau with \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(\dim U=0,\ f_5=3\), strict cyclic support \(R=\operatorname{supp}\xi\),
hidden cubic, and a genuine affine \(M_2\) zero at a live-signed-pool
triple of clock \(\rho\). Use the fixed Gauss two-clean allocation
with literal unweighted exterior ghost and physical
\(i,j<a<t<\omega\), where \(i,j\) are the two unweighted pole
peers and \(\omega\) the ordinarily weighted pole. Suppose
physical \(a\) is stage ten with only the pole repeat in the
inclusive prefix after separating the actual \(s\) coordinate.
Then \(t\) cannot be nonadjacent either. No later first-clean
position is excluded.

## 1. Two-dimensional prefix kernel and the true next off-pole reads

Use the [single-repeat adjacent proof, §§1–2](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-stage-ten-single-repeat-adjacent-exclusion/README.md).
It pays the original \(F_6=Z+v\mathcal P_2(C)\),
\(F_7=Z+v\mathcal P_3(C)\), and
\(Z=\mathbb R e_s+\mathbb R z_\rho\) with same-clock
pure axes. Here \(v\in F_4\) is \(P(c)\) off-pole \(R\)
for the monic complementary quartic \(P\), and
\(\xi_i v_i+\xi_j v_j=S P(\rho)\) for
\(S=\xi_i+\xi_j+\xi_\omega\ne0\).
Let \(S_{12}=\xi_i+\xi_j\).
The prefix includes \(O,s,i,j,a\) and five additional
actual off-pole \(R\) singleton raws, with distinct
clocks forming the hull \(W_5\), different from \(0,a,\rho\).
At least four \(W_5\) heads are live.

The space of true \(E_6\) inputs zero through \(a\) is
exactly two-dimensional. Its inputs have real representation
\(f=Q(c)+vD(C)+z\), \(z\in Z\),
\(D\in\mathcal P_2\), \(Q\in\mathcal P_6\), with
\[
 Q(0)=Q(a)=0,\quad Q(w)=-P(w)D(w)\quad(W_5(w)=0),\quad
              S_{12}Q(\rho)+S P(\rho)D(\rho)=0 .
\tag{1}
\]
The seven distinct clocks give the interpolant \(Q\),
and the final genuine same-clock condition leaves
a two-dimensional subspace in \(D\); it is nontrivial
on \(D=X(X-a)\). The actual \(s,z_\rho\) coordinates
are cleared in the physical kernel, and the map to \(Q\)
is injective by four live \(W_5\) nodes. These are exactly
the original grade-six fields, not arbitrary coefficient
vectors. The parent proves \(Kf=0\) for all of them,
where \(K=CA-AC-A^2\) uses the original \(F_8\) line and
the four live heads.

If \(t\) is not adjacent, the next actual row after \(a\)
is an off-pole \(R\) raw, of clock \(d\).
It is different from \(\rho\) and the five earlier
off-pole \(R\) clocks. It can numerically equal \(0,a\)
or \(t\); the argument does not assume otherwise.
If all the kernel inputs vanish there, their \(A\)
advances vanish there by actual lower triangularity.
If one is nonzero, its \(K\) read is
\(-A_{dd}^2 f_d=0\), so the actual diagonal
\(A_{dd}=0\), again making every kernel advance zero
at \(d\). This pays the shared physical zero through
that raw without claiming its diagonal is always zero.

Take any basis \(f_0,f_1\) and let \(Q_j,D_j\) be its
data in (1). Write \(F_j=JQ_j\), \(Jq(X)=\int_0^X q\).
The pure grade-seven error of \(Af_j\) is in
\(Z+vU_j(C)\) for \(U_j\in\mathcal P_3\).
The zero actual reads at \(O,a\) and their pure vanishing
give \(F_j(0)=F_j(a)=0\), and (1) pays the derivative
zeros there. Thus \(H=X^2(X-a)^2\) divides each \(F_j\).
At all five true off-pole \(W_5\) raws and at the new
off-pole \(d\), the actual zero advances give
\[
                        F_j(w)+P(w)U_j(w)=0 .
\tag{2}
\]
At the physical pole pair \(i,j\), summing the actual
zero \(A\) reads against their individual signed
\(\xi\) values gives
\[
                    S_{12}F_j(\rho)+S P(\rho)U_j(\rho)=0 .
\tag{3}
\]
The actual \(z_\rho\) support cancels in this sum.

It follows that
\[
                (F_1/H)U_0-(F_0/H)U_1=0
                  \quad\text{as a polynomial}.
\tag{4}
\]
Indeed it has degree at most six, and vanishes at the
five distinct \(W_5\) roots and at \(d,\rho\).
At \(d=0\) or \(a\), equation (2) gives both \(U_j(d)=0\)
since \(P(d)\ne0\), paying that root without dividing
by \(H(d)\). At \(\rho\) use (3) and \(H(\rho)\ne0\).
None of \(F_j,U_j\) is identically zero: the models
are independent, and \(U_j=0\) would force \(F_j\)
to vanish at all \(W_5\) roots besides its two double
endpoint zeros, exceeding degree seven.

## 2. Cut the possible dead singleton

If a \(W_5\) head is dead at \(b\), (1) and (2)
make both \(F_j,Q_j\) vanish there. The two-dimensional
primitive image then equals
\[
             B\,\mathcal P_1,\qquad B=X^2(X-a)^2(X-b)^2,
\]
by its degree-seven cap and distinct double roots at
\(0,a,b\). Choose the basis with \(F_0=B,\ F_1=XB\).
At the other four live \(W_5\) roots, (2) forces
\(U_1-XU_0=0\); at \(\rho\) the same follows from (3)
and \(S P(\rho)\ne0\), also when \(S_{12}=0\).
Those five distinct roots make this degree-four
polynomial identically zero, so \(\deg U_0\le2\).
At the four live \(W_5\) roots, differentiating
\(F_1=XF_0\) and using (1),(2) gives
\(D_1-XD_0=U_0\). Its degree is at most three,
so this too is an identity. Thus \(D_0\) is affine.

The original \(Cf_0\) is then true \(E_6\): \(Q_0=B'\)
has degree five, \(vD_0(C)\) is in \(F_5\), and \(C\)
preserves both actual axes of \(Z\) by their
single-clock supports. It is zero through \(a\);
the original \(A\)-read at the actual exterior \(a\)
pays \(\int_0^a XQ_0=0\) in grade seven.
Integration by parts makes this \(-\int_0^a B\),
strictly negative because \(a>0\).
Thus all five \(W_5\) heads must be live.

## 3. The live-head derivative identity and its affine quotient

Choose an echelon basis of the two independent scalar
models, \(\deg Q_0<\deg Q_1\); this is possible by
eliminating their leading coefficients. In the real
rational function field, (4) says
\[
                       R_1=F_1/F_0=U_1/U_0 .
\]
This quotient has positive degree at infinity.
Differentiate the polynomial identity \(F_1U_0=F_0U_1\).
At a true live \(W_5\) root \(w\), insert
\(Q_j(w)=-P(w)D_j(w)\) from the input read and
\(F_j(w)=-P(w)U_j(w)\) from the actual zero advance.
Dividing there by the known nonzero \(P(w)\) gives
\[
             D_1 U_0-D_0 U_1+U_1 U'_0-U_0 U'_1=0 .
\tag{5}
\]
If \(S_{12}\ne0\), (1),(3) give exactly the same
two substitutions at the actual pole label, with
common multiplier \(-S P(\rho)/S_{12}\ne0\).
Thus (5) holds at six distinct labels; its polynomial
degree is at most five, so it is identically zero.

If \(S_{12}=0\), (1) gives \(D_j(\rho)=0\) and the
independent actual (3) gives \(U_j(\rho)=0\).
Write \(D_j=(X-\rho)\bar D_j\) of affine quotient
and \(U_j=(X-\rho)\bar U_j\) of quadratic quotient.
In (5) the derivative terms arising from the
common factor cancel exactly: the whole expression
has factor \((X-\rho)^2\) and the quotient is
\(\bar D_1\bar U_0-\bar D_0\bar U_1+
  \bar U_1\bar U'_0-\bar U_0\bar U'_1\).
This can be cancelled at the five actual
off-pole roots \(W_5\); the quotient has degree
at most three, hence vanishes identically.
Thus the same polynomial identity is paid without
differentiating an assumed pole relation in this
zero-pair-sum branch. In either case (5) gives the
exact rational identity
\[
                          D_1-R_1 D_0=U_0 R_1'.
\tag{6}
\]

Now let \(V_j=(F_j+P U_j)/W_5\).
Equation (2) makes these polynomials of degree at most
two, also vanishing at \(d\) since \(W_5(d)\ne0\)
and the actual read there is zero. **Both \(V_j\)
are nonzero**: if \(F_j=-P U_j\), the two double
endpoint roots of \(F_j\) and \(P(0),P(a)\ne0\)
would give two double roots of the degree-at-most-three
\(U_j\), hence \(U_j=F_j=0\), impossible. Their
true rational ratio is \(V_1/V_0=R_1\).
As they share the actual root \(d\) and \(R_1\)
has positive degree at infinity, \(V_0\) is linear
and \(V_1\) quadratic. Cancelling their common
linear factor proves \(R_1\) is genuinely affine.

It follows from \(F_1=R_1F_0\) that \(\deg F_0\le6\),
hence \(\deg Q_0\le5\). Also \(\deg U_0\le2\)
from \(U_1=R_1U_0\), and (6) makes \(D_0\) affine
(otherwise \(R_1D_0\) has degree three while the
other two terms have degree at most two).
Therefore \(Cf_0\) again is a true \(E_6\) field:
\(XQ_0\) has degree at most six, \(vD_0(C)\) is
true \(F_5\) before the clock step, and \(C\) preserves
the actual same-clock \(Z\) axes. It vanishes on the
whole actual prefix through \(a\).
By the exact two-dimensional kernel, its scalar model
obeys
\[
                         XQ_0=\alpha Q_0+\beta Q_1
\]
for real constants, with \(\beta\ne0\) because
\(XQ_0\) has larger degree than the nonzero \(Q_0\).
Differentiate \(F_1=R_1F_0\); substituting
\(Q_1=R_1Q_0+R_1'F_0\) gives
\[
                   F_0=\frac{X-\alpha-\beta R_1}
                                      {\beta R_1'}\,F_0'.
\]
The multiplier is affine because \(R_1\) is affine
with nonzero slope. The nonzero \(F_0\) vanishes at
both \(0,a\); at either root its derivative has
one lower multiplicity, so the multiplier would
have to vanish at both distinct points.
An affine nonzero polynomial cannot; an identically
zero multiplier would give \(F_0=0\). This contradiction
closes every nonadjacent second-clean position in
the stated stage-ten single-repeat leaf.

## 4. Scoped stage-ten dispatch

Only one, two or three repeated classes are possible
after separating \(s\), and the pole repeat is compulsory.
The [exactly-two-repeat proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-stage-ten-two-repeat-complete/README.md)
excludes two for all \(t\).
The [three-repeat proof and its adjacent parent](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-stage-ten-three-repeat-nonadjacent-exclusion/README.md)
exclude three. The [single-repeat adjacent proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-stage-ten-single-repeat-adjacent-exclusion/README.md)
and this proof exclude one. Thus stage ten is
impossible in the exact two-clean Gauss live-triple
late-pole chart. The earlier first-clean floors then
leave \(a\ge11\), open, without a new unrestricted
stage bound. No replay was used.
