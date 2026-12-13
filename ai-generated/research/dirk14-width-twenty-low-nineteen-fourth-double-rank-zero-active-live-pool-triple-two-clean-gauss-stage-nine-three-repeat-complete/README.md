# The stage-nine three-repeat Gauss prefix is impossible

**Exact scope.** Let an original real ordinary width-twenty
DIRK14 tableau have \((e_6,\ldots,e_{12})=(12,14,15,16,18,19,20)\),
\(\dim U=0,\ f_5=3\), strict cyclic support \(R=\operatorname{supp}\xi\),
hidden cubic, and an actual affine \(M_2\) zero at a live-signed-pool
triple of clock \(\rho\). Take the fixed Gauss two-clean residual
with literal unweighted exterior ghost and physical
\(i,j<a<t<\omega\), where \(i,j\) are the two unweighted pole peers,
\(a,t\) the ordinary proper cleans and \(\omega\) the unique
ordinarily weighted pole. In this setting \(a\) cannot be stage nine
with all three repeated classes \(0,a,\rho\) in its inclusive
prefix, after separating the genuine pure axis \(s\).
No Lobatto condition is used.

## 1. Actual degree-five nodal input and its two advances

The [prefix floor, §§1 and 3](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-prefix-floor/README.md)
pays \(e_s\in F_3\), the literal zero \(O\), the true vanishing
of \(F_6,F_7\) at the exterior clean \(a\), and the complete
raw count. Besides \(s\), the inclusive stage-nine prefix has
the three pairs \(O,o\) at zero, \(a,a'\) at the numerical
clock \(a\), and \(i,j\) at \(\rho\), as well as two distinct
off-pole \(R\) singleton raws whose clocks differ from \(0,a,\rho\).
Here \(o,a'\) are actual off-pole \(R\) raws, not exterior
cleans. Let \(W_2\) be the monic hull of the two singleton
clocks and set
\[
                    p(X)=X(X-a)(X-\rho)W_2(X).
\]
The original input \(F=p(c)-p(c_s)e_s\) is true \(E_5\)
with scalar model \(p\); its actual \(s\) coordinate is cleared
even if \(s\) has a repeated numerical clock, and all other
rows through \(a\) are zero by their actual nodal factors.
Thus \(AF\) and \(ACF\) are zero through \(a\).
These advances have grades at most six and seven, respectively;
\(CF\) is true \(E_6\) with model \(Xp\).
Reading at the actual clean \(a\), the paid pure errors vanish,
so
\[
                    \int_0^a p=0,\qquad \int_0^a Xp=0 .
\tag{1}
\]
The second equality uses the true grade-seven advance \(ACF\),
not ordinary degree-seven quadrature of the prefix.

Under \(Y=X/a,\ r=\rho/a\), the respective scalar factors
in (1) are \(a^4\) and \(a^5\), with \(a\ne0\).
It follows that \((Y-r)W_2(aY)\) is orthogonal to
\(\mathcal P_1\) for weight \(Y(1-Y)\) on \([0,1]\).
As in the [pencil rank proof, §2](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-stage-nine-pencil/README.md#2-exact-rank-of-the-polynomial-pencil),
write
\[
 \begin{split}
 J_2(Y)&=Y^2-Y+\tfrac15,\qquad
 J_3(Y)=Y^3-\tfrac32Y^2+\tfrac9{14}Y-\tfrac1{14},\\
 q_r(Y)&=70[J_2(r)J_3(Y)-J_3(r)J_2(Y)],\qquad
 S_r(Y)=q_r(Y)/(Y-r).
 \end{split}
\]
The exact divisibility is polynomial. Since the two
Jacobi polynomials have no common root, the orthogonal
line of multiples of \(Y-r\) gives
\(W_2(aY)=\gamma S_r(Y)\) for a real \(\gamma\ne0\).
In particular \(S_r\) has degree two and distinct actual
roots, namely the two normalized off-pole singleton clocks.

## 2. Fixed-field determinant from the actual repeated reads

The
[live-triple bands, §2](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-active-pole-census/README.md#2-the-triples-genuine-weighted-pole-and-its-clean-moment)
pay \(AF-(Jp)(c)\in F_6=Z+v\mathcal P_2(C)\), with
\(Z\) supported on the actual \(s\) axis and pole block,
and \(v=P(c)\) off-pole on \(R\).
Here \(P\) is the actual monic Gauss complementary quartic
to \(a,t,\rho\). Write \(U_2\) for this degree-two coefficient
of \(v\). At the two original off-pole rows \(o,a'\),
\(AF=0\) and the \(Z\) part vanishes. The scalar values
\(Jp(0),Jp(a)\) are zero, and the head values
\(P(0),P(a)\) are nonzero. Thus
\[
                          U_2(X)=\beta X(X-a)
\]
for a real \(\beta\); the case \(\beta=0\) is allowed.
At each of the two true raw roots \(d\) of \(W_2\),
the same zero \(AF\) read gives
\[
                        (Jp)(d)+P(d)\beta d(d-a)=0 .
\tag{2}
\]
This no longer spends a repeat witness at either
numeric endpoint; it uses the two other actual
off-pole singleton coordinates.

Put \(\widehat P(Y)=a^{-4}P(aY)\) and
\(\mathfrak J(Y)=\int_0^Y z(z-1)q_r(z)\,dz\).
As both its value and derivative vanish at \(0,1\),
\(T=\mathfrak J/[Y^2(Y-1)^2]\) is a polynomial of
degree at most two. The exact scalings are
\[
 p(aY)=a^3\gamma Y(Y-1)q_r(Y),\qquad
 (Jp)(aY)=a^4\gamma\mathfrak J(Y),\qquad
 \beta(aY)(aY-a)=\beta a^2Y(Y-1).
\]
Divide (2) by \(a^4\gamma\) and by the nonzero
\(Y(Y-1)\) at those roots. It gives
\[
               Y(Y-1)T+\frac{\beta a^2}{\gamma}\widehat P
                                 \equiv0\pmod{S_r}.
\tag{3}
\]
Indeed the displayed polynomial is zero at the two distinct
roots of this degree-two divisor. No \(P\)-value was divided
out to derive (3).

In the fixed Gauss number field, take the two remainder
coefficient columns of \(Y(Y-1)T\) and \(\widehat P\)
in the basis \(1,Y\) modulo \(S_r\). Relation (3) forces
their \(2\times 2\) determinant to be zero in that field,
since it is zero in the real embedding. In particular
\(\beta,\gamma\) and all raw tableau entries have been
eliminated before any local reduction. These are literally
the same two fixed coefficient columns as in the
[single-repeat exclusion, §§2–3](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-stage-nine-single-repeat-complete/README.md),
now reached by the independent nodal input with both
repeated off-pole reads.

For clarity the inherited valuation contradiction uses
the common \(7\)-adic Gauss place with uniformizer \(\pi\),
\(v_\pi(7)=6\). The actual degree-two \(S_r\) has leader
of order six and reduces to \(2(Y+1)\), so its roots
are \(d_0\equiv-1\pmod\pi\) and \(v_\pi(d_\infty)=-6\).
At the first root, \(Y(Y-1)T/\widehat P\) is a unit:
\(\widehat P\equiv(Y-1)^4\) and
\(\mathfrak J(d_0)\equiv1\).
At the second root, \(\widehat P(Y)/Y^4\) is a unit,
whereas \(T(Y)/Y^2\) has order at least six by its
integral coefficients and its quadratic leader of
order six. Thus the same ratio has order at least six
there. Equation (3), with the real variables already
removed by the fixed determinant, would identify
these two different valuations. This is impossible.

## 3. Stage-nine dispatch

The pole pair is always repeated. The
[prefix floor, §3](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-prefix-floor/README.md#3-the-two-open-stage-nine-patterns)
exhausts the possibilities by one, two or three repeated
classes after separating \(s\), and excludes exactly two
by full genuine \(E_5\) of the inclusive prefix.
The [single-repeat proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-active-live-pool-triple-two-clean-gauss-stage-nine-single-repeat-complete/README.md)
excludes one, and §§1–2 here exclude three.
Together with that prefix floor's exclusion of \(a\le8\),
the exact fixed Gauss late-pole two-clean residual
therefore requires physical \(a\ge10\).
That later range remains open, and this dispatch does
not include a weighted exterior origin, any different
tuple, or an unrestricted DIRK14 bound.
No numerical replay was used.
