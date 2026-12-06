# M4-double missing rank three: the unique uninterrupted mark must have scalar degree five

**Scoped theorem.** Use the original real ordinary width-twenty order-fourteen tuple
\[
                  (e_6,e_7,e_8,e_9,e_{10},e_{11})
                         =(13,15,16,17,19,20)
\]
with zero reverse invariant core, \(C(2)\), live numerical \(q\)-pools, invariant forward rank three, and invariant \(F_4\subset U\) of rank two. In the missing-refund case suppose the literal origin and first six distinct nonzero base-live retained rows are uninterrupted. The unique affine/scalar match from the [one-cut interpolation proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-one-cut-interpolation/README.md) must have scalar polynomial of degree **exactly five**. This closes all scalar degrees at most four, with no restriction on later numeric-zero copies.

Moreover, if the matching affine mark is nonconstant with a nonzero root \(\rho\) and divides its scalar polynomial \(P\), then \(\rho\) must be among the first six labels and the head there must differ from \((P/R)(\rho)\). In particular in the [pooled triple literal cut](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-triple-pooling-reduction/README.md), if its later cut clock \(\sigma\) is distinct from the six uninterrupted proper debuts, the unique matching mark cannot vanish at \(\sigma\). This last exclusion does not require an absence of later numeric-zero copies. These are restrictions on the uninterrupted missing-cut cases, not an unrestricted width exclusion or a closure of the remaining scalar degree-five matches and interpositions.

## 1. A monomial head on six uninterrupted proper rows is impossible

Use the actual numerical laws, including the unrestricted cubic scalar and marked bank, from the one-cut interpolation proof. Write \(T=\pi AE,\ \beta=\pi\mathbf1,\ g=\pi h\), with nonzero bases normalized to one, and \(Jp(x)=\int_0^x p(t)\,dt\). For every \(\deg p\le6\) and \(\deg R\le2\) we genuinely have
\[
                    T(\beta p)-\beta Jp\in g\mathcal P_3,
                         \qquad T(gR)\in g\mathcal P_3 .
\tag{1}
\]
In particular no degree-five cut is needed for these laws. There is a literal first row of base one, clock zero and head zero. Let \(t_1,\ldots,t_6\) be its first six distinct nonzero base-live successors, with no extras in this prefix.

Suppose \(g_i=W(t_i)\) on those six proper witnesses, where \(W=\kappa x^m,\ \kappa\ne0,\ 1\le m\le4\). Define \(Z=\beta W-g\). For \(k=0,1,2\) the genuine numerical input \(C^kZ\) vanishes through the entire initial six-prefix, hence so does its actual image by causality. Since \(\deg(x^k W)\le6\), (1) gives \(T(C^k Z)=\beta J(x^kW)-gQ_k\) for \(\deg Q_k\le3\). At the six proper witnesses \(g_i=W(t_i)\ne0\); using the monomial primitive, this determines \(Q_k=x^{k+1}/(m+k+1)\) identically (at least four distinct roots for the cubic difference). We have proved the three **global** numerical identities
\[
                   T(C^k Z)=\frac{C^{k+1}Z}{m+k+1},
                                 \qquad k=0,1,2 .
\tag{2}
\]
They hold regardless of the original degree-five evaluation cut.

At the earliest retained row with nonzero clock and nonzero \(Z_i\), if any, all preceding nonzero \(Z\)-values can occur only at numeric-zero rows. Thus both actual inputs \(CZ,C^2Z\) are zero on its strict prefix. Comparing their two identities (2) at that row would force its actual diagonal to be simultaneously \(c_i/(m+2)\) and \(c_i/(m+3)\), impossible. So \(CZ=0\) everywhere. In the original spaces \(\pi C(W(\mathbf c)-h)=0\), hence \(CW(\mathbf c)\in F_7\) because \(Ch\in F_7\) and \(U\subset F_6\). But \(xW(x)\) is a nonzero scalar polynomial of degree at most five. Its pure/scalar pairing with itself costs at most \(7+5=12\), and by ordinary scalar quadrature gives the strictly positive integral of its square, contrary to purity. This contradiction permits arbitrary later numeric-zero rows and proves the monomial-head obstruction.

## 2. All low-degree matching scalar polynomials have only two possible shapes before the final exclusions

In the actual missing one-cut setting, the prior theorem pays the unique nonzero affine mark direction \(R\) and corresponding nonzero anchored scalar polynomial \(P\) of degree at most five, with \(P(t_i)=g_i R(t_i)\). The numerical \(Y=\beta P-gR(C)\) passes the true combined grade-five cut. It has zero image through the first six, and the genuine quadratic law reads
\[
                 TY=\beta JP-g Q_2(C),\qquad \deg Q_2\le2.
\tag{3}
\]
Its cubic commutator is zero globally by the first-four live heads and causality. The previous constant-match proof already excludes a constant \(R\) with \(\deg P\le4\).

Suppose \(R\) is nonconstant and \(1\le m=\deg P\le4\). Multiplication of (3) at the six proper witnesses by \(R\) gives the exact polynomial identity
\[
                              R JP=P Q_2 .
\tag{4}
\]
The difference has degree at most six and the seven distinct roots consisting of origin and the six proper labels. Let \(\rho\) be the real root of \(R\). At every root of \(P\), counted over \(\mathbb C\), that is not a root of \(R\), the primitive \(JP\) vanishes with one higher multiplicity, since \((JP)'=P\). The same is true at a multiple root of \(P\) that equals \(\rho\): (4) removes at most one root multiplicity, and then \(JP'=P\) gives the full increase. The sole possible exception is a simple root \(\rho\) of \(P\) with \(JP(\rho)\ne0\). It is necessarily nonzero. Without such an exception the degree \(m+1\) of \(JP\) forces \(P\) to have only the origin as a distinct root. Thus \(P=\kappa x^m\).

If such an exception does exist, \(W=P/R\) is an anchored polynomial of degree \(m-1\le3\). At every actual first-six node different from \(\rho\), the mark coincidence gives \(g_i=W(t_i)\). If \(\rho\) is itself one of those six, (3) and zero image there give \(JP(\rho)=g_i Q_2(\rho)\), while (4), cancelled as a polynomial identity, gives \(JP=WQ_2\). The exceptional condition \(JP(\rho)\ne0\) supplies \(Q_2(\rho)\ne0\), so \(g_i=W(\rho)\) there as well. Thus \(W\) matches the true head on all six witnesses.

Apply (1) to the actual \(CY\): its scalar degree is at most five and marked multiplier of degree two, so zero image through the first six gives \(J(xP)=W Q_3\) at those nodes for some \(\deg Q_3\le3\). This is identically true since both sides have degree at most six and zero origin. At every root of \(W\), both \(JP=W Q_2\) and \(J(xP)=W Q_3\) vanish. These roots are not the exceptional simple root \(\rho\); their multiplicities in \(P\) equal those in \(W\). Since \(J^2P=xJP-J(xP)\), with \((J^2P)'=JP\) and \((J^2P)''=P\), each such root of multiplicity \(r\) contributes multiplicity \(r+2\) to \(J^2P\). If \(W\) has \(k\) distinct roots, their contribution is \(m-1+2k\le m+2\), hence \(k\le1\). Since \(W\) is nonzero and anchored, it must be monomial. The previous section's actual monomial-head obstruction excludes this exception branch completely.

Thus only a monomial matching scalar \(P=\kappa x^m\), \(1\le m\le4\), remains. By (4) the actual quadratic multiplier is \(Q_2=xR/(m+1)\), so \(TY=CY/(m+1)\). If \(R(0)=0\), the numerical \(Y\) vanishes on all numeric-zero rows, and its first nonzero pivot, if any, would have nonzero clock. At such a pivot \(\mathcal D Y=0\) forces its literal diagonal zero, contrary to \(TY=CY/(m+1)\). Hence \(Y\equiv0\). This would make the original \(P(\mathbf c)-hR\in U\subset F_6\), so \(P(\mathbf c)\in F_6\) and its positive square integral would contradict purity. Thus \(R(0)\ne0\), and its root \(\rho\ne0\).

## 3. Monomial scalar with an affine nonzero pole: the fixed terminal numerator excludes every low degree

Normalize \(R=x-\rho\) by absorbing its nonzero leading coefficient into \(\kappa\) and write \(P=\kappa x^m\). Its mark coincidence ensures \(t_i\ne\rho\), since \(P(t_i)\ne0\). Let \(V=\prod_{i=1}^6(x-t_i)\). Interpolate the actual projected head on the first six proper witnesses and literal zero by the unique anchored polynomial \(W\) of degree at most six. Their exact head values are \(g_i=P(t_i)/R(t_i)\). Thus
\[
                            RW-P=\gamma xV .
\tag{5}
\]
The difference has degree at most seven and the seven roots; its coefficient \(\gamma\ne0\) by evaluation at the real nonzero \(\rho\), since \(V(\rho)\ne0,\ P(\rho)\ne0\). In particular \(W\) has degree six with leading coefficient \(w_6=\gamma\).

The input \(\beta W-g\) has zero actual value and output through the initial six; its scalar degree is at most six and marked degree zero, so the unrestricted (1) gives a cubic multiplier \(Q\) with \(JW(t_i)=g_i Q(t_i)\). Therefore \(RJW-PQ\) has the six proper roots and zero origin, degree eight, with leading coefficient \(\gamma/7\) (since \(\deg(PQ)\le7\)). We obtain
\[
                  RJW-PQ=\gamma(x/7+\eta)xV
\tag{6}
\]
for some real \(\eta\). If \(m\ge2\) then the origin zero on the left has multiplicity at least two, hence \(\eta=0\). Subtract \((x/7+\eta)\) times (5); the exact result, with \(\gcd(P,R)=1\) because \(\rho\ne0\), is
\[
              JW-(x/7+\eta)W=P S,\qquad
                         Q-(x/7+\eta)=R S,\quad \deg S\le2 .
\tag{7}
\]
All these relations came from the true cubic bank, independent of the lower cut.

If \(m\ge3\), \(\eta=0\), the first relation in (7) is divisible by \(x^m\). At degrees \(j<m\) the coefficient of its left side is \((1/j-1/7)w_{j-1}\) for \(j\ge1\), all these factors nonzero. Thus \(W\) has a double origin root. But then \(RW-P\) has a double origin root, contradictory to (5), where \(V(0)\ne0\). This handles \(m=3,4\).

For \(m=2\), \(\eta=0\) and the right side of (7) has degree at most four. Comparing degrees five and six forces \(w_4=w_5=0\), so
\[
 W=w_1x+w_2x^2+w_3x^3+w_6x^6,\qquad
 V=x^6-\rho x^5+0x^4+\cdots
\]
by (5). Now work in the original absolute physical clocks (no clock dilation is needed). The true terminal card is \(gR_3=xD,\ \deg R_3\le3,\ D=L_7'/56\), with fixed polynomial
\[
                D=429x^6-1287x^5+1485x^4-825x^3+225x^2-27x+1 .
\]
All six actual heads are nonzero because \(P\) is monomial and no proper donor is the affine root. Hence these are actual dirty rows (a weighted clean has zero head). Multiplying the terminal card by \(R\) gives
\[
                   \kappa x^{m-1}R_3-DR=(-429x+b)V
\tag{8}
\]
for some real \(b\), by the six proper roots, degree seven and the leading coefficient. At \(m=2\), the first term on the left has degree at most four. Comparing the coefficients of \(x^6,x^5\) therefore gives \(b=1287\) and then \(-1485=0\), impossible.

For \(m=1\), the parameter \(\eta\) in (6) may be arbitrary. The right side of (7) now has degree at most three. At degrees \(j=6,5,4\), coefficient comparison gives
\[
                  w_5=42\eta w_6,\quad
                  w_4=735\eta^2 w_6,\quad
                  w_3=6860\eta^3 w_6 .
\]
These hold even at \(\eta=0\). Hence (5) gives the three coefficients of the actual monic six-root hull
\[
 \begin{split}
 [x^5]V&=42\eta-\rho,\\
 [x^4]V&=735\eta^2-42\rho\eta,\\
 [x^3]V&=6860\eta^3-735\rho\eta^2 .
 \end{split}
\]
The first term in (8) has degree at most three. Its coefficient of \(x^6\) gives \(b=1287+18018\eta\), that of \(x^5\) gives
\[
                    F=441441\eta^2+54054\eta+1485=0,
\]
and that of \(x^4\) gives
\[
              G-\rho F=0,\qquad
              G=10300290\eta^3+945945\eta^2-825 .
\]
Thus \(F=G=0\) is necessary. But the two polynomials are coprime over \(\mathbb Q\): their primitive pseudo-Euclidean remainders, up to harmless nonzero constants, are successively \(84\eta+5\) and a nonzero constant. The two replay modes check these coefficient identities and the coprimality by exact Euclidean or independent Sylvester determinant arithmetic. There is no inversion of a real unknown parameter. This excludes \(m=1\), and proves that the unique coincidence has scalar degree exactly five.

## 4. A degree-five match divisible by its nonzero affine root

Suppose a degree-five matching \(P\) is divisible by the nonconstant affine \(R\), with root \(\rho\ne0\), and assume that the head on all six initial proper witnesses is given by \(W=P/R\). This latter assumption holds automatically if \(\rho\) is not among the six labels. If the root is one of the six, its head match is retained as an explicit premise here. We need only the actual six-head matching condition (in the pooled literal case the root is outside the six).

Since \(W\) has degree four and is anchored (\(R(0)\ne0\)), zero image in (3) gives the identity
\[
                              JP=W Q_2
\tag{9}
\]
by the seven distinct roots in degree at most six. Normalize \(R=x-\rho\). Let \(\nu\ge1\) be the order of vanishing of \(W\) at zero (\(\nu\le4\)). Its degree and leading coefficient in (9) give the quadratic's highest coefficient \(1/6\); comparison of the origin orders gives its linear coefficient \(-\rho/(\nu+1)\) and zero constant. With \(z_*=6\rho/(\nu+1)\), this is
\[
                              Q_2=x(x-z_*)/6 .
\]
Differentiating (9) and \(P=RW\) yields
\[
                  x(x-z_*) W'=(4x-\nu z_*)W .
\]
At any complex root of \(W\) other than zero or \(z_*\), the multiplicity on the left would be one less than on the right, impossible. Thus for some nonzero real scalar
\[
                        W=\kappa x^\nu(x-z_*)^{4-\nu}.
\tag{10}
\]
If \(\nu=4\), \(W\) is monomial, impossible by §1.

Use the actual clocked input \(CY\) in (1): its scalar degree is six and marked multiplier of degree two. Its zero images through the six give \(J(xP)=W Q_3\) there for a cubic \(Q_3\). The difference is of degree at most seven and vanishes at zero and the six proper labels. If \(\nu\ge2\) it has a double origin root, hence is identically zero. At the nonzero root \(z_*\) of (10), \(z_*\ne\rho\) since \(\nu<4\), so both \(JP\) and \(J(xP)\) would vanish there, making \(J^2P\) have multiplicity \(4-\nu+2\). At zero it has multiplicity \(\nu+2\), for a sum of at least eight in degree seven. Contradiction.

The only remaining shape is \(\nu=1\), \(z_*=3\rho\), \(W=\kappa x(x-3\rho)^3\). The degree-seven difference is
\[
                          J(xP)-W Q_3=\alpha xV .
\]
Here \(\alpha\ne0\): otherwise the same double-primitive multiplicity contradiction at zero and \(3\rho\) applies. At \(3\rho\), the first and second derivatives of \(J(xP)\) vanish, since its derivative \(xP\) has a triple root there. The first and second derivatives of \(W Q_3\) vanish there as well. Hence \((xV)'(3\rho)=(xV)''(3\rho)=0\). But \(xV\) has seven distinct real roots; Rolle's theorem and degree counting make its first derivative have six distinct simple real roots, so it cannot have a common root with its derivative. This contradiction closes every actual six-head match \(g_i=(P/R)(t_i)\) with a nonzero affine divisor of \(P\).

In particular, in the literal equal-profile missing case the combined evaluation cut is at its later retained peer \(j\). If the unique matching mark has root \(\rho=\sigma=c_j\), the cut forces \(P(\sigma)=0\), so \(R\mid P\). In the stated late-cut scope \(\sigma\) is distinct from the six proper labels, hence every initial head matches \(P/R\), and the contradiction just proved applies. No additional absence of repeated origins or fixed numerical location is required.

For a general match with \(R\mid P\) and \(\rho\) **one of** the six proper labels, the proof forbids \(g_\rho=(P/R)(\rho)\). We make no claim of an automatic equality there without further information on the actual primitive multiplier. The case of a divisor at zero also remains separate when \(P/x\) is nonanchored. These qualifications preserve the exact scope of the late rooted-cut statement.

## Replay

The exact replay checks the fixed Legendre numerator, monomial-pole coefficient joins at scalar degrees one and two, the univariate coprimality, and the differential shape identities for the final quartic factor. The new causal and polynomial root arguments are mathematical proofs. The remaining degree-five coincidences are not claimed ruled out, and there is no unrestricted stage-count or new whole-tableau Lean claim.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
