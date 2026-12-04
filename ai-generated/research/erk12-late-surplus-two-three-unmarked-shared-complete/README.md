# An active shared root must be one of the two last new measured labels

**Theorem.** In the real nineteen-stage ERK12 late-surplus, full-spread, one-adjoint-escape chart with head lengths \((2,3)\), the affine marker cannot have an active shared root outside the measured set \(\{a,b,u,2u-1\}\). Together with the [shared-half and shared-double exclusion](../erk12-late-surplus-two-three-shared-half-double-complete/README.md), this leaves only \(a,b\) as possible active shared roots. In **this chart**, regardless of root sharing, the first twelve stages have exactly five dirty and seven clean representatives, and the seven clean abscissae are distinct. Stages 11 and 12 introduce two new clean abscissae. This does not exclude the coprime case, an inactive shared root, an active root at \(a\) or \(b\), or nineteen stages in general.

## A sixth clean abscissa would force a line to meet a cubic

By the [physical census](../erk12-late-surplus-two-three-rigid-final-seven/README.md), an active shared root outside the four measured labels requires **six** distinct early clean abscissae: the five known values \(0,2t,zt,rt,xt\) and one further value \(k\). Here \(t=c_3\ne0,\ z=c_6/t,\ r=c_8/t,\ x=c_{10}/t\). Two of the seven early clean stages have the same shared abscissa. Hence the [primary polynomial](../erk12-late-surplus-two-three-primary-clock-recovery/README.md) is the monic hull
\[
 B(X)\coloneqq X(X-2t)(X-zt)(X-rt)(X-xt),\qquad P(X)=B(X)(X-k).       \tag{1}
\]
Set \(s_j\coloneqq\int_0^1(1-X)^j B(X)\,dX\), and let \(h_0,h_1,h_2,h_3=1,3,8,20\). The [Hermite identities](../erk12-late-surplus-two-three-prefix-hermite-law/README.md) and nonvanishing of \(m_2(P)\) imply
\[
 m_2(P)(1,d,d^2,d^3)=(1-k)\mathbf a-\mathbf b,\qquad
 a_i\coloneqq s_{2+i}/h_i,\quad b_i\coloneqq s_{3+i}/h_i,\quad d=1-u. \tag{2}
\]
This eliminates both the unknown sixth label and the reverse abscissa from a necessary condition: the line spanned by the two known rows must meet the cubic parametrized by \((1,d,d^2,d^3)\).

With \(p_{ij}\coloneqq a_i b_j-a_j b_i\), the following determinant must vanish:
\[
 D\coloneqq\det
 \begin{pmatrix}
 p_{23}&-p_{13}&p_{12}\\
 -p_{13}&p_{12}+p_{03}&-p_{02}\\
 p_{12}&-p_{02}&p_{01}
 \end{pmatrix}=0.                                                     \tag{3}
\]
If the row rank is at most one, all the minors vanish. In rank two, take a basis with first row \((1,d,d^2,d^3)\). Changing basis scales all six minors by the same nonzero scalar. The displayed matrix for the new basis kills \((1,d,d^2)^\top\), as direct multiplication shows. This argument selects no pivot and makes no assumption on the ordering of the duplicate stages.

## Retain the original inlet equations, including their true degree losses

Take the primitive integer numerator of (3). Denote the [original inlet equations](../erk12-late-surplus-two-three-z3-row-rank/check.py) by \(f_r,A_2,Z_q,R_3\) in their supplied normalizations. With \(q=A_2,Z_q\), let
\[
 K_q\coloneqq\operatorname{prim}\operatorname{Res}_x(q,D),\qquad
 M_q\coloneqq\operatorname{Res}_r(f_r,K_q),\qquad
 N\coloneqq\frac{\operatorname{prim}\operatorname{Res}_r(f_r,R_3)}
                    {z^{29}(z-2)^{17}} .                              \tag{4}
\]
The removed factors of \(N\) are nonzero physically; its bidegree in \((z,t)\) is \((149,125)\). The two \(K_q\) have degrees \((60,36,48),(48,36,102)\) in \((z,r,t)\). To avoid discarding solutions by dividing only after reduction, the replay certifies the following in characteristic zero:

| input \(q\) | degree bound on \(M_q\) in \(z\) | loss at infinity | multiplicity of \(z-2\) | degree after removing that power |
|---|---:|---:|---:|---:|
| \(A_2\) | 384 | 12 | 12 | 360 |
| \(Z_q\) | 336 | 18 | 24 | 294 |

In detail, Taylor-expand at \(z=2+w\); for the reverse expansion substitute \(z=1/w\) and reverse each input to its own degree. In both cases apply the homogeneous coordinate change \(r=1+1/Y\) (determinant \(-1\)); the new leader of the degree-four \(f_r\) is a unit over \(\mathbb Q(t)[[w]]\). Pseudo-reduce \(K_q\) modulo \(f_r\), then evaluate the four-by-four Bézout determinant up to a unit, exactly as in the [earlier jet proof](../erk12-late-surplus-two-three-shared-half-double-complete/README.md#1-the-origin). The coefficients are whole integer polynomials in \(t\), not sampled values. Every coefficient below the specified order is zero and the first stated coefficient is nonzero in each of the four jets. Thus division by \((z-2)^{12},(z-2)^{24}\), respectively, is exact and harmless since \(z\ne2\). Call the results \(N_A,N_Z\). The two degrees in \(t\) are bounded by 372,588; no exact degree in \(t\) is needed. The eliminated-variable degrees in \(r,z\), including these **saturated** degrees, survive at 109.

## Cover every physical location of the shared root

Let \(F(X)\coloneqq XD_5(X)\), with
\[
 D_5(X)\coloneqq (2X-1)(66X^4-132X^3+84X^2-18X+1),\qquad
 P_z\coloneqq3z^2-15z+20.                                              \tag{5}
\]
A shared root \(\xi\) satisfies \(F(\xi)=0\). For the nonzero roots take the midpoint place \(\xi=55\bmod109\), or the simple quartic place \(\xi=71\bmod109\). The quartic is irreducible over \(\mathbb Q\); using one place of its coefficient field covers all its conjugate embeddings. The following contradictions reduce only necessary **polynomial identities**, not arbitrary tableau entries.

* **\(\xi=0\).** The original affine calibration gives \(S_0=[z^3P_zD_5(2t)-16D_5(zt)]/(z-2)=0\), without assuming \(D_5(0)=0\). The [original guard](../erk12-late-surplus-two-three-shared-half-double-complete/README.md#1-the-origin) \(V_0=\operatorname{Res}_z(S_0,N)\) has exact degree 970 and unit leading coefficient at the place. Thus \(t\) is integral at an extending place. The reductions of the three projections against \(N_A,N_Z,N\) have degrees \(2304,2598,970\) and gcd one, including at \(t=0\).
* **\(\xi\ne0,2t,zt\).** Write \(D_{5,\xi}=D_5/(X-\xi)\). Cancel the two nonzero physical calibration factors and \(z-2\) from the shared-root equation to get \(S_*=[z^2P_z D_{5,\xi}(2t)-8D_{5,\xi}(zt)]/(z-2)=0\). The [unsaturated-marker guard](../erk12-late-surplus-two-three-no-new-clean-shared-half-or-double/README.md#3-certified-reduction-in-characteristic-zero) has exact degree 984 and valuation 45 at \(t=0\). Its leading coefficient and its first nonzero coefficient are units at 109 in each coefficient field, as checked in the [shared-root replay](../erk12-late-surplus-two-three-shared-half-double-complete/check.py). Since \(t\ne0\), both \(t\) and \(1/t\) are integral at an extending place. The three projections of \(S_*\) against \(N_A,N_Z,N\) have degrees \(1824,2010,765\) after reduction, and gcd \(t^{36}\), impossible for such a unit.
* **\(\xi=2t\).** Do not use the canceled equation. Substitute \(t=\xi/2\) directly in \(N_A,N_Z,N\). The third polynomial has its exact degree 149 after reduction and a unit leader, so \(z\) is integral. The three reductions in \(z\) have gcd one.
* **\(\xi=zt\).** Here \(z\ne0\); substitute \(t=\xi/z\) directly and clear powers of \(z\) using the bounds \(372,588,125\). Every monomial \(z^it^j\) of \(N\) has \(55\le i+125-j\le265\) in characteristic zero. Remove \(z^{55}\) from **that third** homogeneous polynomial. The two endpoints are units at 109, so its true degree is 210 and \(z\) is integral. Again the three polynomials have gcd one. The previous two anchors cannot coincide since \(t\ne0\) and \(z\ne2\).

The contradictions exclude all possible unmarked shared roots. In the rigid census the only other way to have six, rather than seven, distinct early clean labels was the [extra dirty at a shared double](../erk12-late-surplus-two-three-shared-double-extra-dirty-exclusion/README.md), already excluded. The census gives the asserted statement about physical stages 11 and 12.

The replay is exact integer-polynomial and finite-field arithmetic; it does not claim a Lean theorem. Run `python3 check.py` and compare with `check.expected.txt`.
