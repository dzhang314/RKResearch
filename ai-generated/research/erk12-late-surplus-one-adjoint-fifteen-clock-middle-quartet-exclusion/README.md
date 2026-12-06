# No four-recipient rule at the middle fixed donor

**Theorem.** In the real nineteen-stage maximal-fifteen-clock neutral aligned late-surplus, full-spread order-twelve chart with one adjoint escape of length one and single-clock second adjoint, the **middle chronological fixed interior donor**, at physical stage twelve, uses at least **five** distinct abscissae of nonzero pooled transfer. The terminal donor needs six, and the two interior donors evaluated later in forward order also need five. Thus any remaining four-recipient interior donor must be one of the **first two in forward physical order** (and at most one of them can attain four). This is not an unrestricted change to the ERK12 stage interval.

By the [two-fixed exclusion](../erk12-late-surplus-one-adjoint-fifteen-clock-middle-fixed-pair/README.md), the only remaining quartet at stage twelve would have exactly one fixed node $f$ and three exterior nodes, comprising the entire clean exterior triple. Write $a,b,t$ for the first, second and third positive fixed abscissae in forward chronological order. All three are distinct interior Lobatto nodes, and $f$ must be in $\{0,a,b\}$. No assumption orders their numerical values.

## The exterior cubic has just one parameter, not three free roots

Let $G(X)$ be the monic cubic on the three exterior clean recipients. The middle donor integrates degree-five polynomials on $[0,t]$. Therefore
$$
 \int_0^t (X-f)G(X)\,dX=0,\qquad
 \int_0^t X(X-f)G(X)\,dX=0 .
$$
Taking the coefficient $l$ of $X^2$ as parameter, the two equations determine the coefficients of $X$ and 1 uniquely, so $G=G_0+lG_1$. Indeed for $M_j=\int_0^t X^j(X-f)\,dX$ the determinant is $M_0M_2-M_1^2$, a unit at the good place below in all 180 configurations. The original weight at $f$ is $J_tG/G(f)$, where $J_yP=\int_0^y P(X)\,dX$; $G(f)\ne0$ since the three other nodes are exterior.

Because all three exterior clean roots are nonzero and distinct, the complementary actual grade-five defect on them can be represented uniquely as $h_z=zH(z)$ with $\deg H\le2$. It is nonzero at every exterior clean abscissa by the [fixed-marker argument](../erk12-late-surplus-one-adjoint-fifteen-clock-two-clean-prefix/README.md). We will recover its direction, without parametrizing an affine factor by a pole and without assuming that factor is nonconstant.

## Two linear equations recover the actual defect, and the marker imposes a third condition

On the space spanned by $X,X^2,X^3$ define two scalar linear forms on $q$:
$$
 E(q)=G(f)J_tq-(J_tG)q(f),\qquad
 R(q)=\det([XG],[X^2G],[q]),\qquad
 [u]=(J_a u,u(a),J_b u).
$$
First, $E(XH)=0$: subtract the fixed atom of the four-node rule, and the three remaining integrals give exactly the zero weighted sum of the actual $h$.

For $R(XH)=0$, use all three tests $XG,X^2G,XH$. They vanish at the origin. The first two vanish at each exterior clean root; from the third input subtract the genuine defect $h$, which changes neither its extracted integral nor its fixed evaluations. Thus all remaining exterior contributions to these three tests come from the five dirty nodes. Their [pooled transfer columns](../erk12-late-surplus-one-adjoint-fifteen-clock-exact-exterior/README.md#what-the-dirty-columns-look-like-without-solving-for-their-clocks) are proportional. The three dirty contributions to any donor are consequently a multiple of one common three-vector. The first donor $a$ has no fixed recipient other than the origin; the second $b$ can additionally use only $a$. This proves the claimed determinant equation, including the case of zero dirty transfer.

Let $(h_0,h_1,h_2)$ be the cross product of the coefficient rows of $E,R$ on $X,X^2,X^3$, and put $H_*=h_0+h_1X+h_2X^2$. The fixed-marker identity says $zD(z)=(\alpha+\beta z)h_z$ at all exterior clean roots, for the fixed interior quintic $D$. If the cross product is nonzero it gives the direction of $H$, so $D\bmod G$ belongs to the span of $H_*$ and $XH_*\bmod G$. If the cross product vanishes, the following determinant still vanishes. We have thus obtained the *unconditional necessary* projected equation
$$
 S(l)=\det_{1,X,X^2}(H_*,\ XH_*\bmod G,\ D\bmod G)=0 .
$$
No candidate with dependent intermediate equations has yet been divided away.

## Exact degree and deflation, before reducing at a prime

Since $G$ is monic with coefficients affine in $l$, the row $E$ has degree at most one and row $R$ degree at most two. Hence the three coefficients of $H_*$ have degree at most three. Reducing $XH_*$ costs at most one further degree. Reducing a quintic $D$ costs at most three: the first three coefficients in Horner evaluation require no degree-three reduction, and the next three require at most one each. Thus $\deg_l S\le3+4+3=10$. Eleven **exact characteristic-zero** evaluations interpolate $S$ completely, and four determine each coefficient of $H_*$. There is no assumption of degree five based only on a modular specialization.

Use the verified [degree-eight fixed splitting field](../erk12-late-surplus-one-adjoint-thirteen-five-dirty-variable/README.md#exact-characteristic-zero-deflation-then-a-good-place-proof); the script independently checks its irreducible polynomial, the radicals defining all five distinct fixed roots, and their defining equation. For all 180 choices of $(t,a,b,f)$ the full exact $S$ has degree five. If $G(y)=0$ for any of the seven fixed nodes $y$, that $l$ is forbidden: one of the three exterior clean abscissae would be fixed. For each such linear forbidden factor we test exact divisibility and remove it only over this characteristic-zero field, with full multiplicity. A nonzero constant in this test removes nothing. Every remaining polynomial has degree two or three and retains it at the common place over $10{,}000{,}019$; all coefficients and relevant denominators are integral there and leading coefficients are units. Therefore every actual $l$ would be integral at an extension of the place and reduce to one of the candidate residue roots. No conclusion about a discarded root rests only on its residue.

## Every surviving conjugate fails actual stage equations

The residual polynomials are separable at the place. Across the 180 configurations they have 420 roots counted with the configuration, with no untested irreducible factor. At each such root the monic cubic is separable and avoids all seven fixed values. The reconstructed $H_*$ is nonzero and each $zH_*(z)$ is a unit. Thus the rank-drop possibility retained by $S$ cannot occur at any candidate, and $zH_*(z)$ really is the required defect up to a common nonzero scale. If the residue factor has degree $d$, all three cubic roots split in the extension of degree $6d$ of the prime field; the script evaluates **every** root of the degree-$d$ factor and every chronological permutation of the three cubic roots there.

By the [two-clean prefix theorem](../erk12-late-surplus-one-adjoint-fifteen-clock-two-clean-prefix/README.md), either two or all three exterior clean abscissae have appeared before the first fixed donor $a$. Insert the candidate roots and reconstructed defect into the [actual two-early and three-early stage equations](../erk12-late-surplus-one-adjoint-fifteen-clock-first-two-quartets-excluded/README.md#use-the-actual-stage-equations-at-their-first-physical-occurrences). In each of the 2,520 two-early cases and the 2,520 three-early cases the original coefficient matrix is nonsingular. The replay constructs each inverse and verifies its product with the original matrix by explicit field equalities, with singular negative controls. Consequently the amplitude polynomial of the genuine quadratic defect would be zero, contradicting its nonzero second-stage value. This rules out the last quartet type for the middle donor.

Written proof with exact arithmetic, not a new native Lean certificate.
