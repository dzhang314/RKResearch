# Finitely many clock lists for the five-clock terminal double

This is one step in the [complete characteristic-zero exclusion](README.md); statements about remaining cases below refer only to this step.

For six-stage explicit Runge–Kutta methods of scalar time-dependent homogeneous order at least six over characteristic-zero fields, consider exactly five distinct abscissae with stages five and six sharing their abscissa \(x\). There are only finitely many possible chronological clock lists, and \(x\) cannot be \(1/2,2/3,3/4\). The rational clock chart (4) is nondegenerate and all three nonorigin singleton weights are nonzero at every remaining candidate. This statement concerns abscissae, not the number of tableaux or existence. The case with a singleton clock \(1\) is [already excluded](../ERK6-HOMOGENEOUS-ADJACENT-TERMINAL-DOUBLE-CLOCK-ONE.md); assume no clock is \(1\). In particular \(x\ne0,1\) because the initial zero is a singleton.

## A quadratic tail forces a degree-six clock equation

Use \(z=c_4\), and let \(S,T,V\) denote the elementary sums of the three nonorigin singleton clocks. For \(F(t)=t(t^3-St^2+Tt-V)\), quadrature gives \(\int tF=x\int F\) on \([0,1]\). The shared terminal equation \(Q_x'(0)=\int(1-t)F\) gives the other linear condition. For \(x\ne2/3,3/4\) these solve as
\[
 \begin{aligned}
 T&=\alpha S+\beta,&
 (\alpha,\beta)&=\left(\frac{5x-4}{4x-3},\frac{65-78x}{15(4x-3)}\right),\\
 V&=\gamma S+\delta,&
 (\gamma,\delta)&=\left(\frac{5x-4}{5(3x-2)},\frac{35-42x}{30(3x-2)}\right).
 \end{aligned} \tag{1}
\]
Indeed, \(720Q'_x(0)=154-156(S+x)+150(T+xS)-120(V+xT)\); and \(\int tF=1/6-S/5+T/4-V/3\). The same two linear equations give the exceptional values \((S,T)=(7/4,9/10)\) at \(x=2/3\) and \((S,V)=(26/15,3/25)\) at \(x=3/4\).

The fourth stage is singleton, so \(r_4=0\) for \(r=\mathbf b^{\mathsf T}(A+C-I)\). At its pole rescale the amplitude to \(u=(z-x)v\). Both later stages have clock \(x\); hence their tail is exactly
\[
 b_4+(\mathbf b^{\mathsf T}\!A)_4v+(\mathbf b^{\mathsf T}\!A^2)_4v^2 .
 \tag{2}
\]
Its leading coefficient is nonzero by the adjacent tall path. If \(b_4\ne0\), it has normalized form \(1+(1-z)v+\eta v^2\), a divisor of \(720Q_z((z-x)v)=\sum_{i=0}^4 q_i v^i\). Put \(w=1-z,\ h=q_1-wq_0,\ d=q_2-wh,\ l=h-wq_0,\ k=q_3-wd\). Comparing coefficients gives \(k=\eta l,\ q_4=\eta(d-\eta q_0)\). Therefore
\[
 q_4 l^2-dkl+q_0 k^2=0. \tag{3}
\]
When \(b_4=0\), (2) is a nonzero multiple of \(v^2\), so instead \(q_0=q_1=0\).

The stage-four singleton solves \(z^3-Sz^2+Tz-V=0\). Away from \(z^2-\alpha z+\gamma=0\), substitute
\[
 S=\frac{z^3+\beta z-\delta}{z^2-\alpha z+\gamma}. \tag{4}
\]
Then the other two nonorigin singleton clocks have sum \(S-z\) and product \(V/z\). All the \(q_i\) are obtained from the complement \((1-xt)^2(1-(S-z)t+(V/z)t^2)\) by the [pole formula](../ERK-SCALAR-FIXED-CLOCK-POLE-TEST.md). The replay takes the primitive numerator \(R(x,z)\) of the expression (3) divided by \((x-z)^6\). It is degree six in \(z\), and its coefficients in \(z\) have gcd \(1\) in \(\mathbb Q[x]\). Thus no specialization of \(x\) over a characteristic-zero field makes \(R(x,z)\) identically zero.

## One finite fiber proves only finitely many \(x\) are possible

For the nonzero \(b_4\) branch, use exactly the pair-weight reconstruction and centered-cube condition of the [previous proof](../ERK6-HOMOGENEOUS-ADJACENT-TERMINAL-DOUBLE-CLOCK-ONE.md#2-the-first-four-rows-and-a-centered-cube-restrict-x-to-a-finite-exact-list). The cubic is centered at the repeated \(x\), annihilating the last two stages. For clarity, the finite-exception argument does **not** expand a bivariate centered-cube resultant or infer anything from a numerical neighborhood.

Make \(R\) monic in \(z\) by inverting its leading coefficient in \(\mathbb Q[x]\). The quotient by this monic equation is free of rank six over that localized coefficient ring. Adjoin one more root of the monic quadratic with sum \(S-z\) and product \(V/z\), after inverting the denominators for (1) and (4). This adds a factor of two to the rank. Do each pair-weight division by inverting the determinant of multiplication by its divisor in this finite free algebra. The chronological determinant can be cleared before making the centered cube, as in the previous proof; the nonzero early masses can either be inverted or included among the multiplication-determinant exceptions. Include also the determinant of multiplication by the final scaled centered residual. Each inversion is permitted over \(\mathbb Q(x)\): at \(x=1/2\) the full-degree polynomial \(R(1/2,z)\) is irreducible, every required divisor has nonzero norm in the exact quadratic algebra over that sextic field, and the centered residual has nonzero norm there too. The finite ring extension at \(1/2\) therefore certifies that all these determinant rational functions are nonzero, even if they have zeros elsewhere.

In particular, a constructive finite exceptional set consists of the zeros of their numerator and denominator polynomials, together with the leading coefficient of \(R\). Outside it, evaluating at any purported clock list would send the unit centered residual to zero, impossible. This argument includes the possibility that an early mass or chronological determinant vanishes: such a specialization belongs to the finite exceptional set, not to a silently discarded chart. For each exceptional \(x\), \(R(x,z)\) is nonzero, so it leaves finitely many \(z\); (4) and the quadratic then leave finitely many clock lists. This prescribes the exceptional set by exact determinant operations. The replay certifies nonvanishing at one fiber; it does not expand those generic determinants or list their roots.

## Degenerate tail and clock geometry

1. **\(b_4=0\), denominator in (4) nonzero.** Clear the denominators of \(q_0/(x-z),q_1/(x-z)\). Their numerator resultant in \(z\) is \(-40P_4(x)P_6(x)\), with the exact polynomials in the replay. The first numerator is linear in \(z\), with leading coefficient \(-60x(x-1)^2\ne0\). Substitution in the two exact root fields shows \(P_4=0\) forces the forbidden collision \(z=x\), and \(P_6=0\) forces the denominator in (4) to vanish. Thus this branch has no candidates.
2. **Denominator in (4) zero.** The resultant of \(z^2-\alpha z+\gamma\) and \(z^3+\beta z-\delta\) forces \(P_6(x)=0\). The remainder is linear in \(z\) with nonzero leading coefficient at all roots of the irreducible \(P_6\), so \(z\) is fixed over that number field. With \(S\) now free, \(q_0\) is affine and \(q_1\) is nonzero at its only root, excluding \(b_4=0\). The polynomial (3) is an irreducible cubic over the sextic field. Adjoining one root and the quadratic for the other two clocks, the exact checker finds a nonzero norm of the scaled centered residual, with nonzero required masses and pivots. This excludes the singular chart entirely.
3. **\(x=2/3,3/4\).** Let \(y=c_2\). The other two nonorigin singleton clocks have sum \(7/4-y\) and product \(9/10-y(7/4-y)\), or sum \(26/15-y\) and product \(3/(25y)\), respectively. The centered-cube norm, with the early determinant cleared, has one irreducible factor in each chart, of degree \(10,8\), apart from the forbidden factor \(y^6\) at \(3/4\). Compatibility excludes a singular early determinant (the common numerator-norm gcd is \(1\) or \(y^3\)). For these two number fields reconstruct the fifth row by the repeated pole and test the endpoint identity of the prior proof, with nonzero exact norms. That identity remains necessary without clock \(1\): \(r(I-\theta(A+C))^{-1}\mathbf1\) starts at degree five, so after the terminal repeat is collapsed, the row difference \(\ell\) kills \((A_0+C_0)^k\mathbf1\) for \(k\le3\). In particular \(\ell(A_0C_0\mathbf1+C_0^2\mathbf1)=0\). Zero early singleton masses are also checked exactly: a zero stage-two weight allows the known row \(A_{21}=y\) and fails the centered cube, while either later zero singleton weight contradicts a pair into its stage. Thus neither exceptional terminal value occurs.

The degree-six field check excludes \(x=1/2\) in the first branch outright; the singular and zero-\(b_4\) resultants both have nonzero value there. This proves the stated finite-clock result, without excluding the remaining roots or changing the unresolved homogeneous width-six stage count.


## An additional low-degree test for the remaining clock lists

For early singleton clocks \(s,t\), the pair formula simplifies before any interpolation:
\[
 \Pi'(s)\Pi'(t) W_{st}
 =(s-t)^2[\mu+\nu(s+t)]-\tfrac12[J(s)-J(t)]^2.
 \tag{5}
\]
Only these singleton pairs are needed for the first four rows. At stage four write \(Q_z((z-x)v)/Q_z(0)=(1+H v+Jv^2)(1+w v+\eta v^2)\). The first factor is the incoming polynomial divided by its universal linear factor. If \(a=c_2,\ b=c_3\), its leading coefficient is \(J=(z-x)^2 a A_{32}A_{43}/[z(z-a)(z-b)]\) by the unique earliest path. From \(k=\eta l,\ q_4=q_0\eta J\) follows
\[
 (z-x)^2 a A_{32}A_{43}\,q_0 k
 = z(z-a)(z-b)q_4 l. \tag{6}
\]
This introduces no division by \(k\) or \(l\), and is nontrivial on the half-clock sextic: its quadratic norm after first-four reconstruction is nonzero in the exact fiber. It does not eliminate the remaining finite set. To use it as a second univariate sieve, take a second Sylvester projection against the same \(R\), after clearing and tracking the poles of (5) and (6). A modular gcd is an exact exclusion only after showing a primitive projection keeps its degree at that prime and accounting for removed or inseparable guard factors; the modular gcd alone is not a characteristic-zero certificate.


A compact exact next computation can stay univariate over \(\mathbb Q[x]\). Write \(r_6(x)\) for the leading coefficient of \(R\) in \(z\). With \(\zeta=r_6z\), \(r_6^5R(x,\zeta/r_6)\) is monic in \(\zeta\); scale the additional quadratic similarly. Reducing the cleared centered and leading residuals in this rank-twelve algebra gives two multiplication matrices. A candidate on the regular chart makes the \(12\times24\) matrix joining them lose rank. The gcd of its maximal minors, localized away from the verified guard determinants, is the simultaneous projection; it is sharper than intersecting two separately projected root lists, which can refer to different orderings. A modular sieve can select small minors or reconstruct a candidate Bézout identity, with exact multiplication certifying the latter. Early zero masses and vanishing early chronological pivots, if omitted from that localization, must still be tested at their finite exceptional roots. No generic minor-gcd or full list of surviving roots is asserted here.


## The two regular-chart pivots never vanish

If \(l=0\), then \(k=\eta l=0\). Multiply the \(q_i\) by a common denominator, then divide \(l,k\) by their allowed common factor \(x-z\). The resulting two polynomials have bidegrees \((4,2),(5,4)\) in \((x,z)\). Their resultant in \(z\) has factors \((x-1)^2,P_4,P_6\), and one irreducible of degree \(13\). In each of the fields of degrees \(4,6,13\) the exact gcd in \(z\) is linear. The quartic gives the forbidden \(z=x\), the sextic gives the already excluded singular geometry, and the degree-13 field, with the earlier quadratic adjoined, has nonzero early-mass and pivot norms and a nonzero centered-cube norm. Thus both \(l\) and \(k\) are nonzero.

For the early pair equations, let \(a=c_2,\ b=c_3\), and \(\pi_t=\Pi'(t)\). After eliminating \(\mu\) by the stage-two equation, the coefficient of \(\nu\) in the stage-three equation is
\[
 p=\frac{a^2 b^2(b-a)^2(x+z-a)}{\pi_0\pi_a\pi_b}.
 \tag{7}
\]
Thus \(p=0\) entails \(a=x+z\), and compatibility requires \(h=0\) in the stage-three equation \(p\nu=h\). Substitute \(a=x+z\) in \(a^2-(S-z)a+V/z=0\) and clear the clock denominator. Its resultant with \(R\) in \(z\) has only \(P_6^3\) and one irreducible \(P_{46}\). The exact common root in the sextic field again has singular geometry.

For the degree-46 branch one does not need a degree-46 rational-arithmetic reconstruction. The leading coefficient of \(P_{46}\) is a \(13\)-adic unit and \(x=1\) is a root modulo \(13\). The leading \(z\)-coefficients of the two equations stay nonzero at this specialization, and their gcd is \(z-8\). Consequently the first subresultant has a linear coefficient nonzero modulo \(13\), while the resultant is zero exactly in \(\mathbb Q[x]/P_{46}\). The common root is therefore unique and is obtained by dividing by that linear coefficient in the localization of the order at \((13,x-1)\), so it reduces to \(8\). With that root, all clock differences and the denominators of the geometry and pair compatibility are nonzero modulo \(13\); the checker finds \(p=0\) and \(h=5\bmod13\). This is an exact obstruction to \(h=0\) in the characteristic-zero field. The fact that \(x\) reduces to \(1\) poses no issue: compatibility has no denominator \(1-x\), and these are reductions of the polynomial equations, not a positive-characteristic existence claim.

Thus the remaining rank-twelve sieve may invert both regular-chart pivots. The earlier singleton masses are addressed below; the finite generic clock list is not yet eliminated.


## Neither earlier singleton weight vanishes

Suppose the unused singleton \(s\) is at stage two or three, so its output weight is zero. Let \(a\) be the other early nonorigin singleton. Both earlier singleton weights cannot vanish: quadrature would then give \(\int_0^1 t(t-z)(t-x)t^j\,dt=0\) for \(j=0,1,2\), contradicting the nonsingular shifted three-by-three Hilbert moment matrix. Thus the effective quadrature is on \(\{0,a,z,x\}\). Integrating its nodal polynomial and its product by \(t\) gives
\[
 \begin{aligned}
 \Delta&\coloneqq10x^2-12x+3,\\
 a+z&=\frac{12x^2-15x+4}{\Delta},&
 az&=\frac{15x^2-20x+6}{5\Delta}.
 \end{aligned}\tag{8}
\]
These two linear equations preclude \(\Delta=0\): the first Cramer numerator would also vanish, forcing \(x=2/3\), where \(\Delta\ne0\). Substituting \(S=s+a+z,\ T=az+s(a+z)\) into the terminal derivative equation \(Q'_x(0)=D\) yields
\[
 s=\frac{60x^3-116x^2+66x-9}{30x(x-1)^2}. \tag{9}
\]
Indeed the coefficient of \(s\) in \(65-78x+(75x-60)S+(45-60x)T=0\) is \(30x(x-1)^2/\Delta\).

Use (8)–(9) in the stage-four tail complement \((1-xt)^2(1-st)(1-at)\). Clear its known denominators before forming the necessary residual (3). The quadratic in \(z\) from (8) has leading coefficient \(5\Delta\), so replacing the tail residual by its pseudo-remainder in \(z\) is legitimate. The latter is linear in \(z\). Its resultant with the quadratic has factors \((x-1)^2,\Delta^{14},D_4^6,P_{32}\), with \(D_4=50x^4-120x^3+105x^2-40x+6\) and \(P_{32}\) irreducible of degree 32. The first two are forbidden, and \(D_4=0\) says \(x\) itself is a root of the quadratic for \(a,z\), repeating the terminal clock among the singleton clocks.

For \(P_{32}\), work locally at \(x=7\bmod17\). Its degree is preserved and the linear pseudo-remainder has a unit leading coefficient there. The characteristic-zero root \(z\), determined by that linear equation, therefore reduces to \(15\), while \(s,a\) reduce to \(14,13\). All clock differences, both early pair pivots, and the earlier singleton masses used as divisors are units in this reduction. For \(s=c_2\), use the known row \(A_{21}=s\) without dividing by its zero weight: the scaled centered cube is \(2\bmod17\). For \(s=c_3\), the pair \(W_{0s}\) must vanish (all earlier stages are singleton), but its pivot-scaled value is \(11\bmod17\). Each nonzero reduction rules out the relevant characteristic-zero equality. Hence both early masses are nonzero in every remaining candidate. The finite generic list is still open.


## The origin mass and the leading coefficient do not vanish

If the origin has zero output weight, the other effective clocks are \(x,a,b,z\). Integrate their degree-four nodal polynomial and its product by \(t\), and combine with the same terminal derivative equation. If
\[
 \begin{aligned}
 D_0&\coloneqq30x^3-52x^2+25x-2,\\
 N_S&\coloneqq144x^3-255x^2+126x-11,\\
 N_T&\coloneqq315x^3-576x^2+298x-30,\qquad
 N_V\coloneqq60x^3-116x^2+66x-9 ,
 \end{aligned}\tag{10}
\]
the determinant is \(D_0/24\) and Cramer's rule gives \(S=N_S/(3D_0),\ T=N_T/(15D_0),\ V=N_V/(30D_0)\). The coprime polynomials \(D_0,N_S\) show that \(D_0=0\) is incompatible with the same equations. Thus \(z\) solves \(30D_0 z^3-10N_S z^2+2N_Tz-N_V=0\). Its resultant with the stage-four sextic is a unit times \(P_6^3P_{33}\). The sextic field again gives only the already excluded singular geometry.

For irreducible \(P_{33}\), at \(x=14\bmod17\) the two degrees in \(z\) remain six and three, and their gcd is \(z-5\). The first subresultant has unit linear coefficient there, so the unique characteristic-zero common root reduces to \(5\) by the same local argument used above. On the quadratic of the other two clocks the node differences, pair pivot and masses needed as denominators are units. The scaled centered residual has norm \(2\bmod17\). This excludes the origin-zero branch. All five **aggregate clock masses** are therefore nonzero on a remaining candidate; this makes no assertion about the individual stage-five weight in the repeated fiber.

Finally let \(r_6(x)\) be the leading coefficient of \(R(x,z)\) in \(z\). Apart from a rational constant it is irreducible of degree \(11\). If it vanishes, in that exact degree-eleven field use the local fiber \(x=17\bmod23\). The degree in \(z\) becomes five and stays five at the reduction. The reduced polynomial factors into \(z-5,\ z-4,\ z^3-6z^2+8z-5\), all simple and irreducible. On each factor every division in the pair and centered-cube calculation is by a unit, including in the quadratic of the two other clocks. The centered norms there are \(8,\ 2,\ 7z^2-8z\), respectively, all nonzero. Normalizing the quintic by its unit leading coefficient, the finite free local algebra (with the additional quadratic) therefore has unit multiplication determinants for the divisions and for the centered residual. This excludes the entire \(r_6=0\) branch, not merely a choice of one modular root.

## Size of the unresolved generic check

There are now no known lost branches from the geometric denominator, stage weights, or the pair and tail pivots. On a remaining candidate \(r_6\ne0\). With \(\zeta=r_6 z\), the monic sextic \(r_6^5 R(x,\zeta/r_6)\) has coefficient of \(\zeta^j\) of \(x\)-degree at most \(11(6-j)\). Write \(d,u,v\) for a common denominator and the two numerators of \(S-z,V/z\), as used in the checker; each has bidegrees at most \((2,2)\) in \(x,z\). Scaling the first singleton root to \(\omega=r_6^2 d\,c_2\) gives a monic quadratic with coefficients \(r_6^2u\) and \(r_6^4 d v\) after substitution. With weights \(1,11,24\) on \(x,\zeta,\omega\), respectively, both monic reductions preserve the weight bound. The standard basis \(\zeta^i\omega^j\) for \(i<6,j<2\) has maximum weight \(79\).

Thus the centered and leading residuals generate two \(12\times12\) polynomial multiplication matrices, joined into a \(12\times24\) presentation. Test their ideal after saturating by the guard element in this algebra, not merely by throwing away all \(x\) whose **other** sheets hit a guard zero. An exact certificate can take the form \(UC+VL=g^m\), where \(C,L\) are the cleared residuals and \(g\) is a product of the paid guards; two reduced products then verify it. Modular minors can help find the identity, but neither a single good modular fiber nor modular emptiness without a lifting certificate decides the characteristic-zero list. No generic unit certificate, generic counterexample, or full scalar width-six conclusion is asserted.


For an exact implementation, take the torsion \(\mathbb Q[x]\)-module given by that presentation (torsion follows from the nonzero centered determinant at the half-clock fiber). A polynomial Hermite or Smith reduction can compute a finite rational vector-space basis for the quotient and the action of multiplication by the guard \(g\). Saturation is the stable image of that action; if \(g\) acts nilpotently the regular list is empty. Equivalently one can search for and verify the smaller identity \(UC+VL=g^m\) without exporting the module description. If the stable image is nonzero, reconstruct the remaining orderings and check the full tableau jets; the two residuals alone are not sufficient for scalar order. Inverting a norm of \(g\) at the level of \(x\) instead can remove a valid sheet at an \(x\) where a different sheet hits a guard, so such exceptional fibers must be checked separately. No generic saturation has been evaluated here.
