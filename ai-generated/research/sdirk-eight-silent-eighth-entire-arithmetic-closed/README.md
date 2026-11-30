# Quadratic reverse numerators at the actual silent eighth: conditional coverage

There is **no real strict ten-stage order-eight SDIRK tableau** on the arithmetic mixed-quintic, quadratic-reverse, actual silent-eighth chart. The original-field proof covers both shared and coprime profiles. The table below gives an exclusion for **all quadratic reverse numerators only conditional on the original terminal-weight premise in its derivative-dependent branches** (see the [erratum](TERMINAL-WEIGHT-ERRATUM.md)) when the first stage alone has nonzero quadratic defect, first is ordinarily and reversely silent, the nine later clocks are distinct, and among them only physical eighth is ordinarily silent and is actually reverse-live. The conclusion holds over every characteristic-zero field. The unrestricted real stage interval remains **10–11**. Affine or constant reverse numerators, other silent placements, repeated clocks and other defect/support patterns are not excluded by this argument.

## Three original fifth compatibility equations

Work over \(K=\mathbb Q(t,u)\), \(2t^2=1,\ u^3-4u^2-u+2=0\). The [original fifth proof](../sdirk-eight-silent-eighth-arithmetic-original-fifth-bound/README.md) and [genuine terminal curve](../sdirk-eight-silent-eighth-arithmetic-genuine-terminal-curve/README.md) give \(T(g,s)\) of bidegree (45,11), \(C(g,s)\) of bidegree (140,50), the true quadratic fifth graph \(Q_5(g,s,y)\), and the grade-three paid ratio minor \(h\). Here \(g=\gamma,\ s=c_4/g,\ y=c_5/g,\ z=F(x)/S(x)\), \(q=gs,\ q_5=gy,\ a=gA,\ b=gB,\ x=1-g,\ c=x-gu\). All six are physical clocks. Write \(T_{\rm rev}\) for the reverse numerator, not the plane curve \(T\); \(F=\Delta T_{\rm rev}\).

With \(H=H_4(s)\), \(J h_5=M\), let \(\mathcal V\) be the four-peg Vandermonde on \(a,b,q,x\). Besides the four original terminal rows use
\[
 W_4=M F(q_5)-J\Delta S(q_5),\qquad
 W_5=\mathcal V\Delta J F(q_5)L_4(q_5)+M R(q_5),\qquad
 W_A=M_A F(q_5)-E_A\Delta S(q_5).
\]
Here \(M_A=E_AH_4(y)-(y-A)(y-B)(y-s)P_A=E_Ah_5\) uses the [two original tap equations](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md). The cofactor is \(\mathcal V F^2L_4+S R\). At the first three pegs \(R\) has physical values \(-\mathcal V(\Delta/h_i)^2S(c_i)L_4(c_i)\); at \(x\), replace \(z^2S(x)\) by \(zF(x)\) using \(W_0\). Thus \(W_5\) is the [actual signed fifth law](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-arithmetic-fifth-cross-zero/README.md) times \(J\), including at a disappearing slope. Nothing here divides by \(E_A\), \(J\), a kernel minor or a Gaussian value. All rows annihilate the same normalized shape; every maximal minor vanishes whether or not a particular pair is independent.

Use the minors \(\det(W_0,W_1,W_A)\) and \(\det(W_0,W_4,W_5)\), respectively. The ordered gauge list is
\[
(g,s-A,s-B,x-a,x-b,c-a,c-b,x-q,c-q,H,D,y-A,y-B,y-s,x-q_5).
\]
All gaps are nonzero by strict diagonal and nine physical distinct clocks. \(H\ne0\) follows from the [actual fourth-hole exclusion](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-hole4/README.md); \(D(g,s)\ne0\) from the [two physical fourth residual theorem](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md). Every quotient multiplies back over \(K\). Omitted trailing powers are zero.

| Parent | Minor gauge exponents | Exponents after eliminating \(z\) | Final \(D\) exponent |
|---|---|---|---:|
| \(C_A\) | (3,1,1,0,0,0,0,0,0,0,0,1,1,1) | (7,6,6,1,1,1,1,1,1,4,2) | 0 |
| \(C_M\) | (9,3,3,1,1,0,0,1,0,1,0,2,2,2,1) | (8,6,6,1,1,0,0,1,0,2,1) | 6 |

The compensated initial minors, \(z\)-parents and clock parents have exact degrees in \((g,z,s[,y])\):
\[
\begin{array}{c|ccc}
 & f & \operatorname{Res}^{(3,2)}_z(h,f)\text{ after gauges}& C_\bullet\\
 A&(19,2,15,3)&(64,0,19,9)&(164,0,53)\\
 M&(17,2,17,6)&(64,0,34,18)&(176,0,80).
\end{array}
\]
Eliminate actual \(y\) against \(Q_5\) with fixed grades (2,9) and (2,18). The fraction-free quadratic resultant is a [polynomial identity](../sdirk-eight-silent-eighth-arithmetic-original-fifth-bound/README.md) and assumes no leading coefficient at the unknown clock. Thus every genuine diagonal is a root of all three fixed polynomials
\[
 G=\operatorname{Res}^{(11,50)}_s(T,C),\quad
 G_A=\operatorname{Res}^{(11,53)}_s(T,C_A),\quad
 G_M=\operatorname{Res}^{(11,80)}_s(T,C_M).
\]
At each step evaluation at the same finite physical common root annihilates the image of the fixed Sylvester, even if either input loses degree or becomes zero on that fiber.

## Three boundary calculations over the original number field

The first two curves share no component by the [degree-preserving fourth slice](../sdirk-eight-silent-eighth-arithmetic-original-fifth-bound/README.md). Homogenize the fourth coordinate to the indicated grades. Over a complete DVR \(K'[[w]]\) at a diagonal place, a constant projectivity of the fourth can make the terminal leading coefficient a unit: its residual form is not zero at any of the three places considered. Normalize to monic. The fixed fourth resultant, up to a unit, is the norm of the other form in this finite free degree-11 algebra. Its order is the sum of localized intersection lengths over the closed fourths, including infinity. This follows from the determinant of multiplication and the length formula for a square matrix over a DVR; extending the residue field separates geometric fourths.

* **Infinite diagonal, \(w=1/g\).** Put \(\widehat T=w^{45}T(1/w,s)\), \(\widehat C=w^{140}C(1/w,s)\). Both residual forms have their full fourth degree, and their gcd is a quartic \(L(s)\) with \(\gcd(L,\partial_s\widehat T(0,s))=1\). Each of its four simple geometric fourths lifts to a formal terminal section. In \((K[s]/L)[[w]]\) the program constructs its coefficients through \(w^3\), inverting only the checked derivative unit. All four coefficients of \(\widehat C\) along the section vanish. These four finite fourths each give length at least four. Since the homogeneous resultant is \(w^{3790}G(1/w)\), \(3790=45\cdot50+11\cdot140\), we obtain \(\deg G\le3774\). A coefficient survives at that degree at the split prime, so the **exact source degree is 3774**. These infinite-diagonal contacts are not the infinite fourth in the next calculation.
* **Zero diagonal, \(w=g\).** The finite common fourth polynomial at \(g=0\) is \(\ell(s)d_0(s)^2\), with \(\ell\) linear, \(d_0\) squarefree quadratic and \(\gcd(\ell,d_0)=1\). Use the regular plane germ \(\overline K[[w,X]]\) with \(s=\alpha+X\) at each finite root; for the separate infinite fourth use \(X=1/s\) and degree-11/50 homogeneous fourth forms. At each listed common tangent of finite slope \(v\) blow up \(X=w(v+Y)\), dividing each germ by its checked multiplicity in \(w\). The point blow-up intersection formula gives \(I\ge mn+\sum I_{\text{listed infinitely-near points}}\) for parent multiplicities \(m,n\); an unlisted direction can only increase the lower bound. The program checks each common tangent gcd is a power of the claimed linear polynomial and decreases jet precision by the actual multiplicity. Successive pairs for the linear center are (1,5),(1,2), contributing 7. For each quadratic center they are (2,2),(1,2), contributing \(2\cdot6=12\). At fourth infinity they are (2,10),(2,4),(1,4),(1,2), contributing 34. Hence **\(g^{53}\mid G\)**.
* **Affine-terminal \(P_9\).** The separate [whole affine-terminal theorem](../sdirk-eight-silent-eighth-arithmetic-affine-diagonal-closed/README.md) proves \(P_9\) monic irreducible separable in \(K[g]\) and excludes \(P_9(g)=0\) for **every physical arithmetic tableau**. Its multiplicity in this new determinant is not inferred from that exclusion. Put \(E=K[\alpha]/P_9(\alpha)\), \(w=g-\alpha\). In \(E[[w]]\), normalize \(D(\alpha,s)\) to monic \(d(s)\); its leading coefficient and discriminant are units verified by explicit inverses in \(E\). For \(i<2\), \(d^{2-i}\) divides \((\partial_g^i T)(\alpha,s)\) in \(E[s]\); for \(i<4\), \(d^{4-i}\) divides \((\partial_g^i C)(\alpha,s)\) there. All six are checked as exact zero remainders. At each of the two distinct geometric roots of \(d\), Taylor expansion puts \(T,C\) in powers two and four of the local maximal ideal. Each local intersection is at least \(2\cdot4\), so **\(P_9^{16}\mid G\)** in \(K[g]\). These are false contact centers, not valid physical fourth calibrations.

Strictness gives \(g\ne0\), and the true affine-terminal exclusion gives \(P_9(g)\ne0\). Therefore the necessary original quotient is \(G_*=G/(g^{53}P_9^{16})\) of **degree 3577**.

## Degree-preserving final separation

At \(p=65521,\ t=181,\ u=34073\), each source coefficient reduces and all three fourth-graded pairs attain their actual grades. Division by the monic physical-boundary factor commutes with this reduction. The actual \(G\) has residue degree 3774, leading coefficient 47071, so \(G_*\) retains degree 3577 with unit leading coefficient. Direct finite Euclid proves
\[
                   \gcd(\overline{G_*},\overline{G_A}+\overline{G_M})=1.
\]
The reduced second parent has degree 3576 and leading coefficient 62117. This is a genuine characteristic-zero obstruction: the quotient by the monic normalization of \(G_*\) is finite free over the DVR at this place; multiplication by \(G_A+G_M\) has invertible reduction and hence unit determinant. The source pair has no common root in any characteristic-zero extension. This step, **not** the raw modular gcd \(g^{20}P_9^8\), excludes the chart. The [four-version portable Lean gate](../../lean/RKCert/ReviewedNative/SDIRK8EntireArithmeticClosed.lean) checks the full Bézout identity, both grades and leading coefficients, digit bounds and absence of carries. The source-level characteristic-zero intersection theory is not claimed as a Lean formalization.

Run with python-flint 0.9.0:
* **boundary.py** rebuilds the original fourth parents, all three boundary calculations and the degree bound.
* **fifth_rows_closed.py** derives the two additional fifth conditions, checks exact source gauge divisions, and takes all three full modular resultants at 65521 and 1783.
* **direct.py** reads **no original function-field eliminant**. It independently reconstructs the full split-place problem at 1783 from 23 fourths, 25 diagonals apiece, and nine true fifth coordinates with raw trial amplitudes zero/one at each pair. It rebuilds the actual terminal curve and three clock parents and recomputes both geometric boundary-factor multiplicities and the Bézout receipt. The source programs accept optional --graph DIR for an out-of-tree original geometry.

## Coverage by shape and literal head

The [nine-site Padé ledger](../sdirk-eight-silent-one-nine-site-pade/README.md#three-scalar-numerators) proves \(0\ne S\in\operatorname{span}(L_3,L_4,L_5)\). For a quintic, the shifted Legendre three-term recurrence gives its monic normal form \(S=(X-\rho)L_4+\eta L_3\).

| \(\deg S\) | Shape | Literal star head | Literal arithmetic head |
|---|---|---|---|
| 0, 1, 2 | impossible by the paid orthogonality and \(S\ne0\) | [Padé](../sdirk-eight-silent-one-nine-site-pade/README.md) | same |
| 3 | pure \(L_3\); original weights unrestricted | [weight-independent pure-cubic proof](../sdirk-eight-pure-cubic-weight-independent-silent-eighth/README.md) | same |
| 4 | pure \(L_4\) (unaffected scalar argument) or mixed \(L_3,L_4\) (terminal-derivative step conditional) | [pure fourth](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-pure-cubic-silent8-closed/README.md), [coprime first law](../sdirk-eight-coprime-mixed-quartic-star-gap-weight-independent-eighth/README.md) and [coprime alternate law](../sdirk-eight-coprime-mixed-quartic-alternate-star-weight-independent-eighth/README.md); broader coverage conditional | [coprime arithmetic head](../sdirk-eight-coprime-mixed-quartic-arithmetic-closed-weight-independent-eighth/README.md); broader coverage conditional |
| 5 | \(\eta=0\) | [affine multiple of \(L_4\)](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-zero-l3-silent8-closed/README.md) | same |
| 5 | \(\eta\ne0\) | [entire star](../sdirk-eight-silent-eighth-entire-star-closed/README.md) | this packet |

The two head types exhaust the literal first two ordinary-stage responses from the [original three-head pencil](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md). Both signs of \(t\) and every rear embedding are covered. No silent-stage relabeling is used.

The [separate placement corollary](PLACEMENT.md) combines these degree-two cases with the prior constant and affine ledgers; the **entire physical reverse-live silent-eighth exclusion is conditional**, not currently established without the missing original-weight premise under the same support and chronology. It does not change the unrestricted stage interval.
