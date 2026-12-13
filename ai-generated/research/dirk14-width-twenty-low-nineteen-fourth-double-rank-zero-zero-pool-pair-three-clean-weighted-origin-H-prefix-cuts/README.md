# The weighted-origin \(H\) double: analytic lower and upper pole-debut cuts

**Exact scope.** Take the original real ordinary width-20 DIRK14 rank tuple \((12,14,15,16,18,19,20)\), \(\dim U=0,\ f_5=3\), hidden cubic, active zero-\(\xi\)-pool double, and three ordinary weighted exterior cleans, with the literal first clean the weighted origin. Work in the surviving \(\Lambda=0\) first-proper-clean straddle of the [three-clean table](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-gated-chronologies/README.md); \(\Lambda\) is the exterior clean parameter, not a primitive multiplier. The first actual pole can occur only at the fourth, fifth or sixth distinct proper retained debut. It has at most five strict off-pole physical \(R\) predecessors, so an extra retained origin reduces the upper debut to fifth. Both cuts are proved below by exact stage identities and small hand residue calculations. Fourth through sixth remain open where consistent with the count. No other \(\Lambda\), exterior allocation or unrestricted width is addressed.

The actual proper clean labels \(a,t\) and the distinct pole \(\rho\) are roots of
\[
 H(x)=\frac{L_6(x)+L_7(x)}x
 =3432x^6-11088x^5+13860x^4-8400x^3+2520x^2-336x+14 .
\]
This is the shifted Legendre convention of the [fixed clean endpoint](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates). The six roots are simple in \((0,1)\): \(xH\) is orthogonal to \(\mathcal P_5\), so \(H\) is orthogonal for the positive weight \(x\); a product of fewer than six sign-changing interior roots would contradict this orthogonality. The actual \(P_4\) of the parent has degree **three** in this branch, the product of the other three \(H\) roots after monic normalization. We use \(P\) for it, and scale \(v,w\) accordingly so \(P=v\) on the off-pole \(R\) raws and \(v=(C-\rho I)w\); \(P(0)P(\rho)\ne0\).

All strict pre-pole physical rows except the literal weighted origin and the sole nonfirst pure axis \(s\) are off-pole \(R\) singletons at distinct clocks, including any actual extra retained origin. Both proper cleans are later than the first pole by the parent straddle. For use below, the [active-pole census, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-active-pole-census/README.md#1-protected-local-square-and-the-two-exact-raw-counts) and the [common forward flags](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md#1-common-hidden-cubic-and-raw-versus-pool-bounds) give
\[
 F_4=K_0+\mathbb Rv,\quad F_5=K_0+v\mathcal P_1,\quad
 F_6=K_0+w\mathcal P_3,\quad F_7=K_0+w\mathcal P_4,\qquad K_0=\mathbb R e_s .
\]
The hidden nonzero cubic \(g\) is supported on \(s\), since it is zero on \(R\) and on the weighted cleans. Thus \(e_s\in F_3\), and \(Ae_s\in F_4\) whose retained trace is proportional to \(v\). Use the principal \(T\) dropping \(s\), with unchanged clocks. For its grade bounds clear the actual \(s\) entry of each input using \(e_s\), then apply the original \(A\). This changes the pure output by an \(F_4\) correction only. It gives \(T(v)\in v\mathcal P_1,\ T(w\mathcal P_3)\subset w\mathcal P_4\); a scalar input of degree at most three has primitive error in \(\mathbb Rv\), and one of degree at most four in \(v\mathcal P_1\). In particular the degree-at-most-four primitive is exact at the first pole where \(v=0\). These are actual stage laws, not order of a compressed method.

## 1. The third-debut scalar condition, with no assumed absence of an extra origin

With no proper predecessor the exact pole primitive of \(x(x-\rho)\) is impossible: the input is zero through that row but the integral is strictly negative. With just one earlier proper clock \(r\), use \(x(x-\rho)(x-r)^2\) instead; all actual inputs in the principal prefix are again zero, and the integral is strictly negative on the interval of length \(\rho>0\). Extra earlier zero clocks do not affect these tests.

Suppose the pole is the third proper debut, with earlier proper labels \(r,e\). Both are live in \(v,w\). Indeed at an earliest earlier proper head-dead row the true advance of \(w\mathcal P_3\) has value zero. Four polynomial read coefficients eliminate all taps from the earlier live heads by Vandermonde: there are at most the earlier proper labels and one extra retained live origin, off-pole \(R\) is singleton, and the literal weighted origin has \(w=0\). There is no earlier head-dead proper row by choice. The deleted \(s\) tap vanishes at this row because its trace is proportional to \(v\). Original \(Ac=c^2/2\) and \(Ac^2=c^3/3\) (the cubic is zero on every retained row) would then force two different values of its own diagonal at a nonzero clock. Thus the first two proper heads are live.

Let \(p_0=x(x-r)(x-e)\). Its principal commutator \(K_Tp_0=(CT-TC-T^2)p_0\) is in \(v\mathcal P_1\). Indeed \(Tp_0-Jp_0\in\mathbb Rv\), \(T(v),Cv\in v\mathcal P_1\), the inputs \(xp_0,Jp_0\) have degree at most four, and \(xJp_0-J(xp_0)=J^2p_0\) cancels the scalar pieces. It vanishes through each of \(r,e\) by the actual zero input, hence its affine multiplier is zero. At \(\rho\), \(p_0(\rho)\ne0\) is its first nonzero input, so this read is minus the square of the actual pole diagonal times \(p_0(\rho)\). Thus the pole is explicit. The exact pole reads for \(p_0,xp_0\) now give \(Jp_0(\rho)=J(xp_0)(\rho)=0\); solving their two scalar equations yields
\[
                         r+e=6\rho/5,\qquad re=3\rho^2/10 .
\tag{1}
\]

At \(r,e\), the real primitive error for \(p_0\) is a constant multiple of \(v=P(c)\); its actual advance is zero at both clocks. Thus
\(P(r)Jp_0(e)=P(e)Jp_0(r)\). If \(U_1x+V_1\) is the remainder of \(P\) modulo the quadratic with roots \(r,e\), this relation is
\[
 U_1\,re[(r+e)^2-3re]+V_1(r+e)[(r+e)^2-4re]=0
\]
after cancelling the distinct factor \(r-e\). For example this follows directly from \(12Jp_0(r)=r^3(2e-r)\) and the symmetric formula at \(e\). Substitute (1) to get \(9\rho U_1+16V_1=0\). After scaling \(x=\rho z\) and taking the monic cubic whose roots are the three complementary \(H\) labels divided by \(\rho\), write \(s_1,s_2,s_3\) for their elementary symmetric functions. The linear functional on remainders modulo \(z^2-6z/5+3/10\) has values \(16,9,6,9/2\) at \(1,z,z^2,z^3\). Thus the necessary equation is
\[
                            9-12s_1+18s_2-32s_3=0 .
\tag{2}
\]
None of these steps uses a weighted tap or a nonzero head at the pole, nor does it exclude an earlier actual retained zero by assumption.

## 2. Six strict predecessors and the common-root division

For the upper cut use the actual inputs \(C(P(c)-v)\), \(C^2(P(c)-v)\), with their \(s\) entries separately cleared by the true \(K_0\) axis. They have grades five and six since \(v\) has grade four. Their scalar models are \(xP,x^2P\), and their actual values vanish throughout the strict original pre-pole prefix: at every off-pole \(R\) raw by \(P=v\), at the literal weighted origin by the \(x\) factors, at \(s\) by the pure clearance, and the two later proper cleans are absent. Triangularity gives zero advances on the same strict prefix; it is not necessary that the pole itself be explicit for this step. Their primitive errors are respectively in \(F_6\) and \(F_7\). Thus every strict off-pole \(R\) clock is a root of both
\[
 \Psi=(x-\rho)J[xP]+P R_3,\qquad
 \Phi=(x-\rho)J[x^2P]+P R_4,\qquad \deg R_3\le3,\ \deg R_4\le4 .
\tag{3}
\]
Indeed multiply each true strict-row equality by \(c-\rho\), using \((c-\rho)w_c=P(c)\); no division by a dead head or by an actual retained zero is used. Their degrees are at most six and seven, since \(P\) is cubic. If \(\Psi=0\), then \(P\mid J[xP]\), as \(P(\rho)\ne0\). Its three distinct nonzero roots, all roots also of the derivative \(xP\), would give six roots counted with multiplicity in degree five. Hence \(\Psi\ne0\).

Six or more strict off-pole \(R\) raws would thus give exactly six distinct common roots, \(\deg\Psi=6\) and \(\Phi=(A+B x)\Psi\), possibly with zero \(\Phi\). At the roots of \(P\) this requires \(P\mid J[x^2P]-(A+B x)J[xP]\). Divide out the exact factor \(x^2\), coprime to \(P\). In the resulting polynomial quotient the constant factor of the multiple of \(P\) is \(-A/2\), and its linear coefficient is \(1/6-B/5\), by the two extreme coefficients. For \(k=1,2,3\) this gives
\[
 p_{k-1}\Big(\frac16-\frac{(k+2) B}{5(k+1)}\Big)
                  +A p_k\frac{k}{2(4-k)}=0,\qquad P=\sum_{k=0}^3p_kx^k .
\]
No coefficient \(p_k\) vanishes because the three roots are positive. Setting \(A=0\) would require two different values of \(B\), so \(A\ne0\). Thus the quantities \(T_k=-p_k k/[p_{k-1}(4-k)]\) are affine in \(1/(k+1)\), giving \(T_1-3T_2+2T_3=0\). In elementary symmetric functions of the three complementary roots this becomes the homogeneous necessary equation
\[
                        s_1 s_2^2-9s_1^2 s_3+18 s_2 s_3=0 .
\tag{4}
\]

## 3. Fixed \(H\) splitting and the two by-hand residue obstructions

The polynomial \(H=\sum_{k=0}^6 a_k x^k\) is Eisenstein at seven: the leader is a unit, every other coefficient is divisible by seven and \(a_0=14\). Choose any place of its splitting field above seven and any actual \(H\) root \(\pi\). Normalize \(v(\pi)=1,\ v(7)=6\). The unit leader implies integral roots, the reduction gives positive order, and any order other than 1 would give a unique lowest term (either the leader at the root or the constant). This proves the stated normalization for each root without assuming its value group. For an actual root \(y=\pi z\), subtract the equation of \(\pi\) and divide by \(a_6\pi^6\) to get
\[
 z^6-1+\sum_{k=1}^5\frac{a_k}{a_6\pi^{6-k}}(z^k-1)=0 .
\]
The \(k\)-th coefficient has order at least \(k\); the first divided by \(\pi\) reduces to \(-a_1/a_0=24\equiv3\). The equation is monic with simple split reduction \(z^6-1\), and all six actual unit ratios factor it, so their reductions run once through \(\mathbb F_7^\times\). For each residue \(z_0\), choose its \(\mathbb Q_7\) sixth-root lift \(\zeta\). The actual \(z^6-1\) is of order at least one, and \((z^6-1)/(z-\zeta)\), read as its polynomial quotient, reduces to \(6 z_0^5\ne0\). Thus \(v(z-\zeta)\ge1\), and first expansion in the exact equation gives
\[
                     \overline{(z-\zeta)/\pi}
                         =-\frac{z_0(z_0-1)}2 .
\tag{5}
\]
One may use integer representatives for leading residues in any first-order calculation, as their differences from the \(\mathbb Q_7\) lifts have order at least six. This step stays entirely in the fixed \(H\) splitting field and needs no place or integrality condition on tableau entries.

For (2), take the actual \(\pi=\rho\). In this scale the other five residues are \(2,3,4,5,6\); list a subset by its three digits. The value of \(2+2s_1+4s_2+3s_3\), the reduction of (2), is the following direct hand calculation:
\[
\begin{array}{c|rrrrrrrrrr}
 &234&235&236&245&246&256&345&346&356&456\\ \hline
 \text{value}&0&5&3&2&3&3&2&5&6&2 .
\end{array}
\]
Only \(234\) could survive reduction. Its three first drifts (5) are \(-1,-3,-6\); the resulting first drifts of \((s_1,s_2,s_3)\) are \((-10,-55,-72)\equiv(4,1,5)\). The leading constant of the expression (2) at the ground lifts has order at least six, and its first coefficient is \(2\cdot4+4\cdot1+3\cdot5=6\) in \(\mathbb F_7\). Thus (2) is actually nonzero.

For (4) the condition is homogeneous, so classify the three-element subsets of \(\mathbb F_7^\times\) up to dilation. Taking cyclic exponents of generator \(3\), the positive successive gaps summing to six are \((1,1,4),(1,2,3),(1,3,2),(2,2,2)\), up to cyclic change. These give representatives \(123,136,134,124\). The corresponding residues of (4), by substitution, are \(5,6,3,0\). In the last case choose \(\pi\) to be an actual root in the triple, so its scaled residues are \(1,2,4\) (the subgroup or its coset before anchoring). There \(s_1=s_2=0\) in residue and \(s_3=1\). From drifts \(0,-1,-6\), the first coefficient of \(s_2\) is \(-5-18\equiv5\). The first two terms of (4) have order at least two, and the third has first coefficient \(18\cdot5=6\) in the field. This also contradicts its actual vanishing.

The tables are explicitly given finite residue computations by hand, not a program run or a new arithmetic certificate. Together these obstructions rule out the third debut and six or more strict off-pole \(R\) predecessors in the named \(H\) straddle only. The literal weighted exterior zero is never counted as a retained \(R\) predecessor.
