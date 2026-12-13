# Numerical terminal one allows at most six strict off-pole predecessors

**Theorem.** In the original real width-twenty ordinary DIRK14 tuple \((12,14,15,16,18,19,20)\), \(\dim U=0,\ f_5=3\), hidden cubic, active zero-\(\xi\)-pool double, and three ordinary weighted exterior cleans including the literal origin, suppose \(i<a<j\) and the other proper clean \(t\) has numerical clock one. At most six actual off-pole R raws strictly precede the first pole \(i\). Thus the first pole is at most seventh proper among retained stages, or at most sixth proper when there is a genuine strict retained zero. This uses both physical orientations of \(t,j\), includes an actual extra origin in the off-pole raw count, and assumes no claim about fewer than seven strict off-pole predecessors. No arithmetic selector is used.

## 1. Seven raw predecessors force a quartic coefficient equality

Use the actual forward flags and fixed pole profile of the [terminal-one third-pole reduction](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-first-proper-terminal-one-third-pole-reduction/README.md) and [active-pole census](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-active-pole-census/README.md). The nonfirst unweighted axis \(e_s\in F_3\) can be cleared at the original input. The true \(v\in F_4\) matches the monic quartic \(P\) on all fourteen distinct off-pole R labels and \(v=(C-\rho I)w\), with \(F_6=\mathbb R e_s+w\mathcal P_3,\ F_7=\mathbb R e_s+w\mathcal P_4\). The four roots of \(P\) are the complementary derivative roots after omitting \(\rho,a\) from \(L_7'\); all are positive, simple, and distinct from \(\rho\).

Use the true degree-five and degree-six inputs \(C(P(c)-v), C^2(P(c)-v)\), with their original \(s\) entries cleared separately. Each is zero throughout the strict original prefix of \(i\): literal origin by its \(C\) factor, every actual off-pole R raw by equality \(P(c)=v\), and \(s\) by pure clearance; neither proper clean nor either pole raw is strictly earlier. Thus both advances are zero there by lower triangularity. Their original scalar primitive errors in \(F_6,F_7\) give polynomials
\[
 \Psi(x)=(x-\rho)J[xP](x)+P(x)R_3(x),\qquad
 \Phi(x)=(x-\rho)J[x^2P](x)+P(x)R_4(x),\qquad \deg R_3\le3,\quad\deg R_4\le4
\]
vanishing at every strict off-pole R clock, by multiplying each actual zero read by \(c-\rho\). No division by a head or supposition that the first pole is explicit is used. The literal origin is not counted as an R label; any actual extra retained origin is counted.

The degrees are at most seven and eight. The first polynomial is nonzero: otherwise \(P\mid J[xP]\) because \(P(\rho)\ne0\), and each of its four simple roots would also be a derivative root of \(J[xP]\). This gives eight roots counted with multiplicity in a nonzero degree-six primitive. If at least seven actual distinct strict R clocks occur, exactly seven can occur, and \(\Phi=(A+B x)\Psi\) for real constants \(A,B\). At the roots of \(P\), cancellation of the nonzero \(x-\rho\) gives \(P\mid J[x^2P]-(A+Bx)J[xP]\). This difference has an exact factor \(x^2\), coprime to \(P\), so its quotient by \(x^2\) is \((-A/2+(1/7-B/6)x)P\): the constant and leading terms determine that degree-at-most-one quotient, using \(P(0)\ne0\) and monicity. Write \(P(x)=\sum_{k=0}^4 p_k x^k\). Comparing the four intervening coefficients gives
\[
  p_{k-1}\left(\frac{5-k}{7(k+2)}-B\frac{5-k}{6(k+1)}\right)
       + A p_k\,\frac{k}{2(k+2)}=0,\qquad 1\le k\le4.
\]
The coefficients \(p_k\) are all nonzero because all four roots are positive. If \(A=0\), the required first bracket cannot vanish for two different \(k\); thus \(A\ne0\). It follows that \(t_k=-k p_k/((5-k)p_{k-1})\) is affine in \(1/(k+1)\). In particular \(3t_2-8t_3+5t_4=0\). With \(s_1,s_2,s_3,s_4\) the elementary sums of the four roots of \(P\), the last equality implies
\[
                     G=s_1s_2^2-6s_1^2s_3+10s_2s_3=0.
\]
This is obtained by substituting \(t_2=2s_2/(3s_3),\ t_3=3s_1/(2s_2),\ t_4=4/s_1\) and multiplying out their nonzero denominators.

## 2. Exact squareclass separation of the fixed Lobatto roots

The six roots of \(L_7'\) have the form \((1\pm\sqrt{z_k})/2,\ k=1,2,3\). The three distinct \(z_k\) are in \((0,1)\) and solve
\[
                        429 z^3-495 z^2+135 z-5=0.
\]
This follows from the usual shifted odd \(L_7\) formula, differentiated in its centered variable. Let \(K\) be the splitting field of this cubic, with its actual algebraic roots. The cubic is Eisenstein at 5, in particular irreducible and with a transitive cubic Galois group inside \(S_3\). At either of the primes 5 and 11 all local extensions of \(K\) over the rational local field are tame, because the Galois group order divides six. The inertia group is cyclic in a tame extension (equivalently its action on a uniformizer modulo the maximal ideal injects into the residue multiplicative group when wild inertia is trivial). Its order equals the ramification index and is the order of a cyclic subgroup of \(S_3\).

At a place above 5 all cubic roots are integral by the unit leading coefficient, then of positive rationally normalized valuation by reduction. The intermediate terms have order greater than one, so the leading term must tie the constant of order one: \(v_5(z_k)=1/3\) for every root. Thus the local ramification index is divisible by three and, by the cyclic subgroup observation, is exactly three. Normalized to integer orders in \(K\), each \(z_k\) has odd order one at this place. Every product of an odd number of distinct roots is accordingly nonsquare in \(K\).

At a place above 11 the unit root is simple modulo 11: the reduced cubic is the nonconstant linear \(135z-5\); it has one integral root by the simple Hensel lift, and no other integral root since every integral root would reduce to the same simple root. For a pole root of valuation \(v<0\), the two candidate lowest terms are the linear term of order \(v\) and the leading term of order \(1+3v\): the quadratic term has order \(1+2v>1+3v\), and the constant order is zero. Thus both remaining roots have valuation \(-1/2\). The inertia order is now divisible by two, hence exactly two by the same tame cyclic argument. On \(K\)'s integer-normalized valuation the unit root has order zero and each pole root has odd order \(-1\). The product of a unit and a pole root is nonsquare, and every two-root product is its Galois conjugate because the transitive cubic group acts transitively on two-element subsets. Consequently no nonempty product of the three distinct \(z_k\) is a square in \(K\).

Therefore the three squareclasses are independent, and adjoining their square roots gives all independent sign changes over \(K\). One elementary justification of the multiquadratic step is induction: in a previously generated full sign extension, a square root of an element of the base must be an eigenvector for each sign involution, hence a base multiple of one monomial in the previous roots; it can exist only in their span of squareclasses. This proves the degree doubles and the eigenvector basis at every new independent class. In particular if \(u,v\) are signed square roots of two distinct \(z_k\), the four elements \(1,u,v,uv\) are linearly independent over \(K\).

## 3. The fixed quartic equation is impossible in both allocation types

If the omitted pair \(\rho,a\) is antipodal about \(1/2\), the complementary quartet consists of two full pairs. Write \(s\) for the sum of their two products \(x(1-x)\); then \(s_1=2,\ s_2=1+s,\ s_3=s\) and \(G=2(1-2s)(1-3s)\). The products are both strictly below \(1/4\), since the centered cubic has no zero root. Thus \(s<1/2\). If \(s=1/3\), the two corresponding squared centered roots sum to \(2/3\), so the *omitted* squared centered root would be \(15/13-2/3=19/39\). That reduced rational cannot solve the cubic: its numerator \(19\) does not divide the constant \(5\). Thus \(G\ne0\) in this type.

If the omitted pair is not antipodal, the complement has one full pair of product \(q=x(1-x)>0\), and two singles \((1+u)/2,(1+v)/2\) from different squared roots. Put \(S_0=u+v,\ Z=u^2+v^2,\ V_0=uv\). Then \(S_0^2=Z+2V_0\), \(V_0^2\in K\), and \(S_0V_0=u^2v+v^2u\). The elementary sums are
\[
 s_1=2+S_0/2,\quad
 s_2=A_0+3S_0/4+V_0/4,\quad
 s_3=B_0+\gamma S_0+V_0/4,\quad
 A_0=q+5/4,\ B_0=q+1/4,\ \gamma=q/2+1/4.
\]
The respective \(uv\) coefficients of \(s_1s_2^2,\ s_1^2s_3,\ s_2s_3\) in the basis \(1,u,v,uv\) are
\[
             5A_0/2+9/4+3Z/16,\qquad 1+4\gamma+B_0/2+Z/16,\qquad
             (A_0+B_0)/4+3\gamma/2 .
\]
For the middle coefficient, \(s_1^2=4+2S_0+Z/4+V_0/2\), so the \(uv\) terms in its product with \(s_3\) come from \((4+Z/4)(V_0/4)\), \(2\gamma S_0^2\) and \((V_0/2)B_0\). Combining the three coefficients gives \(1/8-3Z/16\) in \(G\). This cannot be zero: \(Z=2/3\) would force the third squared centered root to equal \(15/13-2/3=19/39\), already ruled out by the rational-root test. All these coefficients lie in \(K\), so independence proves \(G\ne0\) also in this type. This final obstruction uses only the fixed role field and no extension or reduction of variable real tableau coefficients. Both allocation types contradict the necessary coefficient equality, proving the six-raw cap. It does not rule out any case with six or fewer strict off-pole predecessors.
