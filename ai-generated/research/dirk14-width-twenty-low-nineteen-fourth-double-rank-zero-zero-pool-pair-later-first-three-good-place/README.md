# Later zero-pool pole: the first-three parameters are p643 units without a fourth-pole read

**Exact scope.** Use the original real DIRK14 width-twenty tuple \((12,14,15,16,18,19,20)\), \(\dim U=0,\ f_5=3\), with hidden cubic, zero-\(\xi\)-pool active double, two ordinary weighted exterior cleans and literal exterior ghost. Assume the first pole is strictly after the third distinct nonzero retained debut as in the [finite first-three proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-finite-prefix-fourth-read/README.md). Let \(r,e,t\) be those first three actual proper retained labels, \(S=r+e,\ P=re,\ h=1/S,\ u=P/S^2,\ D=6u-1,\ \tau=t/S=u/D\). Then at every compatible place above \(643\), \(u,h,r,e\) are units. If \(D\) is a unit then \(t\) is a unit; if \(D\) is nonunit, \(t\) is nonintegral with order \(-v(D)\) and the two explicit boundary equations below are necessary. Neither case asserts integrality of the fourth clock, nor any later-pole exclusion.

## 1. True equations and the exact role guards

Write \(P_4=x^4-\sigma_1x^3+\sigma_2x^2-\sigma_3x+\sigma_4\) for the complementary Gauss quartic. Use the exact proportional first-three remainder vectors \(R_i,C_i\) from equation (3) of the [finite-prefix theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-finite-prefix-fourth-read/README.md#2-finite-spectrum-without-expanding-a-resultant). On the characteristic-zero ingress \(C\ne0,\ D\ne0,\ u\ne0,\ h\ne0\). The [good-prime quartic proof, §3](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-fourth-good-prime-ingress/README.md#3-every-p643-role-is-good) verifies all \(105\) role guards at \(643\) independently of the other parameter values: \(\rho,\sigma_1,\sigma_3,\sigma_4\) are units and \(\sigma_2\) is integral. The arguments here use the listed quartic guards (in fact the \(\rho\) unit is not needed yet). A compatible prime place on the actual Gauss field extends to the algebraic actual first-three parameter field by the finite-prefix theorem. We use that place on the original quantities, without any real ordering argument in the residue ring.

For later use, the exact two sums of remainder coefficients are \(U_1=R_1+R_2,\ k_1=12(C_1+C_2)\), and the scaled coefficients are \(J=D^2 R_2,\ K=12D^2 C_2\). Thus \(U_1K=J k_1\) holds as a cleared polynomial identity, with
\[
\begin{aligned}
U_1&=1-2u-\sigma_1 h(1-u)+\sigma_2 h^2-\sigma_3 h^3,& k_1&=4u-1,\\
J&=D^2(1-u-\sigma_1h+\sigma_2h^2)+uD(1-\sigma_1h)+u^2,&
K&=D^2(-1+3u)-uD+3u^2 .
\end{aligned}
\tag{1}
\]
This uses only first-three proportionality; the fourth-pole polynomial of the earlier good-prime theorem is not used at any point.

## 2. Full unit cover

**Initially \(u\) could be nonintegral.** If \(v(u)<0\), \(\tau\) has residue \(1/6\) and \(C_2\) has order \(v(u)\); \(C_1/C_2,C_0/C_2\) have residues \(1/3,-1/36\). For integral \(h\), the residues of \((R_2,R_1,R_0)/u\) are \((-1,-1+\overline{\sigma_1h},(1+1/6-\overline{\sigma_1h})/6)\). The degree-one equation forces \(\overline{\sigma_1h}=2/3\), after which the degree-zero equation would identify \(1/12=1/36\), impossible. For \(H=v(h)<0,\ A=v(u)<0\), the only potential lowest orders of \(R_1\) are \(H+A,3H\), from \(\sigma_1hu,-\sigma_3h^3\), with unit coefficients. Unless equal, the minimum is below both \(A\) and \(2H\), contradicting \(R_1=R_2 C_1/C_2\) and \(v(R_2)\ge\min(A,2H)\). If equal, \(A=2H\), but \(R_0\) then has unique leading term \(\sigma_4h^4\) of order \(4H\), while \(R_2 C_0/C_2\) has order at least \(2H\). Thus \(u\) is integral in either branch.

**If \(D\) is nonunit.** The residue of \(u\) is \(1/6\), \(L=v(\tau)<0\), \(v(C_2)=2L\), and \(C_1+C_2\) is a unit by (1). Were \(H=v(h)<0\), the exact \(U_1\) would have unique order \(3H\), while \(v(R_2)\ge2\min(L,H)\). Proportionality gives \(3H\ge2\min(L,H)-2L\), impossible whether \(H\ge L\) or \(H<L\). Thus \(h\) is integral in this branch. If its residue were zero, (1) would specialize to \(K=3u^2,\ J=u^2,\ U_1=2/3,\ k_1=-1/3\), requiring \(2/3=-1/9\), impossible at \(643\). Hence \(h\) is a unit here. No restriction discards the residue \(D=0\).

**If \(D\) is a unit.** The exact centered coefficient factorizations are
\[
 12D^2 C_1=9u^2(4u-1),\qquad
 12D^2 C_2=(4u-1)(27u^2-12u+1).
\tag{2}
\]
If \(H=v(h)<0\), \(R_0\) has order \(4H\), \(R_1\) order \(3H\), and \(R_2\) order at least \(2H\). The integral coefficient vector \(C\) has at least one unit (if both \(C_1,C_2\) vanish in residue, \(4u-1=0\) by their sum, and \(12C_0\) then reduces to \(1/16\)). Projective proportionality now forces \(\overline C_1=\overline C_2=0\), so \(\bar u=1/4\) and \(C_0\) is a unit. If \(u=1/4\) exactly, \(C_1=0\) but \(R_1\ne0\) by the unique leading term, contradiction. Otherwise the two \(C_1,C_2\) have the same order by (2), because \(9u^2\) and \(27u^2-12u+1\) are units there (the latter reduces to \(-5/16\)). This contradicts the unequal orders of \(R_1/R_0,\ R_2/R_0\), the first exactly \(-H\), the second at least \(-2H\). Hence \(h\) is integral also here.

If integral \(u\) had positive order, \(D\) is a unit and the first-three residue expansions of the finite-prefix proof apply. For \(h\) a unit, \(R_0\equiv\sigma_4h^4\) is nonzero but \(R_2C_0/C_2\) reduces to zero. Otherwise the degree-one minor has leading terms \(-4u^2-\sigma_3h^3\), requiring \(3v(h)=2v(u)\). The degree-zero minor has its common terms \(-u^2+\sigma_1hu^2\) canceled, leaving \(\sigma_4h^4\) as a unique lowest term (all other terms have factors \(u^3,hu^3,h^2u^2\)). This is impossible. Thus \(u\) is a unit.

Finally with \(u,D\) units and \(\bar h=0\), the scaled monic quartic specializes to \(x^4\). The scaled cubic hull \(V_3=x^3-(1+\tau)x^2+(u+\tau)x-u\tau\) has unit constant since \(u,\tau\) are units. The two nonzero proportional remainders would make \(x^2(x^2/4-x/3+u/2)\) proportional to \(x^4\) modulo this cubic; \(x^4\) is a unit in the quotient, and the primitive remainder is nonzero by the \(C_i\) check. Cancel \(x^2\) in the quotient. The remaining degree-at-most-two polynomial has coefficient \(-1/3\) at \(x\) and cannot be divisible by the cubic. Therefore \(h\) is a unit also in this final case. In particular \(S=1/h\) is a unit, \(P=uS^2\) is a unit, and the actual \(r,e\) are integral roots of the monic \(x^2-Sx+P\) with unit product, so both are units. The order of \(t=S u/D\) is now as stated, without assuming either branch of \(D\) impossible.

## 3. The nonunit D boundary, retained

If \(v(D)>0\), \(\bar u=1/6\) and \(t\) has a pole. The scalar multiplier \(\lambda=J[x(x-r)(x-e)](t)/P_4(t)\) is a unit reducing to \(1/4\), since the two polynomial leading terms at that nonintegral \(t\) are \(t^4/4\) and \(t^4\) with other coefficients integral. Consequently \(P_4-4J[x(x-r)(x-e)]\) vanishes in residue at the two reduced actual \(r,e\). They are distinct, since the quadratic's discriminant is \(S^2(1-4u)\) with residue \(\bar S^2/3\ne0\). Monic reduction by \(x^2-Sx+S^2/6\) gives the necessary boundary equations
\[
 14 S^3-15\sigma_1 S^2+18\sigma_2 S-18\sigma_3=0,\qquad
 S^4-\sigma_1 S^3+\sigma_2 S^2-6\sigma_4=0
                         \quad\text{in residue}.
\tag{3}
\]
For example \(J[x(x-r)(x-e)]\) has remainder \(-S^3x/36+S^4/144\) there. These are exact constraints, not an assertion that the two polynomials are coprime in any role. No computation or fourth-clock cover is added.
