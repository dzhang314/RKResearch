# The weighted-origin \(H\) double: the exact numerical \(E=0\) branch has good fit units

**Exact scope.** Use the original real width-20 DIRK14 rank tuple \((12,14,15,16,18,19,20)\), \(\dim U=0,\ f_5=3\), hidden cubic, active zero-\(\xi\)-pool double, literal weighted exterior origin and two proper exterior cleans with \(\Lambda_{\rm clean}=0\), in the first-proper-clean straddle of the [\(H\)-prefix theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-weighted-origin-H-prefix-cuts/README.md). Assume four live proper retained predecessors \(r,e,t,d\) before the first pole \(\rho\), with no extra retained origin before \(d\). Assume the actual numerical equation \(E=0\) defined below. This is not a fifth/sixth chart exclusion: we do **not** assert here that either chronology forces this equation, or that the remaining unit-fit residue systems are empty. No computation was run.

## 1. Exact notation and projective equation

Use the true first-three fits of the [\(H\) fourth ingress](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-zero-pool-pair-three-clean-weighted-origin-H-fourth-ingress/README.md). Let \(S=r+e,\ u=re/S^2,\ D=6u-1,\ h=1/S,\ t/S=u/D\). Normalize physical clocks by the nonzero proper pole \(\rho_{\rm phys}\), denoted \(\pi\) when used as the seven-adic uniformizing scale; in the new numerical variable the pole is 1. The actual monic complementary profile \(P\) is cubic, \(P=x^3-\sigma_1x^2+\sigma_2x-\sigma_3\). Write \(p_0=x(x-r)(x-e),\ W_3=(x-r)(x-e)(x-t),\ p_1=xW_3\), and \(J=\int_0^x\). The exact fits are
\[
 Jp_0-\lambda P=W_3 U,\quad Jp_1-\mu P=W_3 V,\quad
 U=x/4+c,\quad c=\frac{\lambda P(0)}{ret},\quad
 \mu/\lambda=B_1=\alpha_0+\kappa x,
\]
where \(\lambda,c\ne0,\ \alpha_0=\alpha-t,\ \alpha=Su/[5(9u-2)],\
 \kappa=-6(1-4u)/[5(9u-2)],\ \theta=1/5-\kappa/4\).
Indeed the affine \(J(xp_0)/Jp_0\) fit at the first two proper roots gives \(\alpha,\kappa\) with actual nonzero primitive denominators, and \(t/S=u/D\) gives its third fit. As a polynomial identity
\(Jp_1-B_1 Jp_0=\theta x^2 W_3\); divide off the three actual calibrated roots and the double initial zero, and compare the leading coefficient. Hence
\[
 V=\theta x^2+B_1 U=x^2/5+(\alpha_0/4+\kappa c)x+\alpha_0 c.
\tag{1}
\]
The leading term \(1/5\) is exact here because \(P\) is cubic.

Let \(B=U(d)/d=1/4+c/d,\ A=1+B\), where \(\eta=V(d)/d\) is the true off-pole fourth diagonal. The true fourth relation is \(\eta A=(d-t)B\). To pay it here, \(p_1\) first pivots at \(d\), while \(p_0\) only previously pivots at the explicit \(t\); since no extra origin precedes \(d\), the strict-prefix \(Tp_0\) is zero. Thus \(K_Tp_0=0\) at \(d\) says that its \(t\)-tap times \((d-t)p_0(t)\) equals \(\eta Tp_0(d)\). Use \(Tp_0(d)=W_3(d)U(d)\), \(Tp_1(d)=W_3(d)V(d)\) from the true fitted discrepancies, and cancel the nonzero \(W_3(d)\); this gives the stated equation without a diagonal division.

Write \(Q=Jp_0(1),\ R'=J[xp_0](1),\ M=Jp_1(1)=R'-tQ,\ R=(1-t)Q-5M/4\). The hypothesis \(E=(1-t)Q-AM=0\) is exactly \(dR=c M\). Here \(M,R\ne0\) in characteristic zero: either zero forces both, and since \(t\ne1\) it gives \(Q=R'=0\). The two scalar integrals at 1 would then give \(S=6/5,\ re=3/10\), so \(t=1\) by the paid midpoint formula, contradiction.

There is a useful cleared form of the true fourth equation, valid without reducing \(d\) or dividing by its residue. With \(a_2=(4/5-5\kappa/4)c-t/4-5\alpha_0/16\), its exact polynomial is
\[
 a_2d^2+c(-t-3\alpha_0/2-\kappa c)d-\alpha_0c^2=0 .
\]
This is \(d(d-t)U(d)-(d+U(d))V(d)=0\) using (1); the leading cubics cancel. Substituting \(dR=cM\) yields
\[
               a_2 M^2+(-t-3\alpha_0/2-\kappa c)MR-\alpha_0 R^2=0 .
\tag{2}
\]

## 2. Good first-three scale; the lone possible scale pole fails \(E=0\)

Choose a compatible place above seven, available by the first-three algebraicity already proved in the \(H\) ingress. Normalize \(v(\pi)=1,\ v(7)=6\). In the pole-normalized cubic \(\sigma_3\) is unit and the fixed complementary labels have distinct residues in \(\{2,3,4,5,6\}\). The first two good-place bullets of the \(H\) ingress, for \(u\) integral and \(D\) a unit, use only the cubic remainder proportionality and apply here. So does its argument excluding \(v(u)>0\): in that case a pole of \(h\) would force \(\bar u=1/4\) by the constant leading remainder, impossible; for integral \(h\) the two ratios and its four-orbit nonzero \(F\) proof apply unchanged. Hence \(u,D\) are units without a fourth-debut assumption.

Also \(h\) cannot have positive order. The normalized cubic then reduces to \(x^3\); its remainder has unit constant coordinate \(u\tau\), so proportionality to the integral primitive remainder, which is not zero in residue, is meaningful. In the residue quotient by \(x^3-(1+\tau)x^2+(u+\tau)x-u\tau\), cancel the unit \(x^2\) in the proposed proportionality between \(x^3\) and \(x^4/4-x^3/3+ux^2/2\). This would give a polynomial of degree two with leading \(1/4\) zero in a monic cubic quotient, impossible.

Suppose \(H_0=v(h)<0\). The exact constant remainder uniquely leads at order \(3H_0\), so \(\bar C_1=\bar C_2=0,\ \bar u=1/4\) and \(C_0\) is unit. From the exact formulas,
\[
 12D^2 C_1=9u^2(4u-1),\qquad
 12D^2 C_2=(4u-1)(27u^2-12u+1).
\]
Both factors besides \(4u-1\) are units. If \(\sigma_2\) is a unit, \(R_1\) has order \(2H_0<v(R_2)\), contradicting these two equal-order coefficients (or their simultaneous exact zeros). Among the four dilation orbits of complementary triples, \(\bar\sigma_2=0\) occurs only at the coset of \(124\); avoiding the pole residue 1 leaves \(356\). Here the fixed first lift \(\delta(k)=-k(k-1)/2\) from the \(H\)-prefix theorem gives \(v(\sigma_1)\ge2,\ v(\sigma_2)=1\). Indeed the sum and the square sum of the three subgroup-coset residues vanish, so their first sum drift vanishes. The first second-symmetric drift is \(\frac12\sum k^3\ne0\). If \(H_0<-1/2\), \(R_1\) leads at \(1+2H_0<\min(0,2+H_0)\le v(R_2)\). If \(-1/2<H_0<0\), the ratio \(R_1/R_2\) has residue \(-1/2\), different from the earned \(C_1/C_2\equiv-9/5\); the exact both-zero case is impossible since \(R_2\) is unit. Thus necessarily \(H_0=-1/2\), \(R_2\) is unit, and comparison with \(R_0,C_0\) gives \(v(4u-1)=3/2\).

In this sole scale pole, \(v(S)=1/2,\ t/S\equiv1/2,\ \alpha_0/S\equiv-3/10,\ v(\kappa)=3/2\), while \(c/S\equiv1/24\). For the last coefficient, \(\lambda P(r)=Jp_0(r)\), \(P(r)\equiv P(0)\) as \(r\) has positive order, and \(Jp_0(r)/S^4\equiv1/192\) at \(r/S\equiv1/2\). Divide by \(ret/S^3\equiv(1/4)(1/2)=1/8\). Meanwhile \(Q\equiv1/4,\ M\equiv1/5\), and \(R/S\equiv1/96\): use \(R=Q-5R'/4+tQ/4\) and the first-order expansions \(Q=1/4-S/3+O(S^2),\ R'=1/5-S/4+O(S^2)\). Thus \(d=cM/R\equiv4/5\) is a unit and \(B=1/4+5S/96+o(S)\). Here a remainder \(o(S)\) has valuation strictly greater than \(v(S)\). Equation (1) gives \(\eta=d/5-3S/40+o(S)\). In \(\eta A=(d-t)B\) the first coefficient after subtracting \(d/4\) is \(-d/24+1/32\), yielding \(\bar d=3/4\), different from \(4/5\). This excludes the scale pole under \(E=0\). All intermediate fractional valuation possibilities were included. We have \(u,D,h\) units.

## 3. Exclusion of primitive fit poles

Then the actual \(r,e,t\) are units: \(S\) and \(re\) are units and the first two roots of their monic quadratic are integral, and \(t=Su/D\). The ratio \(\lambda\) cannot have positive order, since at least one of \(Jp_0(r),Jp_0(e)\) is a unit (the two factors \(2e-r,2r-e\) cannot both vanish in residue) and \(P\) is integral. If \(\lambda\) is a pole, the monic cubic divisibility \(W_3\mid P-\lambda^{-1}Jp_0\) reduces to \(W_3=P\). The three actual residue clocks \(r,e,t\) must then be the three distinct complementary ground labels. Among the four dilation triples \(123,136,134,124\), testing each possible omitted \(t\) in \((6re-(r+e)^2)t=re(r+e)\) leaves only \(\{1,3,6\}\) with \(t=6\) when \(r,e=1,3\). Explicitly the three candidate \(t\)'s for pairs in increasing order are \(2,6,4\) for \(123\), \(6,\text{no unit }S,6\) for \(136\), \(6,1,\text{no unit }S\) for \(134\), and \(2,1,4\) for \(124\). Thus \(r,e=k,3k,\ t=6k\), with \(k=2,3,4\) to avoid the pole residue 1, and \(\bar u=5,\ \bar\kappa=6,\ \alpha_0\) integral. At 1 the residues of \(Q,R',M\) are computed from \(S=4k,\ re=3k^2\). The exact \(E=0\) gives the following:
\[
\begin{array}{c|rrr|rr|rr}
 k&Q&R'&M&A&B&1/5+\kappa(B-1/4)&B/A\\ \hline
 2&3&5&4&4&3&2&6\\
 3&1&2&5&5&4&1&5\\
 4&2&1&2&5&4&1&5
\end{array}
\]
Since \(c\) has the same pole order as \(\lambda\) and \(B-1/4\) is unit, \(d=c/(B-1/4)\) has a pole. Dividing (1) by \(d^2\), the penultimate column is \(\overline{\eta/d}\); the actual fourth relation gives the last column instead. This contradiction excludes a pole of \(\lambda\).

The intercept \(\alpha\) can be a pole only at \(\bar u=2/9\). There the normalized cubic \(W_3\) has a double root \(2/3\), and the normalized \(Jp_0\) and its first derivative vanish at that residual root. Because \(\lambda,h\) are units, the exact monic division would make the normalized scaled complementary cubic \(P\) vanish with derivative there. Its roots are distinct in residue, impossible. Hence \(\alpha\) is unit as well, since its numerator is a unit.

## 4. The simultaneous zero residue case is genuinely excluded

The cleared equation (2) is integral in the remaining unit fits. It covers \(d\) integral or nonintegral, and does not invert \(\bar M,\bar R\). We now show they cannot both reduce to zero. Suppose they did. If \(\bar t\ne1\), \(Q=R'=0\) in residue would give \(S=6/5,\ re=3/10,\ t=1\) as above (all numerical denominators are units here). Thus \(\bar t=1\). At this label the first-three proportional \(Jp_1(t)=\mu(t)P(t)\) has zero residue, while \(P(1)\) is unit. Therefore \(B_1(t)\) has zero residue. The exact coefficient
\[
 B_1(t)/S=\frac{3u(1-5u)}{5(9u-2)D}
\]
gives \(\bar u=1/5=3,\ \bar h=\bar\tau=1\). In (1) the \(C_2,C_1,C_0\) residues are \(2,3,4\), while \(R_2,R_1,R_0\) are \(2-\sigma_1,3+\sigma_2,3-\sigma_3\). Proportionality gives \(\bar\sigma_2=2\bar\sigma_1\), \(\bar\sigma_3=2\bar\sigma_1-1\). Checking the ten ground triples leaves only \(356\): the first equality leaves \(236,346,356\), and the second leaves just \(356\). Here \(\bar\sigma=(0,0,6)\).

At that role the fixed first lifts of \(3,5,6\) from the \(H\)-prefix theorem give first scaled coefficients \((0,2,2)\) for \((\sigma_1,\sigma_2,\sigma_3)-(0,0,6)\). Let \(\ell_f=\lambda h\) (the proportionality of normalized remainders), with \(\bar\ell_f=1\) since \(C_2/R_2\equiv1\). Linearize the three exact identities \(C_i=\ell_f R_i\) at \((\bar u,\bar h,\bar\ell_f)=(3,1,1)\). For first scaled coefficients \(u_1,h_1,\ell_1\), the first scaled \(\tau\) coefficient is \(3u_1\); the derivatives of \(C_2,C_1,C_0\) are \(5u_1,0,u_1\), and those of \(R_2,R_1,R_0\) are \(3u_1,-4u_1+2,3u_1-2-4h_1\). Thus
\[
 5u_1=3u_1+2\ell_1,\qquad 0=-4u_1+2+3\ell_1,\qquad
 u_1=3u_1-2-4h_1+4\ell_1 .
\]
The homogeneous coefficient matrix is invertible. If any of the actual shifts in \(u,h,\ell_f\) had smallest order strictly between zero and one, dividing by a shift of that order would give a nonzero solution of this homogeneous system, since the fixed profile changes only in order at least one. Thus all first divisions by \(\pi\) are legitimate, and the unique solution gives \(u_1=2,\ h_1=-1,\ \ell_1=2\).

Consequently the first coefficients of \(S=1/h,re=u/h^2,t=\tau/h\) are \(1,1,0\) in \(\mathbb F_7\). The values of \(Q,R'\) are both 2 in residue; their first coefficients are \(-1/3+1/2\equiv6\) and \(-1/4+1/3\equiv3\), respectively. Thus \(v(t-1)>1\), \(v(M)=1\) with \(M/\pi\equiv4\), and \(A=(1-t)Q/M\) has positive order. The coefficient \(c=\lambda P(0)/(ret)\equiv1/3\) (here \(P(0)\equiv1\) and \(\lambda\equiv1\)). Hence \(B\equiv-1\) and \(d=c/(B-1/4)\equiv3\), while \(t\equiv1\). The true fourth \(\eta\) is integral from (1) at this unit \(d\). Its equality \(\eta A=(d-t)B\) would have zero left residue and nonzero right residue. This excludes the simultaneous zero case.

The conclusion is that the actual numerical \(E=0\) branch has units \(u,D,h,\lambda,\alpha,c\) and \((\bar M,\bar R)\ne(0,0)\). It satisfies the exact cleared (2). Cases with precisely one of \(\bar M,\bar R\) zero have not been discarded (they can describe a fourth clock of nonzero valuation), and no subsequent selector has been run.
