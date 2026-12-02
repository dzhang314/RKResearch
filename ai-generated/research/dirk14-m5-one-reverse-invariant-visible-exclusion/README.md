# Real DIRK14 width 19, \(M_5\): invariant quartics cannot have a visible reverse cubic

In the real terminal-one C(2), full-\(E_{11}\) \(M_5\) chart
\[
(\dim E_7,\dots,\dim E_{11})=(14,15,17,18,19),
\]
assume one reverse invariant axis and two forward invariant axes (\(k=1,z=2\)), not-all-zero numeric pools of the reverse head \(q\), and **invariant \(F_4=U_f\)**. There is no such tableau if the true reflected cubic \(d\) is visible (has nonzero \(q\) coefficient). The result includes both a true square outside the saturated numerical band and a true product of a forward mask and the head outside that band. It does not close the invisible \(d\in U_r\) case or give a new unrestricted stage bound.

We use the [actual low and numerical clock bands](../dirk14-m5-reverse-core-zero-pools/README.md) and the [visible-grade local refunds](../dirk14-m5-one-reverse-two-forward-visible-escaping/README.md), §1. Put \(U_r=\mathbb R u\); its axis is supported at one numerical clock \(\rho\). Normalize the nonzero visibility coefficient so that \(d=q+\gamma u\) (up to a nonzero common scale of \(d\)). The terminal equation is literal:
\[
e_s=G(c)+u_s+wS(c),\quad G=xD,\quad D=L_7'/56,\quad
u_s\in U_f,\quad\deg S\le3.
\]
The forward origin row is zero, \(e_s\in E_7,\ c_s=1,\ Ae_s=0\); the forward \(w,U_f\) values are zero at both these physical endpoints. The opposite head \(q\) kills \(U_f\) and the literal terminal axis and is Euclidean-orthogonal to \(u\). The real Lobatto grid is \(\mathcal L=\{0,1\}\cup D^{-1}(0)\), with the fixed actual scalar quadrature weights \(\beta_r>0\). No physical ordinary weight is assumed positive. A row is called clean when both its \(w\) and its \(U_f\) values are zero; a clean row lies in \(\mathcal L\), and a clean row at \(1\) is the literal terminal.

## 1. The invariant quartic, exact bands, and two paid comparisons

The invariant \(F_4=U_f\) forces \(f_5=4\) by the [two-detector outgoing rank argument](../dirk14-m4-forward-core-at-most-two/README.md), using only the genuine grades through seven. Hence both \(w,Cw\) are genuinely in \(F_5\), from \(F_5=U_f+w\mathcal P_1\). As in the [invariant-quartic mask argument](../dirk14-m4-invariant-fourth-five-head/README.md), §1, the local products of \(F_4\) directions are actual \(F_8\) and their support refunds them into \(U_f\). Thus \(U_f\) is spanned by two disjoint genuine indicator masks. Their clocks are distinct and nonzero, and both masks have appeared before the first unmasked row of nonzero clock (not every physical member of a mask need have appeared). For clarity: the first nonzero physical clock has nonzero cubic \(h=Ac^2-c^3/3\) by C(2), so is masked. If only one mask, or only one nonzero clock of the masks, preceded the first nonzero unmasked row, the true \(Ah=0\) on that row would kill the entire signed tap to that first clock. The weighted linear and quadratic stage equations at the unmasked row would then require its diagonal to be both its clock divided by two and its clock divided by three. The earlier \(h\)-values used here are exactly constant on the first clock when all preceding clocks are zero or that clock; the zero-clock \(h\)-values in that prefix are zero. Existence of a nonzero unmasked row follows from the scalar quadratic moment and the zero \(b\)-pool on each mask.

Write
\[
 B_j=\mathcal P_7(c)\oplus U_f\oplus w\mathcal P_{j-4}(c)
 \quad(8\le j\le 11),\qquad B_{11}=B_\infty=\operatorname{Ann}u.
\]
The head/core terms in \(B_j\) have genuine grade at most \(j\); the scalar summand is numerical, not an asserted genuine pure component. By visibility,
\[
 M_4=\operatorname{span}(d,Cd),\qquad
 E_9\cap B_\infty=B_9,\qquad E_{10}\cap B_\infty=B_{10}.
\]
The first identity uses the independent \(q\) head polynomials \(1,x\) in the actual rank-two \(M_4\); the intersection identities follow by annihilators. The full local trace of \(B_\infty\) is the span of \(1,w\) and the mask indicator at that clock if any. The local trace has no physical row deficit except at \(\rho\), where the deficit is exactly one. There are at least eight distinct head labels \(m\) (the \(w\mathcal P_7\) summand is independent). Since the mask clocks are distinct, at most one mask is at \(\rho\).

Set \(I(x)=x(1-x)\) and let \(J_i\) denote monic orthogonal polynomials for \(I(x)\,dx\) on \([0,1]\). For any genuine \(F_{10}\) vector in \(B_{10}\) zero at both physical endpoints, its scalar component is
\(I(a J_4+b J_5)\): the endpoint values give the factor \(I\), and the moments through degree three are paid for the whole vector as well as its true pure head/core terms. If \(C\) of that vector is also genuine \(F_{10}\) in \(B_{10}\), compare in direct \(B_{11}\) after reducing the new scalar part by \((x-1)G\), using \((C-1)e_s=0\). The correction has head degree at most four. Thus the original head cap drops from six to five, and the original \(J_4\) coefficient is zero by
\[
 xJ_4=J_5+J_4/2+(2/33)J_3,\qquad
 xJ_5\equiv J_5/2+(35/572)J_4\pmod D.
\]
If the second \(C\) shift is also true endpoint-zero \(F_{10}\) in \(B_{10}\), apply this comparison to the first shift, where it kills the nonzero \(J_4\) contribution from \(xJ_5\). The original scalar part is then zero and the head cap drops again, to four. These fixed polynomial checks, including \(\gcd(D,J_5)=1\), are in the [Jacobi replay](../dirk14-m4-invariant-fourth-corefree-active-zero/replay.py).

For a mask \(H\), the genuine \(Hw\) has grade nine. If \(u(Hw)=0\), it belongs to \(B_9\) by the actual intersection above; the localized grade-nine refund puts it in \(U_f\). Since \(w\perp U_f\) at each block, \(Hw\) is already orthogonal to \(U_f\), so \(Hw=0\). Thus any genuine mask overlap can occur only at \(\rho\), with \(u(Hw)\ne0\). Independently,
\[
w^2,\quad Cw^2=w\,(Cw),\quad C^2 w^2=(Cw)^2
\]
are all true \(F_{10}\). This use of the last two genuine squares, rather than an unpaid grade-eleven shift, is essential.

## 2. Where the true squares and mask products can escape

**No mask overlap and \(u(w^2)=0\).** All three true squares above are in \(B_{10}\), by localization of \(u\) and the intersection. The two comparisons give \(w^2=u_2+wP\), \(\deg P\le4\). On the masks both \(w\) and \(w^2\) vanish, so \(u_2=0\). Thus \(w=P(c)\) on actual head support. The terminal equation gives \(G+SP=0\) on at least eight labels, so this is a polynomial identity of degree at most seven. In particular \(P\) is a quartic divisor of \(G\).

The true contrast \(R=P(c)-w-\sum_i P(t_i)H_i\), where \(t_i\) are the two mask clocks, is literal clean data. It has grade five, but \(C^jR\) costs at most \(4+j\) for \(j\ge1\) since \(Cw\in F_5\). Its only possible support labels are the four Lobatto sites with \(P\ne0\); paid scalar moments against the four support cardinals show every such clean class exists and its ordinary pool is exactly \(\beta_r\). Each clean class indicator is genuinely \(E_8\) by isolating it with a degree-three factor on \(R\). It is single-clock and so annihilates all of \(M_7^0\): it kills \(u,q\) as an \(E_8\) vector and hence kills every clock shift on that one label. Thus each indicator is actually in \(E_6+\mathbb R e_s\subset E_7\), with the exact Lobatto scalar cardinal model by the anchored paid Gram argument. This is valid even if one clean class is duplicated at \(\rho\). The [clean-class gate](../dirk14-m5-clean-class-zero-forward-core/README.md), §1, now applies with these paid grades: three proper support labels use the 120 cardinal determinants; two proper and both endpoints use the 30 six-read determinants. In the latter case \(CR,C(C-a)R\) cost at most five and six, respectively, and the cubic inputs cost at most seven with all pairwise differences costing at most six, which are exactly the grades required for the old diagonal refunds and common scalar leak. This case is impossible.

**A genuine mask overlap.** Let \(H\) be the mask at \(\rho\) with \(Hw\ne0\). The facts \(u(1)=u(H)=u(w)=0\) and \(u(Hw)\ne0\) imply that the mask and its complement each have at least two physical rows with unequal \(w\) values. Their local full trace has rank three, so with deficit one there are exactly two rows in each part. The mask does not contain the literal endpoints. At its two rows the terminal equation forces \(S(\rho)=0\) by subtraction, since \(u_s\) is constant there. On each complementary row it then gives \(e_s=G(\rho)\). This cannot include the terminal (there are two complementary rows), and \(\rho\ne1\) since \(G(1)=1\). The masks' nonzero clock gives \(\rho\ne0\). Thus \(G(\rho)=0\), and \(\rho\) is an interior root of \(D\). The two mask \(w\) values are opposite and nonzero by \(w\perp H\). Both actual \(d\) and \(b\) vanish on that mask: \(d\) kills the true \(H,Hw\), whose two independent mask readings force \(d|_H=0\); \(bH\in U_r\) by the [actual weighted local cap](../dirk14-m5-one-reverse-two-forward-visible-escaping/README.md), §1, but \(u\) has a nonzero restriction to the complement, so \(bH=0\). The other mask also has literal zero ordinary and \(q\) weights (it is an off-\(\rho\) singleton, and \(q\) kills it).

**No mask overlap but \(u(w^2)\ne0\).** At \(\rho\) on the unmasked part there must be at least three distinct \(w\) values, since otherwise \(w^2\) would be affine in \(w\) there and that part of \(u\) kills \(1,w\); any mask contributes zero to \(w^2\). The one local deficit now gives exactly three unmasked rows with distinct values, all of the dependence is on those three and a possible mask there is a singleton. In particular both masks have \(b=q=0\) pointwise (\(bH\in U_r\), \(q(H)=0\)). At \(\rho\) the terminal relation on unmasked rows forces \(S(\rho)=G(\rho)=0\) and excludes \(1\), by comparing unequal values on at least two nonterminal rows, as above. Here \(\rho=0\) is possible initially.

In both escape cases let \(Z=(C-\rho)w^2\). The true \(Z,CZ\) are endpoint-zero \(F_{10}\), annihilate \(u\), and so belong to \(B_{10}\). The first comparison gives \(Z=\lambda I J_5(c)+u_2+w T_5(c)\), \(\deg T_5\le5\). At the unequal unmasked \(\rho\) rows, \(Z=0\), so \(T_5(\rho)=0\) and \(\lambda I(\rho)J_5(\rho)=0\). If \(\rho\ne0\), then \(\lambda=0\) by \(D(\rho)=0\), \(\gcd(D,J_5)=1\), and \(\rho\ne1\). If \(\rho=0\), there is no mask overlap and \(S=xS_2\). Here \(S_2\ne0\) since \(S=0\) would force \(G\) to vanish on all at least eight head labels. The actual terminal relation multiplied by \(w\) gives \(Z S_2(c)=-wG(c)\), because both masks have zero \(w\) and the literal terminal value of \(w\) is zero. Compare in \(B_{11}\): the left head cap is \(5+2=7\) and the right is seven. Reducing the scalar \(\lambda I J_5 S_2\) by \((x-1)G\) adds head degree at most five, so scalar uniqueness forces \(D\mid\lambda J_5 S_2\); thus \(\lambda=0\) here too.

Write \(T_5=(x-\rho)P\), \(\deg P\le4\). The core term \(u_2\) vanishes on the other mask since \(w=0\) there; it also vanishes on a mask at \(\rho\) since \(Z=0,T_5(\rho)=0\). It follows that \(w=P(c)\) at every head off \(\rho\). Consequently \(G+SP=0\) at those at least seven head labels and at \(\rho\) as \(G(\rho)=S(\rho)=0\). This is an identity; \(P\mid G\) is quartic and \(P(\rho)\ne0\) by simplicity of \(G\).

## 3. The actual clean donor and its signed reverse row

Normalize \(P\) to be monic by rescaling \(w\) (and the matching head coefficients in all bands), and put \(Q=(x-\rho)P\). The genuine grade-five contrast
\[
 \Theta=Q(c)-(C-\rho)w-\sum_{t_i\ne\rho}Q(t_i)H_i
\]
is clean; it is zero on all of \(\rho\) and has literal model \(Q\). Its supported clean classes have exactly the fixed \(\beta\) pools, and \(q\) annihilates them separately, by localizing (or using the genuine \(C^j\Theta\), \(j\le2\)). Outside \(\rho\) each such class is a singleton by the full local trace. If \(Q(0)=0\), they occur at exactly two proper clocks and the true terminal, by the paid scalar moments. For the first such proper row of clock \(r\), the actual grade-seven commutator \(K_A\Theta=(CA-AC-A^2)\Theta\) is pure with zero at that clean row; it refunds its diagonal. Then \(A(C\Theta)\) is actual grade seven with scalar value \(J[xQ](r)\) at that row, but is numerically zero there by causality. Here \(Jf(x)=\int_0^x f\). This is excluded by the [720 fixed divisor contacts](../dirk14-m4-invariant-fourth-corefree-active-zero/replay.py). Thus \(Q(0)\ne0\), \(\rho\ne0\), \(P\mid D\), and \(\rho,a\) are the omitted distinct interior roots. The contrast has precisely three physical clean support rows \(0,a,1\) with weights \(\beta_0,\beta_a,\beta_1\), \(q=0\) there.

Put
\[
 T=J[xQ],\qquad V=J_1[(1-x)Q],\quad J_1 f(x)=\int_x^1 f,\qquad
 H_8=L_6+L_7.
\]
The actual \(Y=A(C\Theta)\) is the column at \(i_a\) multiplied by \(a Q(a)\), since the literal terminal column is zero. It has true scalar model \(T\) and numerical representation \(T(c)+u_N+w N_3(c)\) with \(\deg N_3\le3\). Its values at every proper clean row are \(T(r)\ne0\) by the fixed divisor contacts, so all other proper clean rows are strictly later than \(i_a\) and \(A_{i_a i_a}\ne0\). The actual commutator \(K_A(C\Theta)\) is grade eight with scalar leakage proportional to \(H_8\). At \(i_a\) its value is \(-A_{i_a i_a}^2 aQ(a)\ne0\); thus its leak coefficient is nonzero. After dividing by it its representation is \(H_8(c)+u_M+w M_4(c)\), \(\deg M_4\le4\). Both arrays vanish before the actual row \(i_a\).

The actual signed reverse row
\[
 R=(b(1-c)\Theta)^{\mathsf T} A=b^{\mathsf T}V(c)+\lambda u^{\mathsf T}+q^{\mathsf T}R_4(c),
 \qquad \deg R_4\le4
\]
is a nonzero multiple of the row at \(i_a\): the physical origin row is zero, and the terminal weight factor \(1-c\) is zero. The residual is in \(M_7^0=U_r+q\mathcal P_4\) by true integration by parts: pair with an actual \(E_6\) vector, use the weighted product of grades \(6+7\), then use the scalar model \(V\) of degree seven; the terminal entry is zero by \(Ae_s=0\) and \(V(1)=0\). In particular \(R\) vanishes strictly after \(i_a\). The sign of an ordinary weight at \(\rho\) was not changed in forming this row.

## 4. The exact pooled head count and signed Lobatto difference

Let \(H_*\) be the monic hull of the \(m\) distinct head labels, including \(\rho\); let \(P_T\mid P\) be the monic hull of the roots of \(P\) at actual clean rows, and \(P_U=P/P_T\). No off-\(\rho\) head shares a root of \(P\); off \(\rho\) there is exactly one physical head per active label, because it equals \(P(c)\ne0\) there and the full local trace has no deficit. A clean proper row is also unique off \(\rho\), and other masks are singletons there. In the mask-overlap case physical width is \((m-1)+\deg P_T+3+1+4\) (off-pole heads, present \(P\)-clean, the three support clean, other mask, the four pole rows). In the square-only escape it is \((m-1)+\deg P_T+3+2+3\) (two masks and three unmasked pole rows; a mask may be at \(\rho\)). Thus in both cases \(m+\deg P_T=12\). The \(q\) pools can live only there, since \(q\) vanishes on the \(0,a,1\) clean rows and the other masks, and the mask overlap has zero \(q\)-pool. The assumed nonzero pooling and paid scalar moments through ten force all twelve pools live and
\[
 q_{\mathrm{pool}}(t)=\kappa/(P_T H_*)'(t),\qquad \kappa\ne0.
\]
In particular \(g=q_{\mathrm{pool}}(\rho)\ne0\). The \(qw\) moments through six and \(q\) scalar moments through ten give
\[
 (qw)_{\rho}=P(\rho)g .
\]
Indeed all label masses of \(qw-P(c)q\) vanish off \(\rho\) (the clean \(0,a,1\) have \(q=0\), and the other clean sites are roots of \(P\)); the total true read vanishes. This step does not assume any individual \(q\) sign or any clean row at \(\rho\).

From the true grade-five reads \(bw,bCw\in M_5=U_r+q\mathcal P_2\), compare the head polynomial coefficients on distinct \(q\)-labels to get \(bw=\mu u+q B\), \(\deg B\le1\). At each \(P_T\) root its singleton clean \(q\) is nonzero, so \(B=0\) there. Write \(B=P_T B_0\), and take \(B_0=0\) when \(B=0\). Its degree is \(\le m-11\), with a negative bound meaning zero. The actual scalar ordinary difference from the fixed Lobatto rule is
\[
 b_{\mathrm{pool}}(t)-\beta(t)=\kappa B_0(t)/(P H_*)'(t)
 \quad(t\in\operatorname{roots}(P H_*)).
\]
To prove it, observe that off \(\rho\) at a head its physical ordinary weight is \(Bq/P\), and the fixed clean \(0,a,1\) have exactly their Lobatto weights even if a head is there too. The proposed difference has zero moments through degree 13 since \(\deg B_0+13\le m+2=\deg(P H_*)-2\). The actual difference does too. Any remaining discrepancy is supported at the at most five roots of \(P\) and \(\rho\), and hence zero by Vandermonde. This proves in particular
\[
 b_\rho=\beta_\rho+(B(\rho)/P(\rho))g,\qquad
 (bw)_\rho=B(\rho)g.
\]
The latter follows also by summing the paid \(bw\) decomposition, since \(u(1)=0\) at \(\rho\).

## 5. Both physical escape shapes give the same five fixed contacts

Let \(\Omega\) be the monic hull of the distinct off-\(\rho\) head labels strictly before \(i_a\), \(j=\deg\Omega\), and \(\Lambda_h\) the hull of the remaining off-\(\rho\) head labels. Thus \(H_*=(x-\rho)\Omega\Lambda_h\). The two actual forward arrays give
\[
 N=T+P N_3=\Omega A_*,\qquad M=H_8+P M_4=\Omega C_*,
 \qquad \deg N\le7,\quad \deg M\le8 .
\]
There is no mask overlap off \(\rho\); the earlier rows at these head labels really have both primitive arrays zero. The reverse row on later off-pole heads gives
\[
 \Gamma=B_0 V+P_U R_4=\Lambda_h B_*,\qquad
 \deg\Gamma\le m-4,\quad \deg B_*\le j-3.
\]
This follows from the actual zero \(b_i V(c_i)+q_iR_4(c_i)=0\) there, and \(b_i=B(c_i)q_i/P(c_i)\) with live \(q_i\). At any root \(r\) of \(P\) we have \(N(r)=T(r),\ M(r)=H_8(r)\) and
\[
 \Gamma(r)=-\beta_r P'(r)H_*(r)V(r)/\kappa .
\]
If the \(P\)-clean row is missing, this is the signed difference formula with difference \(-\beta_r\); if present, the actual reverse equation at that later proper clean row subtracts its literal \(b_r\) from the difference. No ordinary \(b_r\) is replaced by an unjustified positive weight.

At \(\rho\) put \(p=P(\rho)\). In the **mask-overlap case when both mask rows are early**, both forward arrays vanish on their unequal \(w\)'s; the mask core terms are constant on the two rows, so both head multipliers \(N_3(\rho),M_4(\rho)\) vanish. Thus \(N(\rho)=T(\rho)\), \(M(\rho)=H_8(\rho)\). The true \(Y\) on each unmasked pole row is \(T(\rho)\ne0\), so both are late and both reverse entries vanish. On summing them, the \(u\) term cancels; this complement has the entire ordinary pool and entire \(q\) pool because the mask's two pools are zero. Hence \(g\Gamma(\rho)=-P_U(\rho)\beta_\rho V(\rho)\).

In the **mask-overlap case with a late mask row**, that row has nonzero \(u_i\) and \(b_i=d_i=0\), while \(q_i=-\gamma u_i\) by visibility. On both mask rows the true reverse residual is therefore \((\lambda-\gamma R_4(\rho))u_i\). Its actual zero at the late row forces it zero on both mask rows. Thus only the two unmasked distinct \(w\)-states can contribute to the actual pole reverse row, and at most one of them is early (otherwise the true forward primitive forces \(T(\rho)=0\)). This agrees with the next calculation, with no assumption that the later physical member of a mask preceded the donor.

In the **square escape without mask overlap**, there are three distinct unmasked \(w\) readings at \(\rho\) and again at most one is early by the true forward primitive. Any mask row at \(\rho\) has actual \(b_i=q_i=u_i=0\), so its reverse entry is zero regardless of when it appears. In this case and in the preceding late-mask case, the actual reverse row paired locally with \(w-p\) gives
\[
 \sum_{c_i=\rho}(w_i-p)R_i
 =V(\rho)[(bw)_\rho-p b_\rho]+R_4(\rho)[(qw)_\rho-pg]
 =-p\beta_\rho V(\rho)\ne0 .
\]
Here \(u\) kills both local \(1,w\), and \(V(\rho)\ne0\) by the fixed divisor contact reflected across \(x=1/2\). Thus one unmasked pole row is early, say with amplitude \(\xi\); all other reverse entries at the pole vanish. Its actual forward zero forces \(\xi\ne0\) and
\[
 N(\rho)=T(\rho)(1-p/\xi),\qquad
 M(\rho)=H_8(\rho)(1-p/\xi).
\]
Also the total pole reverse sum is \(\beta_\rho V(\rho)+g\Gamma(\rho)/P_U(\rho)\), by the signed mass difference. Substituting in the displayed pairing yields
\[
  (\xi-p)\,g\Gamma(\rho)=-\xi P_U(\rho)\beta_\rho V(\rho).
\]
Thus in **both** shapes the pole reads are
\[
 M(\rho)T(\rho)=N(\rho)H_8(\rho),\qquad
 gN(\rho)\Gamma(\rho)=-P_U(\rho)\beta_\rho V(\rho)T(\rho).
\]
These equations used all physical signed rows before summing; the actual readings need not be at any clean pole stage.

At all five roots \(r\) of \(Q\), the resulting exact polynomial contacts are
\[
 C_*(r)T(r)=A_*(r)H_8(r),\qquad
 \kappa A_*(r)B_*(r)=-\beta_r Q'(r)V(r)T(r).
\]
At \(\rho\) use \(g=\kappa/(P_T(\rho)\Omega(\rho)\Lambda_h(\rho))\); at the four other roots use \(H_*(r)=(r-\rho)\Omega(r)\Lambda_h(r)\). The second contact uniquely gives the same exact quartic \(\kappa A_*B_*=F_a\) as in the [core-free two-cut calculation](../dirk14-m5-corefree-complete/README.md), §§2–3: the product degree is at most four, and the five target values are nonzero.

For clarity the final two-cut dispatch still pays in this physical chart. For every \(\deg U_0\le4\) with \(U_0(0)=0\) and \(U_0|_{\operatorname{roots}\Omega}=\nu P\), the genuine grade-five test \((C-\rho)(U_0(c)-\nu w)\), cleared on the other mask(s), is zero strictly before \(i_a\). In particular it kills the entire real pole and every earlier head, including a possible active zero. Its grade-seven commutator, then its primitive and the primitive of its first clock shift, give \(U_0(a)=J[(x-\rho)U_0](a)=J[x(x-\rho)U_0](a)=0\): the pivot diagonal is the actual nonzero one already proved. The same hull and signed Gram argument gives \(j\ge4\), exactly as in §3 of the linked proof. The five first contacts and fixed determinant give \(j\le5\). At \(j=5\) the fixed quadratic-factor resultant excludes the contact. At \(j=4\) a linear factor \(x-u\) of \(F_a\) would make \(\Omega=\mu K_u+\nu'P\) with \(K_u\) from the four unexceptional contacts. Apply the true anchored test to \(K_u-K_u(0)P/P(0)\). The resulting linear constraint \(P(0)K_u(a)-P(a)K_u(0)=0\) is incompatible with \(F_a(u)=0\) by the split-prime linear resultant. Both exits are the same fixed arithmetic as in that packet; no moving unknown stage is reduced modulo a prime.

Together with the silent square gate, this excludes the whole stated **visible** \(d\), invariant-\(F_4\) branch. It makes no assertion about invisible \(d\), at which the actual \(E_{10}\)-to-\(B_{10}\) refund would not be justified.

## Replay

Run `bash replay.sh`, `lean -j1 PoleContact.lean`, and `sha256sum -c SHA256SUMS`. The scalar replay independently checks the two new denominator-free pole contacts and the shift identities, and runs the earlier exact Jacobi, cardinal and two-cut receipts. The Lean file proves only the displayed scalar algebra (the geometric, chronological and grade arguments above are mathematical).
