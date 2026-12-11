# Complete cyclic exclusion at full-twelfth rank (12,14,18)

**Theorem.** No original real ordinary lower triangular twenty-stage Runge–Kutta tableau of order fourteen has full \(E_{12}\), \((e_6,e_7,e_{11})=(12,14,18)\), and a cyclic two-dimensional reverse annihilator \(M_2\). The local-line arrangement is not included. In the cyclic case this replaces any fixed-Gauss-only refunded fifth test with one common low-grade argument.

## 1. A quintic fourth trace spends an additional signed moment

Use \(M_j=\operatorname{Ann}E_{13-j}\) and the genuine grades and actual cyclic generator \(\eta\) from the [physical support reduction](../dirk14-width-twenty-full-twelfth-low-eighteen-support-reduction/README.md). In particular \(M_2=\eta\mathcal P_1\), \(M_6=\eta\mathcal P_5\), and the subspace of \(M_7\) supported on the physical \(\eta\) rows is \(\eta\mathcal P_6\) of rank seven. Write \(\mu_j=\sum_i\eta_i c_i^j\) for the actual signed moments. We use the [live-pool and scalar-fifth reduction](../dirk14-width-twenty-full-twelfth-low-eighteen-live-and-scalar-fifth/README.md): the pools are not all zero, \(f_5\) is either three or four, and the real cyclic \(E_5\) trace on \(\eta\) is exactly \(\mathcal P_6\). The last fact comes from the exclusion of \(\mathcal P_5\) for \(f_5=3\), and for \(f_5=4\) from \(E_6=E_5+CE_5\) with sixth trace \(\mathcal P_7\). In either case \(E_6|_\eta\) contains \(\mathcal P_7\).

Testing the genuine \(\eta\mathcal P_6\subset M_7\) against that seventh-degree polynomial trace gives \(\mu_j=0\) for \(0\le j\le13\). Every grade-four trace is a polynomial of degree at most five: \(\eta\odot E_4\subset M_6\) since \(\eta\) kills \(E_{11}\) and \(E_4 E_7\subset E_{11}\). If a genuine \(h\in F_4\) has a quintic profile \(H\) on \(\eta\), test \(C\eta\in M_2\) against the genuine grade-eleven column \(C^3(h\odot h)\). The resulting degree-fourteen polynomial \(x^4H(x)^2\) has nonzero leading coefficient. Its lower moments are already zero, so \(\mu_{14}=0\).

For \(f_5=3\), \(F_5=F_4+CF_4\) from the true unit steps, so its sixth-degree trace forces such a quintic \(F_4\) profile. Since the pools are live, the fourteen-plus-one moment equations force at least sixteen distinct nonzero pools by Vandermonde. The earlier physical bound is sixteen \(\eta\)-active rows, so there are exactly sixteen singleton active rows. The exact trace dimension of \(E_6|_\eta\) is sixteen minus seven. It equals \(\mathcal P_8\), since every degree-at-most-eight polynomial kills \(\eta\mathcal P_6\) by the earned moments through fourteen. Take a genuine \(w\in E_6\) whose actual trace is \(x^8\). Pair \(C\eta\in M_2\) with \(C(h\odot w)\in E_{11}\). The polynomial \(x^{10}H(x)\) has degree fifteen with nonzero leading coefficient. Thus \(\mu_{15}=0\), impossible on sixteen singleton nonzero entries. This excludes all cyclic \(f_5=3\).

For \(f_5=4\), there are just fifteen distinct singleton \(\eta\)-rows. Thus a quintic \(F_4\) profile would already contradict their nonzero weights, and all fourth traces have degree at most four. The only remaining weighted-clean cases from the previous census are:
* two Gauss cleans and a joint-zero literal first row, or
* three non-Gauss cleans and no joint-zero literal first row.

In both cases the full genuine \(F_5\) profile is \(g\mathcal P_1\), where \(g\) is quintic. For the Gauss pair it is \(L_7\) divided by their hull; for the non-Gauss triple it is \(M=L_6-(\lambda x-1)L_7\) divided by their hull. Here \(\lambda\ne0\), since otherwise this entire latter profile family would have degree at most five, contrary to \(E_5|_\eta=\mathcal P_6\). The intersection of \(g\mathcal P_1\) with \(\mathcal P_4\) is zero. Thus \(F_4=K_0\), the two genuine nonfirst joint-zero axes, by the rank lower bound \(f_4\ge2\). This automatically refunds the degree-four principal reduction in both clean cases.

## 2. The two allocations give the same lower triangular array laws

Choose a genuine \(h\in F_5\) with profile \(g\), cleared on \(K_0\); its true \(Ch\) is also in \(F_5\) by the actual \(xg\) lift. The genuine flags are \(F_5=K_0+h\mathcal P_1,\ F_6=K_0+h\mathcal P_2,\ F_7=K_0+h\mathcal P_3\). Let \(T\) be the principal array on deleting \(K_0\). It is lower triangular in the retained physical order and keeps the literal first zero row at clock zero, with head zero. This is a linear reduction, not an asserted smaller RK tableau. For \(Jp(x)=\int_0^x p(y)\,dy\) its exact laws are
\[
 \begin{array}{ll}
 Tp-Jp\in h\mathcal P_1 & (p(0)=0,\ \deg p\le4),\\
 Tp-Jp\in h\mathcal P_2 & (p(0)=0,\ \deg p\le5),\\
 Tp-Jp\in h\mathcal P_3 & (p(0)=0,\ \deg p\le6),\\
 Th,T(Ch)\in h\mathcal P_2,\qquad T(C^2h)\in h\mathcal P_3 .&
 \end{array}\tag{1}
\]
Indeed, the actual scalar omissions are in \(K_0=F_4\) and their advances in \(F_5\); the marked input omissions are zero. All clocks and vectors below are retained numerical ones.

Every clock has at most two retained rows, because the \(\eta\)-clocks are singleton and the weighted clean clocks are distinct. At a proper repeat, one row is its actual weighted clean, with head zero, and its \(\eta\) peer has nonzero head \(g(c_i)\). For the two Gauss cleans this follows from simple roots; for the non-Gauss case the degree-six profile amplitudes fill the plane \(\sum_i b_iP(c_i)L_7(c_i)=0\). All three coefficients are nonzero, so an individual clean coordinate cannot vanish on the plane. Since the profiles are \(g\mathcal P_1\), \(g\) is nonzero at each clean. The sole possible extra numerical origin has nonzero head: if the literal first row is dirty there is no extra origin; if it is a weighted clean the same argument applies; in the Gauss first-ghost case \(g(0)\ne0\). There are at least five distinct nonzero retained proper clocks by the fifteen \(\eta\) labels.

## 3. Elementary obstruction through the fifth debut

We prove that the array in §2 cannot exist, without using the actual formulas or signs of any proper head. Let \(t_1,t_2,\ldots\) be the first distinct nonzero clocks in physical order, and \(V_j\) their first-\(j\) monic hull. The two input polynomials \(xV_2\mathcal P_1\) vanish throughout the strict prefix of the third debut. Their two primitive values at \(t_1,t_2\) are independent by the three-double-root bound in degree at most five. A completed repeat in this prefix would force the affine discrepancy in (1) to vanish at its clock, a rank-one bound, so there is no repeat before third. Likewise the three-dimensional family \(xV_3\mathcal P_2\) gives three independent primitive values before fourth by four double roots in degree at most seven. Thus all first three proper heads are live, and at most one completed repeat occurs before fourth (two distinct roots would reduce the cubic discrepancy rank to two).

The true numerical commutator \(K=CT-TC-T^2\) takes scalar zero-constant polynomials of degrees at most four into \(h\mathcal P_2\), and degrees at most five into \(h\mathcal P_3\). This follows directly from (1), applying \(T\) to the paid marked parts and using \(xJp-J(xp)=J^2p\). For \(p=xV_3\), causality gives zero on the first three live proper witnesses, hence \(Kp=0\) identically. At the first nonzero pivot \(d=t_4\) this forces the fourth diagonal zero.

If the fourth head is dead and no extra numerical origin precedes it, its three marked laws force the taps from all three earlier live proper rows to vanish (Vandermonde on their clocks). The only earlier nonzero scalar read could be one dead proper copy at \(r\). With its diagonal already zero, the fourth cannot integrate \(x\) exactly if there is no such read. If there is one, it cannot integrate \(x(x-r)^2\) exactly, whose primitive at \(d\ne0\) is \(d^2\int_0^1 y(dy-r)^2\,dy>0\), while its numerical input on every available tap is zero. Consequently a dead fourth requires an extra live origin strictly before it.

For \(xV_4\), the cubic commutator vanishes on four distinct live witnesses strictly before the fifth: the first four proper rows if the fourth is live, and otherwise the first three plus the extra live origin. It is therefore identically zero. The fifth proper debut \(e=t_5\) is explicit by the actual first nonzero pivot. This argument permits all completed repeats before fifth.

**The fourth is live and there is no proper repeat before fifth.** Let \(b\) count the distinct completed repeat clocks strictly before fifth, including zero if present. Take \(P\in x\mathcal P_5,\ Q\in\mathcal P_2\), match \(P=hQ\) at the first four proper witnesses, and require \(Q\) to vanish at these \(b\) repeat labels. The pair space has dimension at least \(5-\min(3,b)\), and projects injectively to \(P\) by the first three live heads. The numerical input \(P-hQ\) is zero on the entire strict fifth prefix, with zero image through fifth by its explicit diagonal. The actual primitive values of \(JP\) on the five proper witnesses lie in the cubic head evaluations, with the multiplier zero at every completed repeat by its unequal heads. This image has rank at most \(\max(0,4-b)\). Thus a nonzero primitive kernel member exists; necessarily \(JP=\lambda x^2V_5\), \(\lambda\ne0\), by its five proper roots, double zero and degree at most seven. The differentiated value \(P(r)\) at every proper witness is nonzero. A proper repeat would instead give \(P(r)=h_r Q(r)=0\) there, and a dead fourth would also give \(P(d)=0\). Both are impossible.

**If there is no interposed origin after fourth with nonzero fourth tap, the fifth is already impossible.** There is now at most one extra row before fifth, necessarily a numerical origin. Suppose it is absent, occurs before fourth, or follows fourth with zero tap from the fourth. For \(p=xV_3\) all its numerical images strictly before fifth are zero: before fourth it vanishes, the fourth is explicit, and the only possible later origin does not read it. The zero \(Kp\) at fifth then forces its fourth tap to be zero, since \(T_{55}=0\) and \(e\ne d\). Use \(P\in x\mathcal P_5,\ Q\in\mathcal P_2\) matched only at the first three proper donors, with \(Q(0)=0\) if an extra origin exists. The input can be nonzero at the fourth, but its image through fifth is zero by the established taps and diagonals. With no extra origin the domain has dimension at least six and the cubic primitive image rank at most four; with an extra origin the domain has dimension at least five and the image rank at most three, because the extra live head forces the multiplier's root at zero. In both cases the kernel has dimension at least two, although \(JP\) must be a multiple of \(x^2V_5\). Contradiction.

**The sole possible origin interposition with nonzero fourth tap is also impossible.** Let its head be \(h_0\ne0\), fourth tap \(\tau\ne0\), and let \(L,M\) be the actual fifth taps from the fourth and the extra origin, respectively. The zero commutator of \(p=xV_3\) at the origin gives \((-d-\delta_0)\tau p(d)=0\), so its diagonal is \(-d\). The same commutator at fifth gives \((e-d)L=\tau M\).

Use the six-dimensional matched space of \(P\in x\mathcal P_5,\ Q\in\mathcal P_2\) agreeing at the first three proper donors. Its primitive kernel on the first four witnesses contains all \(JP=x^2V_4B\), \(B\in\mathcal P_1\): the kernel dimension is at least two, the displayed space is the degree-bound upper bound, and the \(P\)-projection is injective. The numerical images through fourth are zero by matching and the explicit fourth. For these kernel members, their cubic discrepancy multiplier is identically zero by the four live heads. Put \(u=P(d)-h(d)Q(d)\), \(v=-h_0Q(0)\). At the extra origin its output \(\tau u-dv\) must be zero since \(JP(0)=0\). At the fifth it follows that
\[
 JP(e)=Lu+Mv=-eLh_0Q(0)/\tau .
\]
For \(B=1\) the left side is nonzero, so \(L\ne0\). For \(B=x-e\) it gives \(Q(0)=0\), hence \(u=0\). At all four proper donors this quadratic then satisfies the differentiated matching
\(Q(t_i)=t_i^2V_4'(t_i)(t_i-e)/h_i\).
Its leading divided difference is zero, giving \(\sum_i t_i^2(t_i-e)/h_i=0\). Interpolating \(Q(0)=0\) on the first three, with \(V_4=(x-d)V_3\), also gives \(\sum_i t_i(t_i-d)(t_i-e)/h_i=0\), including the zero fourth term. Together these give \(\sum_i t_i(t_i-e)/h_i=0\).

One additional exact moment comes from the uninterrupted fourth. Use \(P\in x\mathcal P_4,\ Q\in\mathcal P_1\) matched on the first three donors. This space has dimension at least four, its image through fourth is zero, and the primitive image on four donors has rank at most three by (1). A nonzero kernel must have \(JP\) proportional to \(x^2V_4\). The leading divided difference of its affine compensator on the first three donors gives \(\sum_i t_i^2(t_i-d)/h_i=0\). Since \(d\ne e\), the three equations force \(\sum_i t_i/h_i=\sum_i t_i^2/h_i=\sum_i t_i^3/h_i=0\). Hence \(t_i/h_i=\gamma/V_4'(t_i)\) with \(\gamma\ne0\), by the four-node barycentric nullspace. For every \(B\in\mathcal P_1\) above, the differentiated first-three matching now gives \(Q(t_i)=\gamma t_iB(t_i)\). Its quadratic interpolant is \(Q=\gamma x B\), so \(Q(0)=0\). This contradicts the fifth identity for \(B=1\).

Both clean allocations satisfy (1) and all the proved repeat premises, so this completes the cyclic rank window.

## Replay

Both modes check the finite ranks, degree budgets and exact supported parent manifests. The new chronological exclusion uses only real positivity, triangularity and elementary linear algebra; no finite parameter search, whole-tableau Lean certificate or unrestricted stage lower change is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
