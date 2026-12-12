# The strict regular cyclic fourth double cannot have a four-dimensional fifth space

**Exact theorem.** There is no real ordinary lower triangular twenty-stage Runge–Kutta tableau of order fourteen with actual ranks
\[
(e_6,\ldots,e_{12})=(12,14,15,16,18,19,20),\qquad
\dim U=0,\qquad f_5=4
\]
in which the original affine reverse coefficient \(m\) is nonzero at every actual raw in \(R=\operatorname{supp}\xi\). Here grade is rooted size minus one, \(M_j=\operatorname{Ann}E_{13-j}\), \(U\) is the maximal clock-invariant part of \(M_4\), and \(\xi\) and \(m\) are the original cyclic strip generator and \(M_2\) coefficient. This excludes the regular branch, not an actual pole or the fifth-three branch. No terminal normalization is assumed.

## 1. Original supports, quotient budgets and clean profiles

The [rank-zero ingress](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-equal-support-and-strict-pole-ingress/README.md) forces strict extension of the physical support at \(M_7\). It gives \(M_4=\xi\mathcal P_3(C)\), \(M_5=\xi\mathcal P_4(C)\), \(M_6=\xi\mathcal P_5(C)\) and identifies \(B_*=\xi\mathcal P_6(C)\) as the exact subspace of \(M_7\) supported on \(R\). The true \(M_2\) generator is \(q=\xi m(C)\). Ordinary moments are exact through degree thirteen; signed \(\xi\)-moments vanish through degree twelve. The same ingress gives original \(C(2)\), genuine literal first zero, \(D_1=0\), the reflected primitive grades, \(f_6=5,f_7=6\), and the true forward unit steps \(F_6=F_5+CF_5,\ F_7=F_6+CF_6\) here.

The [protected quartic trace](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-regular-protected-quartic-trace/README.md) gives exactly fifteen distinct singleton raws in \(R\); in particular there are five exterior rows. It also gives \(E_4|_R=\mathcal P_4(c)|_R\) by a square using only the true \(M_4\) grade, not bare \(\xi\) at grade ten. This is the extra rank and value-trace data used in [the older regular argument, §4](../dirk14-width-twenty-low-nineteen-last-double-cyclic-regular-complete/README.md#4-strict-support-extension-a-four-dimensional-fifth-and-no-active-pole); its older cyclic \(M_3\) or different \(e_{10}\) are not assumed here.

Each exterior axis belongs to \(E_7\) by \(M_6\). The same genuine exterior proof in [the scalar-sixth packet, §1](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-strict-scalar-sixth-complete/README.md#1-pay-the-exact-exterior-ranks-and-scalar-amplitude-saturation) applies to these five axes: a weighted exterior, called a clean, has \(F_6=F_7=0\) on its row by the \(6+7=13\) pairing and clock step. Cleans have distinct clocks and a zero-clock clean must be the literal first. An unweighted exterior axis other than the literal first is genuinely pure in \(F_6\): its scalar \(E_7\) model is orthogonal to \(\mathcal P_6\), hence a multiple of \(L_7\), and zero at the literal first; the resulting pure axis is clock-invariant and thus in \(F_6\). Write \(K_0\) for their span. The same forward cap \(\dim Z\le2\) on the maximal invariant subspace of \(F_6\) applies independently of any scalar-sixth hypothesis. In particular \(k_0=\dim K_0\le2\). If \(n_c\) is the number of cleans and \(\ell=1\) when the literal first is an unweighted exterior (otherwise \(\ell=0\)), then
\[
k_0+n_c+\ell=5,\qquad n_c+\ell\ge3.
\]

For \(f\in F_5\), define its numerator \(P\) by \(q\odot f=\xi P(C)\), with \(\deg P\le6\) by \(5+6=11\), strict support and the true \(B_*\). Its genuine ordinary mark is \(b\odot f=\xi T(C)\in M_5\), \(\deg T\le4\), by \(5+8=13\). The original contrast \(b\odot P(c)-\xi\odot m(c)\odot T(c)\) vanishes on \(R\), and on the exterior is nonzero only at a clean, with amplitude \(\alpha_i=b_iP(c_i)\). Thus
\[
 \int_0^1 P(x)p(x)\,dx=\sum_{i\ {\rm clean}}\alpha_i p(c_i),
 \qquad \deg p\le7.
\tag{1}
\]
Ordinary cost is at most \(6+7=13\), signed cost \(1+4+7=12\). In particular no new assumption about the ordinary weights at \(R\) is used. If \(P=0\), actual \(m(c_i)\ne0\) on \(R\) gives \(f|_R=0\); its values also vanish at all cleans and the literal first, so the numerator kernel is contained in \(K_0\). Positive Gram on \(\mathcal P_6\) means the amplitude map and numerator map have the same kernel. Their rank is at least \(4-k_0=n_c+\ell-1\).

Use the [clean reciprocity formulas, §1](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#1-the-exact-profiles-available-at-the-weighted-clean-rows). They use only the actual \(E_7\) clean axis models \(b_iK_6(x,c_i)+\gamma_iL_7(x)\), actual \(F_7=0\) at the cleans, and the literal initial value, all as above. Here \(L_j(1)=1\) are shifted Legendre polynomials and \(K_6\) is the ordinary Gram kernel. Thus all cleans are Gauss or all non-Gauss. In the latter case \(L_6(a)/L_7(a)=\lambda a-1\) on the clean set (including its possible literal origin), and
\[
 M=L_6-(\lambda x-1)L_7=x(H-\lambda L_7),\qquad H=(L_6+L_7)/x .
\]
There is one nontrivial amplitude constraint \(\sum_i\alpha_iL_7(c_i)=0\), excluding a non-Gauss ghost. In the Gauss case with no ghost the literal first belongs to \(R\) and \(P(0)=0\), by actual first purity and the original \(q\)-profile. Every Gauss kernel \(L_7(x)/(x-c_i)\) is nonzero at zero, so this is one nontrivial amplitude constraint. In the Gauss case with a ghost there is no rank loss. All caps equal the already proved lower bound. Thus \(K_0\subset F_5\), the specified full amplitude spaces occur, and the following exact families occur on each subset \(J\) of \(j\) cleans with hull \(S_J\):
* Gauss: \((L_7/S_J)\mathcal P_{j-1}\), cut by \(P(0)=0\) without the ghost.
* Non-Gauss: \((M/S_J)\mathcal P_{j-2}\).

The families follow from the reproducing kernels and the saturated amplitudes in (1), with precisely the clean support in \(J\). No positivity of individual \(b_i\) is used.

## 2. The larger clean allocations

For a selected numerator lift \(P\), use the actual \(E_6\) input
\[
                      P(c)-m(C)f .
\]
Its whole \(R\) trace is zero; at actual cleans its value is \(P(c_i)\). Clear its \(K_0\) coordinates with the true pure axes, and if a literal ghost is present choose \(P(0)=0\). The resulting physical input is supported only on the selected cleans. At any preceding clean \(r\), its \(A\)-read is zero and equals \(JP(r)\), where \(J\) integrates from zero: the displayed input has scalar model \(P\), with pure correction in \(F_6\), so its primitive error is in \(F_7\) and zero there.

If at least three cleans are Gauss, use \(xL_7/[(x-a)(x-t)]\) at two later cleans \(a,t\) to invoke the exact 105-role endpoint of [the clean-profile gates, §§2–3](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates). If at least four are non-Gauss and \(\lambda=0\), there are at least three proper cleans, since the sole possible zero clean is literal first. Use \(xH/[(x-a)(x-t)]\) at the two later proper cleans to invoke the exact 60-role endpoint. If \(\lambda\ne0\) and the first proper clean \(r\) has three later proper cleans \(J\), the family \((M/S_J)\mathcal P_1\) is available in the genuine \(F_5\) numerator bank and gives the two primitive equations of the exact three-later endpoint. The old guards are actual proper distinct roots and \(H(r)=\lambda L_7(r)\ne0\), not the signs of the clocks.

The only remaining larger allocation has exactly four non-Gauss cleans in physical order \(0,r,a,t\), with the literal weighted origin and \(\lambda\ne0\). The genuine forward profile \(M/[(x-a)(x-t)]\) gives the older equation (3). For the independent reverse equation set \(G=M/[x(x-r)(x-a)(x-t)]\). All \(G\mathcal P_2\) occur in the fifth numerator bank. If \(\xi T_0(C)=b\odot f\) is the actual \(M_5\) mark for the lift of \(G\), the lift of \(x^2G\) agrees with \(C^2 f\) on \(R\) because we divide by \(m\) only at these actual nonpole rows. Its \(M_5\) mark is also degree at most four. Comparing \(x^2T_0\) to that polynomial at the fifteen distinct actual \(R\) clocks (candidate degree at most six) gives \(\deg T_0\le2\). For \(P=(x-t)G\) the actual weighted input is therefore
\[
 b\odot P(c)-\xi\odot (C-tI)m(C)T_0(c)\ \in\ b\odot P(c)+M_5 .
\]
Here the second term has true mark degree at most four; the scalar input has degree at most five. This input is zero on \(R\), and supported only at the three actual earlier cleans \(0,r,a\). Its reflected primitive error is in \(M_6\) and vanishes at \(t\). Causality of the actual transpose and nonzero \(b_t\) give \(\int_t^1Q_r(x)/(x-a)\,dx=0\), the independent old equation (4), since \(P=Q_r/[L_7(r)(x-a)]\) with \(L_7(r)\ne0\). The pinned endpoint eliminates these two exact equations. This step spends neither bare \(\xi\) killing \(E_{10}\) nor an \(E_{11}\) clock progression.

## 3. The two small allocations and seven principal laws

The only counts left are two Gauss cleans and the literal unweighted ghost, or three non-Gauss cleans without the ghost. In both \(k_0=2\). For \(f\in F_4\) use its true **value** trace \(P_4\in\mathcal P_4\) paid by the protected quartic trace, and \(b\odot f=\xi T_3(C)\) in the true \(M_4\). The contrast now gives (1) for \(P_4\) against degree at most nine (\(4+9\) ordinary and \(3+9\) signed). Let \(B\) be the hull of the actual cleans. For two cleans, test with \(B^2P_4\) of degree at most eight; \(\int B^2P_4^2=0\) yields \(P_4=0\). For three non-Gauss cleans, \(BP_4\) has degree at most seven and is orthogonal to \(\mathcal P_6\); if nonzero it is a multiple of \(L_7\), contradicting any non-Gauss clean root. Thus \(P_4=0\) for all \(F_4\). Whole-support zero trace and first and clean vanishing put \(F_4\) in \(K_0\); the actual \(f_4\ge2\) gives \(F_4=K_0\).

The full numerator profile bank is \(G\mathcal P_1\), where \(G=L_7/B\) for the Gauss pair and \(G=M/B\) for the non-Gauss triple. Choose the actual fifth head \(h\) lifting \(G\), cleared on \(K_0\). Then \(h_i=G(c_i)/m(c_i)\) on \(R\), and \(h=0\) on every exterior raw, using \(K_0\) clearing, true clean vanishing and the literal first zero. The actual lift of \(xG\), also cleared on \(K_0\), equals \(Ch\) on \(R\) and on every exterior raw. Hence
\[
 F_5=K_0+h\mathcal P_1,\qquad
 F_6=K_0+h\mathcal P_2,\qquad F_7=K_0+h\mathcal P_3,
\]
using the true clock exits. The profile polynomials have enough distinct active labels: \(G\ne0\) has degree at most five on fifteen distinct \(R\) clocks and \(m\ne0\) there.

Form the principal lower triangular array \(T\) deleting just the two physical \(K_0\) axes, keeping original clock values and order; this need not be a smaller tableau. Here are the seven required laws, on actual retained rows, with \(p\) a numerical polynomial with \(p(0)=0\):
1. The literal first row of \(T\) is zero, with clock zero and head zero.
2. \(Tp(c)-Jp(c)\in h\mathcal P_1\) if \(\deg p\le4\).
3. \(Tp(c)-Jp(c)\in h\mathcal P_2\) if \(\deg p\le5\).
4. \(Tp(c)-Jp(c)\in h\mathcal P_3\) if \(\deg p\le6\).
5. \(Th\in h\mathcal P_2\).
6. \(T(Ch)\in h\mathcal P_2\).
7. \(T(C^2h)\in h\mathcal P_3\).

For 2–4 the scalar omissions are in \(K_0=F_4\), their actual advances therefore in \(F_5\); subtracting them preserves the three respective genuine scalar primitive caps. For 5–7 there is no omitted marked coordinate, and the stated spaces follow from true membership \(h,Ch\in F_5,\ C^2h\in F_6\). No \(T\mathbf1=c\) assertion or order preservation by this array is needed.

Every retained proper clock occurs at most twice, as the dirty and clean clocks are each singleton sets. A proper repeat has a zero-head clean and a nonzero-head raw in \(R\). Indeed the full clean amplitude bank has a nonzero evaluation available at each clean, hence \(G\) cannot vanish there. For Gauss this follows also from the simple Gauss roots. For non-Gauss it follows because all three coefficients of the single amplitude constraint are nonzero and each \(b_i\ne0\). A clean at the zero of \(m\) cannot be repeated by any raw in \(R\). These arguments pay actual head inequality at each repeat but do not prescribe a clean clock equal to a dirty one. At zero, if the literal first is in \(R\) there is no other retained zero; a clean zero could only be literal first. If the literal first is a clean the other zero, if present, is nonzero-headed by that same amplitude-plane argument. If the literal first is a ghost, all cleans are proper Gauss and \(G(0)=L_7(0)/B(0)\ne0\), so any retained zero peer in \(R\) is nonzero-headed. There are at least fourteen distinct nonzero \(R\) labels and hence enough proper debuts.

The [coefficient-free principal-array obstruction, §§2–3](../dirk14-width-twenty-full-twelfth-low-eighteen-cyclic-complete/README.md#2-the-two-allocations-give-the-same-lower-triangular-array-laws) uses exactly the just paid laws, literal zero and head, unequal-head proper and zero repeats, and at least five proper debuts. It does not use a polynomial head formula, the old reverse rank tuple, or a sign or nonzero assumption on ordinary weights at dirty rows. Its triangular primitive/commutator proof therefore applies to \(T\), contradiction. Together with §2 this exhausts the strict regular fifth-four branch. This is a written transfer, with no new arithmetic or unrestricted order-fourteen stage bound.

## Verification

Verify the immutable local manifest and pinned parent manifests in the standard research layout. The prior exact gate receipts are inherited, not regenerated.
