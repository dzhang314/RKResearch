# Actual pole profiles cross in physical chronology, and only one can be silent

**Scope.** Use the actual cleared three-mask real ordinary width-twenty order-14 cell of the [live-pole locality theorem](../dirk14-width-twenty-unmarked-three-masks-live-pole-cubic-locality/README.md): \((e_6,e_7,e_{11})=(13,14,20)\), \(f_4=4\), and nonzero moving ordinary weight coupling. The following statements concern actual live exterior roots of the degree-at-most-three clock denominator. Between any two distinct live pole profiles there must be actual nonzero cross taps in both chronological directions. At most one pole can be silent, in the precise sense below. A reverse invariant core of rank one then must be spent at a live pole with either at least three distinct head values or a genuine repeated denominator root and varying head. This prunes the remaining rank-one cases, but does not exclude the stated irregular pole subcases or the full tableau width.

## 1. The true local profile is Gaussian, and the two cross primitives do not vanish

Use \(P_*,S_*\) for the cancelled numerator and denominator from the preceding packet. At each live pole \(\rho\) we have a nonzero actual vector \(v_\rho\in E_6\) supported only on exterior rows of that clock, of values \(\epsilon_i=P_*(\rho)-S_*(\rho)w_i\). Its actual mass \(m_\rho=\sum b_i(v_\rho)_i\) is nonzero, and \(\sum b_i(v_\rho)_i w_i=0\). The real scalar profile of this vector is \((m_\rho/\omega_\rho)H_\rho\), where \(H_\rho=L_7/((x-\rho)L'_7(\rho))\) and \(\omega_\rho>0\) are the fixed Gaussian cardinal and weight. Indeed its actual weighted pairings against \(\mathcal P_6\) represent evaluation at \(\rho\) with coefficient \(m_\rho\); the fixed quadrature realizes the same functional for the cardinal, and the positive scalar Gram gives uniqueness.

For distinct poles \(\rho,\sigma\), the actual primitive of \(v_\rho\) has prescribed scalar part and a genuine pure correction from \(F_7=U_f+w\mathcal P_3(c)\). Thus
\[
             \sum_i b_i(v_\sigma)_i(A v_\rho)_i
                     =m_\sigma\frac{m_\rho}{\omega_\rho}JH_\rho(\sigma)\ne0 .
\]
The pure contribution is zero by \(b v_\sigma\cdot w=0\), and the scalar primitive is nonzero by the [exact ordered Gaussian gate](../dirk14-width-twenty-terminal-one-unmarked-e12-full/README.md). Thus some physical row in the support of \(v_\sigma\) taps a strictly earlier physical row in the support of \(v_\rho\). Exchanging the poles gives a second cross tap in the other direction. In particular one localized support cannot lie entirely before the other; if one is a single physical row, the other has support on both sides of it.

## 2. A silent pole has all its localized support on zero-head rows

Call a pole **silent** if its head is constant on the fibre, or if \(S_*(\rho)\ne0\) and it has exactly two distinct head values, one equal to the formal \(w_* = P_*(\rho)/S_*(\rho)\). At a constant pole the head is zero by \(m_\rho\ne0\) and \(b v_\rho\cdot w=0\). In the second case the localized profile \(v_\rho\) is supported only on the nonformal class, whose constant head value must again be zero by the same two facts. The localized vector at a silent pole is therefore supported exclusively on zero-head exterior rows.

If two silent poles existed, consider the first physical row of the union of their localized supports, say at \(\sigma\). Its actual \(A v_\rho\) value for the other pole is zero by triangularity. Its head is zero, so the same value must equal \((m_\rho/\omega_\rho)JH_\rho(\sigma)\ne0\) with no pure correction. Contradiction. This works for any repeat counts and needs no individual sign condition.

## 3. Two nonformal values give the quadratic guard even on repeated rows

Call a simple varying pole **regular** if it has exactly two distinct head values and both differ from \(w_*\); repetitions of either value are allowed. Also call a multiple varying pole regular if its exterior fibre has no local invariant signed dimension (it is then exactly two rows with different heads).

Recall the general \(M_4\) polynomial equation from the previous packet:
\[
        S_*Z-P_*^2Q=V_{\rm off}W,\qquad
                    \deg W\le s_p-\delta,\qquad \deg Q\le3-k.
\]
It is also valid for the moving quotient of \(bw\) by the genuine cubic tests. On the kernel \(W=0\) one has \(Q=S_*Q_1\), with \(\deg Q_1\le\delta-k\). At a simple regular pole with shifted values \(\alpha_i=w_i-w_*\) taking exactly two nonzero values \(r,t\), the local core annihilates \(1,\alpha\) and hence \(\alpha^2=(r+t)\alpha-rt\) even if either value repeats. The head has nonzero pooled \(\eta\)-mass and zero first shifted moment. Thus the square residual is \(-rt\,\bar\eta_\rho Q(\rho)\), and \(W=0\) forces \(Q_1(\rho)=0\). At a multiple regular pole the same root was already paid by \(S_*(\rho)=0\), the absence of local core, and the nonzero true residue coefficient. Hence every regular pole contributes a distinct root of \(Q_1\) in the kernel.

If a simple silent pole exists, its shifted values are \(0,t\), so the same affine relation reduces to \(\alpha^2=t\alpha\). Every \(d\in M_4\) and likewise \(bw\) kills the localized \(\epsilon\), and thus the first shifted and second shifted moments at \(\rho\) are both zero. The true grouped square then equals the formal square there: \(S_*(\rho)Z(\rho)-P_*(\rho)^2Q(\rho)=0\). Since \(W\) has degree at most zero and \(V_{\rm off}(\rho)\ne0\), it gives \(W=0\) for all such data. A constant silent pole likewise makes \(W=0\) by the stronger degree cap \(s_p-\delta<0\).

## 4. The refined rank-one exclusion

Suppose \(k=1\) and every live pole is silent or regular. Without a silent pole, the at-most-constant \(W\) has zero kernel in the moving quotient, because \(\deg Q_1\le\delta-1\) while all \(\delta\) regular roots are present. With a silent pole, there is only one by §2; \(W=0\) and the other \(\delta-1\) regular roots leave at most one moving dimension. In both cases the allowed moving \(M_4\) space is at most a line, and is contained in the genuine line of \(bw\) since its nonzero numerator satisfies these same constraints. The original \(D_3\in U_r\) spans the unique invariant core, which is spent at its proper-clock group, not the terminal. As before, \(ND_3\) has zero terminal entry, so cannot use the line of \(bw\) with its nonzero terminal value. Then \(ND_3\in U_r\) would make the causal quotient erase the genuine cubic discrepancy and contradict the true reflected \(D_2\) at its first proper row. This excludes the case.

Thus any remaining \(k=1\) pole must be neither silent nor regular. If simple, it has at least three different head values. If multiple, it is varying with a nonzero local invariant dimension. Either uses the full rank-one invariant core on its own exterior fibre, which has exactly three physical rows (two local profile directions plus one core dimension). Since \(D_3\) is nonzero in that same core, this is also the actual clock of the first reflected weighted proper row. Other poles, if present, are regular or there is at most one silent clock; the preceding cross-tap constraint still applies.

## Replay

Both exact modes check the linear and quadratic local algebra for two numerical head values with repeats and the rank budgets; the fixed crossed primitive and actual chronology are separately pinned. No whole-width or Lean-native result is asserted.
