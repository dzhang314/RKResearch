# Real DIRK14 width 19, M₅: consequences of the saturated fifth pure rank

Work in the same exact real terminal-one C(2), full-E₁₁ double-gain chart and low bands as the [reverse-core reduction](../dirk14-m5-reverse-core-zero-pools/README.md), with \(0\le k,z\le2\), and the genuine **saturated** \(f_5=4\). No reverse or ordinary individual weight sign is used.

* If \(z=0\), this entire saturated-fifth face is impossible, even \(k=2,m=9\). The [nine-head signed duplicate residual](../dirk14-m5-zero-forward-nine-head-residual/README.md) must therefore have \(f_4=2,f_5=3\), with true \(F_4=h\mathcal P_1\), \(F_5=h\mathcal P_2\).
* If \(z=1\), \(h\) has a nonzero head component, and at least nine distinct labels support \(w\), the face is impossible. This includes \(k=1\) for that forward-core rank and cubic disposition.
* If \(z=2\), the true \(h\) preserves \(U_f\) by coordinate multiplication and \(hw=0\) pointwise. Its nonzero local clock-amplitude indicators are genuinely \(U_f\). This is not pointwise hiding of \(h\) from signed \(b\) or \(q\).

These are scoped rank gates, not an unrestricted width-19 improvement.

The low cap at \(f_5=4\) is exact: \(F_5=U_f\oplus w\mathcal P_{3-z}\). In the numerical band \(E_8=\mathcal P_7(c)\oplus U_f\oplus w\mathcal P_{6-z}\), a genuine terminal-zero \(F_8\) vector has no scalar component by the \(L_6+L_7\) refund. In particular a localized such vector must be in \(U_f\) (the head multiplier would vanish at all other \(m-1\) supported head labels, with \(m\ge11-k-z\)).

## Zero forward core

If \(z=0\), write \(h=wH_f(c)\), \(0\ne H_f\in\mathcal P_1\) by true grade three. For \(0\le j\le3\) the honest products \(h(C^j w)\) cost grade \(3+5=8\), hence are \(wP_j(c)\) with \(\deg P_j\le6\), no scalar part. They differ by \(C\), so \(P_{j+1}=xP_j\) on at least nine actual head labels. Since the compared degree is at most seven, these are identities. Thus \(\deg P_0\le3\) and \(h=P_0(c)\) on **every** actual head entry, including an active zero of \(H_f\). In the true terminal relation \(G+wS=0\) there, multiply by \(H_f\) to get the polynomial identity \(H_fG+SP_0=0\) from all nine labels, of degree at most eight.

If \(H_f\) is constant, \(P_0\mid G\) and \(\deg P_0\ge2\) by \(\deg S\le5\). Otherwise degree eight forces \(\deg P_0=3\); it divides \(H_fG\) and therefore uses at least two **distinct** \(G\) roots, since \(G\) is squarefree and an affine factor can supply at most one other root counted with multiplicity. In both cases \(P_0(c)-h\) is a genuine grade-three clean contrast with a nonzero model on at most six labels. Its localization budget is at most \(3+6-1=8\), so the [clean-class gate](../dirk14-m5-clean-class-zero-forward-core/README.md) is a contradiction. No high-band comparison at \(E_9\) is used.

Consequently in the surviving zero-core nine-head branch, \(h=wH_f\) has at least eight supported labels (only one possible affine zero). Its first two and first three true clock powers are independent and fill the stated \(F_4,F_5\).

## One forward core, cubic with nonlocal head

If \(z=1\), the single core is local at one clock \(t\). Normalize \(h=w+u_0\) with \(u_0\in U_f\). Every actual \(hu\) for \(u\in U_f\) is localized \(F_8\) and hence is again in \(U_f\). The diagonal multiplier by \(h\) is symmetric over the reals, so \(hw\) and its clock multiples are orthogonal to \(U_f\). For \(0\le j\le2\) the products \(h(C^j w)\) cost eight, hence are exactly \(wP_j(c)\) with \(\deg P_j\le5\). The shifts agree as polynomials (degrees at most six on \(m\ge9\) head clocks), giving \(\deg P_0\le3\) and the actual \(h=P_0(c)\) on its whole head support.

Off \(t\), \(h=w\), so \(G+SP_0=0\) on at least \(m-1\ge8\) head clocks. Its degree at most seven makes it identically zero; thus \(P_0\) is a cubic divisor of \(G\). The genuine grade-four contrast \((C-t)(P_0(c)-h)\) clears the entire core clock, is zero on every head elsewhere, and equals its model on all clean rows. As \(P_0\) has three \(G\) roots, its support uses at most five labels, so its budget is again at most eight and the clean-class gate contradicts it. If \(m=8\), the seven off-\(t\) roots do not prove that identity; no exclusion by this argument is claimed then.

## Two forward cores

If \(z=2\), the true \(h\in U_f\) by the backward \(F_3\) cap. Decompose any \(u\in U_f\) by clock. Each \(hu\) on one clock is true localized \(F_8\), because \(U_f\subset F_5\); the refund makes it part of \(U_f\). Thus multiplication by \(h\) preserves \(U_f\). In particular \(hw\perp U_f\). But the actual \(hw\in F_8\) is supported at at most two clocks, since \(h\in U_f\). Its head polynomial of degree at most four therefore vanishes on at least \(m-2\ge5\) other head labels, so \(hw\in U_f\). Orthogonality implies \(hw=0\) pointwise. Any nonzero amplitude indicator of \(h\), first interpolated as a polynomial with zero constant term in the exact local restriction of \(h\), is in \(U_f\): use symmetry and the just-proved genuine \(h\)-multiplication closure on each local component. This does not establish pointwise product closure for arbitrary other forward directions.

All fixed arithmetic used here is the earlier real clean-class determinant replay. The new proofs are exact grade and polynomial comparison arguments.
