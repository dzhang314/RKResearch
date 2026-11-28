# Eight-clock F=0: balanced one-D openings cannot have singleton endpoints

Assume a strict ten-stage SDIRK method over a characteristic-zero field, of ordinary order at least eight, all literal quadratic defects nonzero, and exactly eight distinct clocks. In the [\(F=0\) chart](../sdirk-eight-all-dirty-eight-clock-fzero-sss/README.md), the two D labels and unused root \(\rho=am\) are the three Gaussian roots of \(L_3(t)\). Each actual end triple has one D label; the other two labels are S. This packet excludes both actual endpoint labels being S. It does not cover doubled outer endpoints or \(F\ne0\).

## Exact projective graph from the two actual end triples

A singleton endpoint has its one D at position two or three. Write \(b\) for the chosen D's Gaussian coordinate scaled by \(m\); the original centered clock is \(b m\). In actual arithmetic or star order use phase coefficients
\[
 (a_i,b_i)=(0,1),(1,1),(2,1)\quad\text{or}\quad
           (0,1),(1,1),(-1,3).
\]
For orientation \(\sigma=1\) (front) or \(-1\) (genuine mirror), the D position \(j=2,3\) fixes the corresponding literal gap as
\[
      u=\frac{(1+\sigma b)m-b_j}{a_j}.
\]
There is no dropped rank, since \(a_j\ne0\). All original centered clock observations are \(\sigma(a_i u+b_i-m)\); all three defect observations use the [true phase formulas](../clock-localized-tail/tied-stage-floor/FIRST-THREE-ROWS-AND-PHYSICAL-LEVEL-OBSTRUCTIONS.md). The two actual end triples give four different S labels, because an S occurs only once globally. None of these labels is any Gaussian root, including the unused one.

At each end let \(x,y\) be its two S labels in that order, with normalized defect observations \(1/2,\ k/2\). Write \(k=N/D_k\) in the rational-function field \(K(m)\), \(K=\mathbb Q(\sqrt{15})\). Their measured reciprocal-residual line is \(2V(t)/W\), with
\[
 \begin{split}
 V(t)&=N(x-\rho)(y-t)+D_k(y-\rho)(t-x),\\
 W&=N(y-x).
 \end{split}
\]
This is \(M(t)\) at the front and \(\lambda M(t)\) at the rear, where \(\lambda\ne0\) converts mirror residuals to original ones. The actual conditions include \(W\ne0,\ V' \ne0,\ V(\rho)\ne0\) in both orientations. Thus if \(V_f=f_0+f_1t,\ V_r=r_0+r_1t\), the exact graph determinant and scale are
\[
 f_0 r_1-f_1 r_0=0,\qquad
             \lambda=\frac{r_1 W_f}{f_1 W_r}.
\]
If both end triples use the same D label they use both physical copies, so their defects must differ:
\(f_1 W_r g_{\rm f}(d)-r_1 W_f g_{\rm r}(d)\ne0\).
No assumption about the sign or grouped pure mass at a D is made.

The role/phase enumeration takes both D selections, both noninitial D positions, and both true phases at each end, hence 64 ordered pairings per Gaussian omission. The noncentral omission signs are conjugate. True guards include all phase denominators, every nonzero literal defect, every role difference above, and \(m\ne0\). A guard that is identically zero rules out the whole chart. Otherwise, each graph determinant is a nonzero univariate numerator. After removing only factors of the true nonzero guards, its degree is at most eleven; a unit already excludes that chart.

## Uniform affine B test in the exact quotient

Let \(H\) be the retained graph polynomial. Work in \(K[m]/(H)\); any actual \(m\) solving the guarded projection gives an evaluation homomorphism from this quotient into its coefficient field. The checker verifies every denominator of each rational input is supported by genuine guards and every quotient inverse is a unit, including interpolation differences and both scale pivot factors. No irreducibility or simple roots of \(H\) are needed.

The three front readings, including the one D, express \(A_2=A_0-BT_2\), where \(A_0\) is the quadratic interpolant of \(L_4/g_{\rm f}\) and \(T_2\) of the actual front defects. For each of the three rear readings at a clock \(s\), the paid \(U=0\) row becomes
\[
  \left[\lambda A_0(s)-\frac{L_4(s)}{g_{\rm r}(s)}\right]
  +B\lambda\left[\lambda g_{\rm r}(s)-T_2(s)\right]=0 .
\]
This applies equally to S and D. If the observed D is shared, add \(B\lambda+L_4(d)/(g_{\rm f}(d)g_{\rm r}(d))=0\). If the D labels differ, neither unseen copy is assumed. Add the [uniform normalized trace](../sdirk-eight-all-dirty-eight-clock-fzero-sss/README.md#uniform-f0-trace-retaining-canceled-doubled-masses), which is affine in \(B\) and retains possible canceled pure mass.

All pairwise affine determinants must vanish at any true \(m\). They can be evaluated modulo \(H\) because the quotient calculation uses only the proved unit pivots. The univariate gcd of \(H\) with those determinants is a unit in every retained true chart. This excludes zero affine coefficient cases without division by them and does not assume any sign or ordering.

## Replay and scope

Run **SYMPY_GROUND_TYPES=flint python check_balanced_s.py** (SymPy 1.14 with Python-FLINT 0.8) for the exhaustive exact field certificate. This packet is an exact source proof and replay, using the earlier Lean scalar gates; it is not a complete Lean theorem. Combined with the [mixed chronology](../sdirk-eight-all-dirty-eight-clock-fzero-mixed/README.md), its only remaining eight-clock \(F=0\) topology has both actual endpoints D: Gaussian reflection makes one doubled endpoint force the other, because Gaussian clocks cannot be S.
