# Expected arithmetic roundoff energy in direct Butcher form

**Recommendation.** An exact first-order roundoff-energy polynomial follows from the ordinary internal-error transfer polynomials, but also accounts for the magnitudes of the operands before cancellation. Its small-step limit separates output accumulation, stage-value addition, and, optionally, RHS storage and time rounding. These are transparent candidates for the arithmetic axis of a scorecard. They are specific to a specified arithmetic implementation and model, not new invariants of the exact RK map. A uniform-phase stochastic-rounding experiment strongly supports the energy model under its own hypotheses; deterministic round-to-nearest and general ODE workload prediction require independent evidence. There is no universal scalar roundoff score.

This packet concerns **arithmetic error in a fixed, separately quantized tableau**, measured against exact arithmetic with that same tableau. Coefficient quantization and mathematical truncation are separate axes. The proofs below are ordinary mathematical derivations supported by exact rational and finite arithmetic replay, not Lean certificates.

## 1. The model and the intrinsic scalar polynomial

Use the usual direct Butcher implementation: skip zero coefficients, multiply each nonzero coefficient by the stored slope, accumulate in stage order from zero, and then add the increment to the stage value. Multiplication and addition are distinct operations; no fused operations are assumed. Multiplication by a signed power of two and the first addition to zero are exact (an unlimited binary exponent range is assumed). In the energy model every other selected operation with exact result \(x\) contributes a perturbation \(u x\xi\), where the \(\xi\)'s are independent, centered, bounded, and have variance one. This is an ideal **relative-noise model**, not a claim about deterministic floating-point arithmetic. Components of vector operations are perturbed independently.

For the scalar test equation, absorb the dyadic step size into the slope \(zY\) and take the starting value as one. Define the stage and reverse-transfer polynomials
\[
\begin{split}
 P_i(z)&\coloneqq 1+z\sum_{j<i}a_{ij}P_j(z),\\
 Q_i(z)&\coloneqq z\left(b_i+\sum_{j>i}a_{ji}Q_j(z)\right).
\end{split}\tag{1}
\]
Then \(P_i\) is the exact stage value and \(Q_i\) maps an additive perturbation of that stage value into the output increment. For each selected operation \(\ell\), let \(x_\ell(z)\) be its exact result and \(\gamma_\ell(z)\) its additive-error transfer. For a stage row product or prefix, the results are \(za_{ij}P_j\) or \(z\sum_{k\le j}a_{ik}P_k\), with transfer \(Q_i\). For the stage-value addition, the result is \(P_i\), also with transfer \(Q_i\). Output products and prefixes are \(zb_jP_j\) and \(z\sum_{k\le j}b_kP_k\), with transfer one. If one additional rounding of the complete evaluated slope is modeled (the once-rounded field oracle), each stage contributes another polynomial with product \(\gamma_\ell x_\ell=Q_iP_i\). The scalar slope itself is otherwise exact in the experiments below.

For every selected operation \(\gamma_\ell x_\ell\) is divisible by \(z\). Define
\[
 H_\ell(z)\coloneqq \frac{\gamma_\ell(z)x_\ell(z)}z,
 \qquad
 E(z)^2\coloneqq\sum_\ell |H_\ell(z)|^2 .
 \tag{2}
\]
The finite computational graph is differentiable in its noise variables. Independence eliminates every crossed term from the squared norm of its first derivative. Thus for real \(z\ne0\), starting value \(y\ne0\), exact increment \(\Delta\), and noisy increment \(\widetilde\Delta\),
\[
 \lim_{u\to0}\frac{\mathbb E|\widetilde\Delta-\Delta|^2}
 {u^2z^2y^2}=E(z)^2. \tag{3}
\]
The final state addition is deliberately excluded from this measure. It is considered separately in Section 4.

Let \(j_1<\cdots<j_m\) index the nonzero weights. Define
\[
\begin{split}
 C_b^2&\coloneqq\sum_{b_j\notin\{0,\pm2^k:k\in\mathbb Z\}}b_j^2
       +\sum_{i=2}^m\left(\sum_{\ell=1}^i b_{j_\ell}\right)^2,\\
 C_s^2&\coloneqq\sum_{i:\ A_{i,:}\ne0} b_i^2 .
\end{split}\tag{4}
\]
These signed prefixes, unlike an absolute coefficient norm, retain the order of cancellation. At \(z=0\) only output products, output prefixes and stage-value additions survive in (2), so \(E(0)^2=C_b^2+C_s^2\). The oracle variant adds \(\|\mathbf b\|_2^2\).

For order at least three, consistency and the two quadrature conditions \(\mathbf b^{\mathsf T}\mathbf c=1/2\), \(\mathbf b^{\mathsf T}\mathbf c^{\odot2}=1/3\) exclude a single nonzero weight. Hence \(C_b^2\ge1\), from the final prefix alone. This is a lower bound **on the ideal-model score**, not on actual roundoff.

Two fixed test averages are also readily computable. Parseval gives
\[
 \frac1{2\pi}\int_0^{2\pi} E(e^{i\theta})^2\,d\theta
 =\sum_{\ell,k}|[z^k]H_\ell|^2.\tag{5}
\]
For \(\int_{-1}^0 E(z)^2\,dz\), square each polynomial and integrate its coefficients. Both are exact rational scores before taking square roots. The unit circle and unit negative interval are stated dimensionless reference choices, not a distribution of application problems; neither should be described as a universal measure.

## 2. A general vector field explains the small-step scores

Fix a smooth vector field \(f(t,\mathbf y)\), a tableau with \(\mathbf c=A\mathbf1\) precomputed, a dyadic \(h\), and the exact stages \(\mathbf Y_i\). Let \(\mathbf f_i=f(t+c_i h,\mathbf Y_i)\), \(J_i=D_{\mathbf y}f(t+c_i h,\mathbf Y_i)\), and \(\mathbf f_{t,i}=\partial_t f(t+c_i h,\mathbf Y_i)\). The sensitivities to additive slope and stage-value perturbations are obtained backwards:
\[
 G_i\coloneqq h b_i I+\sum_{k>i}h a_{ki}H_k,\qquad
 H_i\coloneqq G_i J_i. \tag{6}
\]
Here \(H_i\) is a matrix, unrelated to the scalar indexed polynomials in (2). Let \(\mathcal X_i\) be the selected exact result vectors in the \(i\)th row dot product (the row products not structurally exact and every prefix after the first nonzero term), and \(\mathcal X_b\) the corresponding output dot-product result vectors. Count occurrences, not distinct values. Applying the chain rule to each independent noise component gives the increment squared-error coefficient
\[
 \begin{split}
 \lim_{u\to0}u^{-2}\mathbb E\|\widetilde{\boldsymbol\Delta}-\boldsymbol\Delta\|_2^2
 ={}&h^2\sum_{\mathbf x\in\mathcal X_b}\|\mathbf x\|_2^2\\
 &+h^2\sum_i\sum_{\mathbf x\in\mathcal X_i}\|H_i\operatorname{diag}(\mathbf x)\|_F^2\\
 &+\sum_{i:A_{i,:}\ne0}\|H_i\operatorname{diag}(\mathbf Y_i)\|_F^2 .
 \end{split}\tag{7}
\]
A once-rounded RHS oracle adds \(\sum_i\|G_i\operatorname{diag}(\mathbf f_i)\|_F^2\). A rounded clock addition for \(c_i\ne0\) adds \(\sum_{c_i\ne0}\|G_i\mathbf f_{t,i}(t+c_i h)\|_2^2\). Time multiplication noise is omitted here; its small-step contribution is of higher order.

Divide (7) by \(h^2\) and let \(h\to0\) **after** taking the noise limit. Since \(G_i/h\to b_i I\), \(H_i/h\to b_iD_{\mathbf y}f\), the stage row products and prefixes contribute zero to the limit. At the initial state,
\[
 \begin{split}
 C_b^2\|\mathbf f\|_2^2+
 C_s^2\|D_{\mathbf y}f\,\operatorname{diag}(\mathbf y)\|_F^2 .
 \end{split}\tag{8}
\]
The oracle adds \(\|\mathbf b\|_2^2\|\mathbf f\|_2^2\). Define \(C_t^2\coloneqq\sum_{c_i\ne0}b_i^2\); rounded clock addition adds \(C_t^2\|t\partial_t f\|_2^2\). A non-dyadic output multiplication by \(h\), if separately rounded, would add \(\|\mathbf f\|_2^2\). The tableau constants multiply different field-dependent scales. On the scalar linear test the autonomous scales are identical. In a general ODE they need not be, and changing units or coordinates changes them.

There is also a simple upper bound under finite stage scales. Let \(F=\max_i\|\mathbf f_i\|_2>0\), \(Y=\max_i\|\mathbf Y_i\|_2\), \(L\ge\max_i\|J_i\|_2\), \(\eta=hL\), \(\chi=LY/F\), and define the nonnegative row vector \(\boldsymbol\beta^{\mathsf T}\coloneqq|\mathbf b|^{\mathsf T}(I-\eta|A|)^{-1}\). Nilpotence makes this a finite sum. The reverse recursion bounds \(\|G_i\|_2\le h\beta_i\), \(\|H_i\|_2\le\eta\beta_i\). Let \(U_b^2,U_i^2\) denote the squared sums of the weights/products and prefixes in (4), with absolute rather than signed prefixes, for the output row and stage row respectively. Equation (7), divided by \(h^2 F^2\), is bounded by
\[
 U_b^2+\eta^2\sum_i\beta_i^2 U_i^2+
 \chi^2\sum_{i:A_{i,:}\ne0}\beta_i^2. \tag{9}
\]
The respective optional oracle and clock terms are bounded by \(\sum_i\beta_i^2\) and \((T_{\max}F_{t,\max}/F)^2\sum_{c_i\ne0}\beta_i^2\), where the maxima are over stage times in absolute value and time-derivative norms. This bound needs actual field scales and does not rank methods universally.

An independent exact forward sparse-dual calculation checks (7) against (6) for seven tableaux, four dyadic steps and all four oracle/clock masks, on a nonautonomous nonlinear two-dimensional polynomial field. The absolute-majorant check uses floating evaluation of norms with a numerical slack; the forward/backward equality uses exact rationals. The fine-mesh limit discrepancies are below \(6\cdot10^{-5}\).

## 3. Actual binary stochastic rounding: an exact finite bound

For an exact result \(x\) between adjacent representable \(q\)-bit numbers \(\ell,r\), stochastic rounding chooses these endpoints with probabilities such that the result has conditional mean \(x\). Its additive error \(\epsilon\) has conditional variance
\[
 \nu(x)\coloneqq(x-\ell)(r-x)\le u^2x^2,\qquad u=2^{-q}.
 \tag{10}
\]
The inequality follows from \(r-\ell\le2u|x|\). Exact representable results have zero variance.

For linear test arithmetic with a representable dyadic \(z\) that is a signed power of two, and separately quantized coefficients, enumerate the selected rounded operations in chronological order. The exact linear arithmetic graph has constants \(x_i^\ast,c_{ij},d_i\) such that
\[
 x_i=x_i^\ast+\sum_{j<i}c_{ij}\epsilon_j,\qquad
 \widetilde\Delta-\Delta=\sum_i d_i\epsilon_i. \tag{11}
\]
These identities are exact, not first-order approximations. All \(\epsilon_i\) are martingale differences, so distinct errors are uncorrelated even if their variances depend on previous operations. Consequently the increment is unbiased and its exact mean-square error equals \(\sum_i d_i^2\mathbb E\nu(x_i)\). Recursion through the graph gives a fully deterministic computable upper bound:
\[
 \begin{split}
 \bar v_i&\coloneqq u^2\left((x_i^\ast)^2+\sum_{j<i}c_{ij}^2\bar v_j\right),\\
 \mathbb E|\widetilde\Delta-\Delta|^2&\le\sum_i d_i^2\bar v_i .
 \end{split}\tag{12}
\]
This incorporates errors in intermediate operands. When \(q\to\infty\), its leading coefficient is the ideal-model energy with a structurally appropriate operation mask. Actual SR variances can be strictly smaller and can even vanish; the bound does not assert equality of relative phases. Neither this exact finite linear argument nor an unbiased linear step extends automatically to nonlinear field arithmetic.

The exact rational replay computes the linear arithmetic tape, independently checks the additive-error decomposition on every sampled path, and enumerates all paths in small precision controls. The conditional-variance estimator \(\sum_i d_i^2\nu(x_i)\) is also checked against squared realized errors.

## 4. Final state rounding and the order of limits

For \(N\) steps on the same scalar linear test with exact stability multiplier \(R\), the ideal independent model gives first-order increment-roundoff variance
\[
 u^2 N R^{2N-2}y_0^2 z^2 E(z)^2
 \tag{13}
\]
and final-state-addition variance \(u^2 N R^{2N}y_0^2\), if that addition is independently rounded at every step. Indeed, each step's perturbation is transported by the remaining powers of \(R\), while its starting state is \(R^{k-1}y_0\). At fixed time, \(z=h\lambda\), and \(u\to0\) before \(h\to0\), the terms are of order \(u^2h\) and \(u^2/h\), respectively (for a consistent method and fixed nonzero \(\lambda\)). Thus distinct increment-roundoff sensitivity can be hidden by a common final-addition term; methods with identical stability polynomials have the same final-addition contribution in this model.

For actual stochastic rounding of the complete linear step, suppose (12), now including the final addition, gives bound \(B_q y^2\) from a representable state \(y\). Write \(R_q\) for the exact rounded-tableau multiplier. Conditional unbiasedness and the variance bound imply
\[
 \mathbb E y_N=R_q^N y_0,\qquad
 \operatorname{Var}(y_N)\le
 \left((R_q^2+B_q)^N-R_q^{2N}\right)y_0^2.\tag{14}
\]
This follows by conditioning the second moment at each step: \(\mathbb E[y_{k+1}^2\mid y_k]\le(R_q^2+B_q)y_k^2\). Homogeneity of (12) supplies the uniform bound for all representable states. Exact enumeration checks expectation and variance for 54 one-, two- and three-step distributions.

The limits in (3), (8) and (13) cannot be casually interchanged. At fixed \(q\), midpoint with \(z\to0\) through negative powers of two has just one noisy addition \(Y_2=(1+z/2)y\); for sufficiently small \(|z|\), its conditional variance is at most the product of \(|z|y/2\) and adjacent grid spacing, hence normalized increment MSE at most \(|z|/u\). This tends to zero while \(E(z)^2\to1\). At \(z=-1\) the midpoint arithmetic is exact in this scalar test even though its ideal envelope is positive.

An elementary order-dependence counterexample uses three duplicate slopes and output weights \((M,-M,1)\) versus \((M,1,-M)\), with \(M=2^k\). Both make exactly the same Euler update. In the former order the signed powers of two cancel exactly. In the latter order the first sum \(Mx+x\) is rounded; subsequent subtraction is exact by Sterbenz's lemma for sufficiently large \(M\). For positive representable \(x\) and \(\operatorname{ulp}(Mx)>x\), that sum's SR variance is exactly \(x(\operatorname{ulp}(Mx)-x)\). It grows without bound with \(M\) at fixed precision. The same norm of the coefficient vector does not detect this difference. This is an arithmetic summation-order example, not a difference in the mathematical RK method or a practical method proposal.

## 5. Precise mantissa effects: why a universal variance constant fails

As a calibration model, assume that the fractional ulp phase \(\phi\) is uniform on \([0,1]\) and independent of a uniform absolute result mantissa \(m\in[1,2)\). Since relative gap is \(2u/m\), the mean squared *relative* noise factors are \(u^2/3\) for SR and \(u^2/6\) for round-to-nearest (RNE). This uses \(\mathbb E m^{-2}=1/2\) and phase moments \(1/6,1/12\). If instead total absolute squared errors are divided by the total squared results in a fixed binade, the factors are \(2u^2/7,u^2/7\). These are different experiments.

Even one fixed coefficient multiplication need not have a uniform phase. Normalize its positive absolute value to \(\beta\in[1,2)\). Put \(N=2^{q-1}\), let the stored coefficient have integer mantissa \(m_q=\operatorname{RN}(N\beta)\), and let \(\varepsilon_q=m_q-N\beta\). The input mantissa \(y=k/N\), for \(N\le k<2N\), is uniform on those \(N\) possibilities. In output binade \(j=0,1\), the product's fractional ulp phase is
\[
 \left\{\frac{\beta k+\varepsilon_q y}{2^j}\right\}. \tag{15}
\]
This separates the coefficient quantization phase from product roundoff, the latter still measured relative to the *stored* coefficient's exact product.

For rational \(\beta\), \(\varepsilon_q\) is eventually periodic (ties use the even integer); fix one subsequence with phase \(\varepsilon\). Let \(d_j\) be the reduced denominator of \(\beta/2^j\), \(I_0=[1,2/\beta]\), \(I_1=[2/\beta,2]\), and set
\[
 \psi_{\rm SR}(v)\coloneqq v(1-v),\qquad
 \psi_{\rm RN}(v)\coloneqq\min(v,1-v)^2.
\]
Residue classes \(k\bmod d_j\) become equally dense within each interval. The binade boundary shifts by \(O(1/N)\), which does not change the limit. Riemann sums therefore give the exact subsequential limits of the mean relative squared error divided by \(u^2\):
\[
 K_\psi(\beta,\varepsilon)\coloneqq
 \sum_{j=0}^1\frac{4\cdot2^{2j}}{\beta^2}
 \int_{I_j}\frac{1}{y^2d_j}
 \sum_{\ell=0}^{d_j-1}\psi\!\left(
 \left\{\frac{\ell}{d_j}+\frac{\varepsilon y}{2^j}\right\}\right)\,dy .
 \tag{16}
\]
For periodic \(B_2(x)=\{x\}^2-\{x\}+1/6\), finite summation of the quadratic shows \(d^{-1}\sum_{k=0}^{d-1}B_2(x+k/d)=d^{-2}B_2(dx)\). Also \(\psi_{\rm SR}=1/6-B_2\), \(\psi_{\rm RN}=1/12+B_2(\cdot+1/2)\). Thus phase corrections to (16) are bounded by terms of order \(d_j^{-2}\). The uniform-phase part of \(K_{\rm SR}\) is \(1/\beta-2/(3\beta^2)\) (between \(1/3\) and \(3/8\)); the RNE part is half of this.

For a fixed exactly representable dyadic coefficient with odd integer significand \(m\) and \(L=2^{\lfloor\log_2m\rfloor}\), apply (16) with \(\beta=m/L,\varepsilon=0\). Its closed forms are
\[
 K_{\rm SR}=\frac Lm-\frac{2L^2+1}{3m^2},\qquad
 K_{\rm RN}=\begin{cases}
 0,&m=1,\\
 L/(2m)-(L^2-1)/(3m^2),&m>1.
 \end{cases} \tag{17}
\]
For example, multiplication by \(3\cdot2^e\) has SR and RNE factors \(1/3,2/9\), rather than the two uniform-phase factors. Multiplication by \(2^e\) is exactly error free. Non-dyadic rational coefficients can have different limiting phases even in arbitrarily high precision; e.g. \(\beta=8/5\) has two absolute phase classes with RNE limits about 0.179606 and 0.184585. The script derives these limits by piecewise quadratic integration and checks the finite mantissa averages. The exact dyadic results additionally follow by residue summation.

### Deterministic dyadic dot products

The following independent replay verifies a constant-slope RNE calibration derived by a separate research worker. It concerns fixed dyadic weights only; the coefficients are stored exactly and the summation order is fixed. Let \(b_i=B_i/M\), \(M=2^K\), \(\sum B_i=M\). Use units \(1/(MN)\) and a representable positive slope \(x=m/N\). Exact product numerators are \(B_i m\), exact prefix numerators \(S_i m=(B_1+\cdots+B_i)m\). Partition \(y=m/N\in[1,2]\) into subintervals on which all power-of-two product and prefix grids
\[
 g_i\coloneqq 2^{\max(0,\lfloor\log_2|B_i y|\rfloor)},\qquad
 h_i\coloneqq 2^{\max(0,\lfloor\log_2|S_i y|\rfloor)}
 \tag{18}
\]
are constant (zero has grid one). Rounding previous prefixes introduces bounded integer errors in these units. Outside \(O(1/N)\) boundary neighborhoods, the same grids apply to the computed intermediates. For a vanishing prefix, that bounded integer intermediate is exactly representable for sufficiently large \(N\).

Ties-to-even rounding on a fixed grid \(g\) commutes with adding \(2kg\). Hence the integer error in the final sum is periodic in \(m\) with period \(P=2\max_i(g_i,h_i)\), because this is a common even multiple of the grids. Reflection makes its residue mean zero. Denote the integer error on residue \(r\) by \(e(r)\). Each interval \([a,b]\) contributes
\[
 \frac4{M^2}\left(\frac1P\sum_{r=0}^{P-1}e(r)^2\right)
 \left(\frac1a-\frac1b\right) \tag{19}
\]
to the limiting mean of the relative squared error divided by \(u^2\), using residue-class Riemann sums. Its contribution to the probability of nonzero error is its length times the fraction of erroneous residues.

For the 3/8-rule **output weights only**, the limits for six distinct summation permutations of \((1,1,3,3)/8\) are
\[
\begin{array}{c|c}
(1,1,3,3)&9/16\\
(1,3,1,3)&1/8\\
(1,3,3,1)\ \text{(standard)}&3/16\\
(3,1,1,3)&1/8\\
(3,1,3,1)&3/16\\
(3,3,1,1)&3/8 .
\end{array}
\]
The positive weights \((1,1,2,4)/8\) in that order have zero limiting error, but their reverse order has limit \(3/8\). These are arithmetic orders of adding terms, not different mathematical RK methods.

One special classification is exact: for two positive reduced dyadic weights \(a/M,(M-a)/M\) with \(a\le M-a\), the limit is zero if and only if \(a=1\). Indeed \(a\) is odd. For \(1<y<M/(M-a)\), the product grids are at most \(M/2\); the sum of their errors has magnitude at most \(M/2\), and in the only equality case the even tie choices cancel the two errors. For \(y>M/(M-a)\), the large-product grid is \(M\), and the small-product grid is \(g\le M/2\). The only incorrect final result away from the boundaries comes from an odd input numerator \(m\) with \(\operatorname{RN}_g(am\bmod M)=M/2\); the final half-grid tie then rounds away from the true odd numerator. Since multiplication by \(a\) permutes the odd residues modulo \(M\), there are zero such residues if \(g=1\), or if \(g=2=M/2\); two if \(g=2<M/2\); and \(g/2\) if \(g\ge4\). For \(a>1\) an interval of positive length has the latter positive counts; for \(a=1\) the small grid is one. This proves the classification. The residue formula is checked on all 255 ordered reduced pairs with \(M\le256\), and the six 3/8 permutations are independently enumerated at 16-bit precision.

These results identify the precise obstruction to interpreting (2) as an implementation-independent deterministic error constant. Prefix correlations and arithmetic exactness matter even on a constant slope.

## 6. Numerical pilot: expected SR increment error

The exact rational stochastic experiment uses 24 named or deliberately stressed tableaux, four significand precisions (8, 16, 24, 53 bits), four negative dyadic scalar test points (\(-1/16,-1/2,-1,-2\)), and 512 independent initial mantissa and rounding draws per cell. There are 384 cells and 196,608 paths; exact arithmetic checks the linear decomposition in every path. The coefficients are quantized by RNE before each arithmetic experiment; the reference uses that quantized tableau. No stochastic RHS-evaluation error is added. Small-\(q\) controls enumerate the entire distribution.

For nonzero finite bounds in (12), the ratio of the conditional-variance estimate of normalized increment error to the bound has median about 0.3315 and maximum 0.368922; twelve cells with positive bound have exactly zero actual error. Euler has a zero bound. On the 352 positive conditional-variance cells, the no-fit RMS prediction \(\sqrt{\text{bound}/3}\) has estimated/predicted ratios 0.952, 0.999, 1.027 at the 10th, 50th, 90th percentiles (range 0.775--1.052). The pointwise score captures the conditional expected error under this SR test model very accurately; this is not a deterministic RNE workload result.

For seven ordinary fifth-order methods (excluding same-family comparisons), all 320 paired cells were considered; 307 have separation beyond four combined Monte Carlo standard errors. Across all pairs the pointwise score ranks 100% correctly; static unit-circle and negative-interval energy rank 95%, small-step or output energy 90%, \(\|\mathbf b\|_1\) 80%, \(\|\mathbf b\|_2\) 72.5%. Among separated pairs the corresponding rates are 100%, 94.7%, 89.7%, 80.9%, and 74.7%. These are ranking percentages, not coefficients of determination.

The following is a second, magnitude-sensitive analysis. For each of the 320 matched fifth-order pairs, compare the conditional-variance estimate of the log RMS ratio to the log score ratio, with **no fitted scale or slope**. Define \(R^2=1-\sum(r-\widehat r)^2/\sum r^2\), where the equal-error baseline predicts log ratio zero. Pointwise and finite-bound scores explain .9982 by this convention; circle .6867, negative-interval .6881, small-step .2573, output .2302, \(\|\mathbf b\|_1\) .2270. The five ordinary sixth-order methods give .9998 pointwise and .9867--.9935 for the intrinsic energy scores, but their distribution is more heterogeneous and their sample small. Do not interpret these results as held-application predictive \(R^2\) for general ODEs. Those require the separate broad benchmark.

## 7. Reproduction

The stock tableau inventory and baseline are existing research inputs, not copied here. Use the sibling benchmark inventory directory containing tables.py and published-tableaux.json, and the earlier experiment.py containing the elementary/stress tableaux. Set TABLES and BASELINE to their paths. Python requires gmpy2 and NumPy/SciPy; exact arithmetic is rational. Generation of the full 53-bit stochastic pilot takes longer than the other replays.

    python energy.py "$TABLES" "$BASELINE" > energy-report.txt
    python stochastic.py "$TABLES" "$BASELINE" --draws 512 --q 8 16 > stochastic-report.txt
    python stochastic.py "$TABLES" "$BASELINE" --draws 512 --resume --q 24 53 > stochastic-high-report.txt
    python controls.py > controls.txt
    python general_energy.py "$TABLES" "$BASELINE" > general.txt
    python global_sr.py "$TABLES" "$BASELINE" > global-sr.txt
    python product_phase.py > product-phase.txt
    python rne_dot.py > rne-dot.txt
    python analyze.py > analysis.txt
    python magnitude.py > magnitude.txt

The inputs' checksums are recorded below in INPUTS.sha256; the files energy-scores.json, stochastic-results.json and analysis.json are generated locally, and can be regenerated rather than checked into Git. The source scripts, compact textual receipts, and this explanation are the durable packet.
