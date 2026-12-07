# Native high-order tests on the exact L-stable residual/principal frontier

This packet accompanies the independently proved sharp frontier in `../rk-lstable-residual-principal-pareto/` and spectral family in `../rk-lstable-residual-spectral-family/`. It provides a simple closed constructive formula, a pointwise scalar exact-flow theorem, and a controlled finite-precision test of the real tradeoff. It uses 58 existing analytic diagnostic workloads, not 58 new independent ODE structures. The scope is one specific dense stage-value solver and output arithmetic, not an equal-work or population comparison of general implicit integrators.

## 1. Closed polynomial-coordinate form

This is a short constructive simplification of the stage-space block completion for the \(s=N+1\)-stage quasi-Radau family. It provides an exact coefficient-basis source for native numerical tests.

Write \(L_j\) for shifted Legendre, \(C_j=\binom{2j}j\). The monic orthogonal polynomials \(P_j\) for weight \(1-t\) satisfy
\[
 (t-1)P_j(t)=\frac{L_{j+1}(t)-L_j(t)}{C_{j+1}}.
\]
Both sides are monic of degree \(j+1\), vanish at 1 and are orthogonal to degrees at most \(j-1\) for ordinary integral. Dividing by \(t-1\) gives the required weighted orthogonality, and uniqueness. In particular, writing
\[
 \pi_0=(L_{N+1}-L_N)/C_{N+1},\quad
 \pi_1=(L_N-L_{N-1})/C_N,\quad
 \pi=\pi_0+\tau\pi_1,
\]
the quasi-Radau nodes are exactly the roots of \(\pi\). The weighted norm
\[
 h=\int(1-t)P_{N-1}^2
    =\frac{1}{C_N(2N-1)C_{N-1}}
\]
follows by replacing \((1-t)P_{N-1}=(L_{N-1}-L_N)/C_N\) and pairing against the monic polynomial. The degree-\(2N\) quadrature excess is \(E=\tau h\), and the scalar parameter \(\lambda=1+C_N^2(2N+1)E\) thus gives the simple \(\tau=N(\lambda-1)/[2(2N+1)]\).

In the polynomial coefficient basis \(1,t,\ldots,t^N\), the stage operator \(A\) acts by
\[
 A t^j=t^{j+1}/(j+1)\ (0\le j<N),\qquad
 A t^N= \frac{t^{N+1}-\pi_0(t)}{N+1}+\frac{\tau}{N}\pi_1(t).
\tag{1}
\]
Here the last expression has degree≤N. The output row in this basis is ordinary polynomial integration, \(b_{\mathrm{poly}}=(1,1/2,\ldots,1/(N+1))\); the reconstruction row is evaluation at one.

To verify (1), it suffices to check the adjoint simplifying equations of the block completion and the last stage evaluation. On all degrees<N the operator is already fixed. For the unknown polynomial \(F=A t^N\) of degree≤N the required pairings are
\[
 \int_0^1 t^j F(t)dt
 =\frac1{j+1}\left(\frac1{N+1}-\mathcal Q(t^{N+j+1})\right),
 \qquad 0\le j<N.
\]
The integral on the left equals the quadrature by its degree bound. On the right, the moments are exact except for an additional \(-E/N\) at \(j=N-1\). The polynomial \((t^{N+1}-\pi_0)/(N+1)\) gives precisely the ideal integral pairings because \(\pi_0\) is orthogonal to degrees≤N−1. The additional term \(\tau\pi_1/N\) pairs to zero for \(j<N-1\), and at \(j=N-1\) equals \(-\tau h/N=-E/N\). Both \(\pi_0,\pi_1\) vanish at one so \(F(1)=1/(N+1)\), as stiff accuracy requires. These conditions determine F uniquely: their difference would be a multiple of \(L_N\) with zero value at one. Thus (1) is exactly the same positive-weight algebraically stable, L-stable completion as previously proved, now an explicit affine formula in \(\lambda\).

At \(\lambda=1\), \(\pi=\pi_0\) and (1) is ordinary right-Radau collocation integration modulo \(\pi_0\). At the Lobatto transition \(\lambda=(2N+1)/N\), \(\tau=(N+1)/(2(2N+1))\). We need no root solution formula or matrix inversion to define the polynomial-coordinate method; actual stage coefficients are obtained by evaluating (1) on Lagrange basis polynomials of the real node roots. This is an exact closed algebraic construction for all \(\lambda>0\).

## 2. Exact scalar decay can be attained inside the positive-clock branch

For the Padé pair \(P_{m,n},Q_{m,n}\) of the preceding spectral supplement, repeated integration by parts of \(t^n(1-t)^m\), of degree \(M=m+n\), gives the exact identity
\[
 Q_{m,n}(z)e^z-P_{m,n}(z)
 =\frac{(-1)^n z^{M+1}}{M!}
                      \int_0^1 e^{zt}t^n(1-t)^m\,dt .
 \tag{1}
\]
Indeed multiply the integral by \(z^{M+1}\) and expand its M+1 boundary terms:
\(\sum_{j=0}^M(-1)^j z^{M-j}(e^z f^{(j)}(1)-f^{(j)}(0))\).
The derivatives at one of \(f=t^n(1-t)^m\) begin at j=m and have
\(f^{(m+k)}(1)=(-1)^m\binom nk(m+k)!\); those at zero begin at j=n and have \(f^{(n+k)}(0)=(-1)^k\binom mk(n+k)!\). Substitution gives exactly the two Padé polynomials and signs in (1).

Let \(D_d=Q_{N,N}(-x)e^{-x}-P_{N,N}(-x)\),
\(D_r=Q_{N,N+1}(-x)e^{-x}-P_{N,N+1}(-x)\) for x>0. Put
\[
 w_x(t)=e^{-xt}t^N(1-t)^N,\qquad
 \mathbb E_x[\varphi]=\frac{\int_0^1\varphi(t)w_x(t)\,dt}
                               {\int_0^1w_x(t)\,dt}.
\]
The two quantities D_d,D_r are nonzero and have the same sign by (1), and their exact ratio is
\[
             \rho(x)=D_r/D_d=\frac{x}{2N+1}\mathbb E_x[t].
 \tag{2}
\]
Integrating the derivative of \(t^{N+1}(1-t)^N e^{-xt}\) gives
\[
        x\mathbb E_x[t]=N+1-N\,\mathbb E_x[t/(1-t)] .
\tag{3}
\]
Thus \(0<\rho(x)<(N+1)/(2N+1)\). The expectation on the right of (3) is strictly decreasing in x, because its derivative is minus the covariance of the strictly increasing functions \(t/(1-t)\) and t. That covariance is strictly positive, e.g. by its double-integral formula. All these integrals are finite for N≥1. As x→0, \(\rho\to0\); as x→∞, the substitution u=xt shows that \(\mathbb E_x[t/(1-t)]\to0\): after scaling by \(x^{N+1}\), its numerator is at most \(x^{-1}\int_0^\infty e^{-u}u^{N+1}du\), while its denominator tends to \(\int_0^\infty e^{-u}u^Ndu>0\). Hence \(\rho\) strictly increases from zero to \((N+1)/(2N+1)\).

For the spectral family \(R_\lambda\) of the preceding packet, its numerator minus \(e^{-x}\) times denominator is \(-D_d[(1-\lambda)+\lambda\rho(x)]\). The denominator on the negative real axis is positive for all \(\lambda>0\): both Padé denominators at \(-x\) have positive coefficients, and \(Q_r(-x)>Q_d(-x)\) for x>0. To check the last inequality compare their coefficients at x^j for \(1\le j\le N\): the ratio is \((2N+1-j)(N+1)/[(2N+1)(N+1-j)]>1\); there is also the extra positive degree N+1 term.

Therefore the unique parameter giving exact scalar decay is
\[
        \boxed{\lambda_*(x)=\frac{1}{1-\rho(x)}
          =\frac{1}{1-(x/(2N+1))\mathbb E_x[t]}}\ .
 \tag{4}
\]
It strictly increases from 1 to \(\lambda_L=(2N+1)/N\) and always belongs to the interior positive-clock Pareto family. For fixed x, the absolute scalar exact-flow error has the form
\[
 \frac{|D_d|(1-\rho)|\lambda-\lambda_*|}
                         {Q_d(-x)+\lambda[Q_r(-x)-Q_d(-x)]}.
\]
Its derivative on either side of \(\lambda_*\) has strictly the corresponding sign, since \(Q_d(-x)+\lambda_*[Q_r(-x)-Q_d(-x)]>0\). In particular:
- every exterior-clock parameter \(\lambda>\lambda_L\) is *strictly worse* than \(\lambda_L\) for exact scalar decay at **every** x>0;
- every negative-\(\tau\) parameter \(0<\lambda<1\) is strictly worse than \(\lambda=1\) for this test;
- the exact scalar optimal parameter changes with x, so one cannot choose an invariant optimal tableau from this single test alone.

This concerns exact scalar decay (and its common scalar mode), not nonlinear principal accuracy or actual floating-point implementation. For a system with multiple eigenvalues there need not be one parameter achieving exact flow in every mode.


## 3. Native MPFR test design

Five even orders \(p=2N\), \(N=2,3,4,5,6\), with exactly N+1 stages, are tested. For each use five exact even-order family parameters and one higher-order control, all positive-weight algebraically stable L-stable intended methods:

| label | parameter \(\lambda\) | meaning |
|---|---|---|
| negative | \(1/8\) | negative-τ branch, nonnegative clocks, theoretically dominated in both principal and residual objective by its corresponding positive branch |
| near-radau | \(1+(\lambda_L-1)/1024\) | small positive principal defect, unit-interval clocks |
| lobatto | \(\lambda_L=(2N+1)/N\) | exact even-order nonnegative-clock residual optimum |
| exterior-16 | \(1+16(\lambda_L-1)\) | exterior clock, principal maximum \(16\delta_0\) |
| exterior-65536 | \(1+65536(\lambda_L-1)\) | extreme exterior clock, principal maximum \(65536\delta_0\) |
| radau-higher-control | \(1\) | exact higher order \(2N+1\), not a same-order peer |

Here \(\delta_0=(N+1)/(N C_N)\). The JSON field `relative_max_grade_2N_plus_1` always refers to this even-family grade; it is zero at the higher-order control because that grade is paid, not its principal discrepancy at its own next grade. The label `lobatto` refers to the invertible algebraically stable completion on Lobatto nodes, **not** the singular Lobatto IIIA collocation matrix. The named methods are determined exactly by the polynomial formula of Section 1, independently checked to equal the previous stage-space completion for all thirty tested tables.

### Physical coefficients from rigorous root intervals

All exact matrices can be constructed as rational matrices on the polynomial coefficient space because these parameters are rational. To perform ordinary stage solves, however, we use their **physical stage coordinates** (one stage per actual node), not a numerically altered polynomial-coordinate implementation. The nodes are isolated by exact rational algebraic root enclosures of width at most \(2^{-768}\); the endpoint one is known exactly. For a root \(c_j\), its Lagrange polynomial has exact form
\[
 \frac{\pi(t)}{(t-c_j)\pi'(c_j)} .
\]
Synthetic division and exact rational interval arithmetic enclose its coefficient vector and the nonzero derivative denominator. Apply the polynomial-coordinate A from (1) to that vector, then evaluate it at every other root enclosure to get a rigorous physical \(a_{ij}\) box. Its weight is integral of that same Lagrange polynomial. Exact stiff accuracy means the last row's box may be intersected with the corresponding weight box and the same enclosure reused. The coefficient rounding is performed only where both interval endpoints round to the identical target-format MPFR value (including all clocks); if ambiguous, the script can refine once to \(2^{-1536}\) and otherwise marks the format unresolved. It never chooses a side of a rounding interval. The original clocks are rounded independently, as in the earlier native study.

The actual stage solver and output programs use the parent packet's native q-bit Gaussian elimination with partial pivoting, sequential sums, and separate native RHS evaluation. Four binary precisions q=11,24,53,113, with wide MPFR exponent range. The native output is the standard weighted slopes, the final stage itself (stiff accuracy), or their native midpoint average. No coefficient-space preconditioner or compensated arithmetic is used.

We reuse frozen analytic cases from `rk-accuracy-implicit-native-stage-solve`, subsampling deliberately rather than claiming new equation mechanisms: 16 scalar relaxations (eight stiffnesses, two states), 16 damped rotations, eight nonnormal generators, twelve polynomial forced relaxations, and six mixed-scale diagonals. All are one-step tests at h=1, t=0, with exact dyadic inputs and prescribed scales varied. The exact intended stage map can be solved *independently in rational polynomial coordinates*: evaluation at the distinct nodes is an invertible map; the generator J acts linearly on state components, and the polynomial forcing is reduced modulo \(\pi\) without changing its values at the nodes. We solve that exact block system in the coefficient basis and check the reconstructed output equals its evaluation at one. This is not the native solver. The exact stored map is solved separately with the rounded physical coefficients interpreted as exact rationals. True-flow formulas and 768-bit directed transcendental enclosures are the same as in the earlier linear panel.

Thus the intended truncation, coefficient conversion and native error to the stored method are separated by exact signed vector identities. The exact residual of the native stages is checked both by the full stored block equation and the componentwise stage equation; the final-stage versus weighted-mathematical output difference is exactly the last residual component. The native final stage has no further output arithmetic. The residual magnitude used for comparison across methods is \((\sum_i b_i^{\rm stored}\|r_i\|_2^2)^{1/2}\), with the actual stored weights; this is the specified B-weighted product norm, not a coordinate-free problem metric. The native error to the stored method is distinct from the error to the true flow.

All counts comparing native channels use exact squared rational magnitudes; true-flow comparisons use disjoint squared-norm enclosures (or exact identical output vectors as ties). An overlap is unresolved, not a guessed strict inequality. Published magnitude ratios use a display conversion of the exact squared magnitude, or an interval squared-magnitude midpoint; their medians are descriptive. The intended truncation comparisons are counted once per method and case, not repeated for each precision. Rounding and solver failures are retained in the results.

## 4. Results: the intrinsic residual radius is not the entire accuracy story

All thirty closed polynomial-coordinate matrices match the independent exact block completion. All 120 method/format combinations round successfully, with 4,440 certified coefficient/clock slots. All 1,740 intended coefficient-coordinate maps and 6,960 attempted native maps complete, zero solver failures. Each native map satisfies the exact residual and signed decomposition assertions. All actual stored output weights are positive; we do not assume their rounded algebraic stability is exact.

### The cost of chasing the unrestricted residual floor

The endpoint residual radius decreases monotonically on the positive-τ branch, but the extreme exterior coefficients become very large. For example at order twelve (N=6):

| family point | radius | unscaled principal max \(\delta\) | max \(|A_{ij}|\) (interval upper display) | smallest weight (interval lower display) |
|---|---:|---:|---:|---:|
| Lobatto transition | 3.24037035 | 1/792 | 0.255568 | 0.0238095 |
| exterior-16 | 3.02741709 | 2/99 | \(4.1933\,10^5\) | \(4.0152\,10^{-14}\) |
| exterior-65536 | 3.00000708 | 8192/99 | \(1.9091\,10^{27}\) | \(7.5663\,10^{-54}\) |

The most exterior clock in the last row is about \(-17643.81\). All these are exact order twelve despite the very different principal defects; the displayed radius is the mathematical exact-tableau optimum from the theorem, not a prediction for the rounded tableau's stage solver. The extreme point barely improves the radius beyond the floor 3 but involves huge entries and very small quadrature weights. The same trend occurs at all five even orders (for N=2 the extreme tableau's maximum entry is \(5.80\,10^8\), already large).

The aggregate comparisons against the **same-order** Lobatto-transition member, on the matched cases and formats, have the following median error ratios:

| variant | intended truncation (290 comparisons) | coefficient conversion | actual B-residual | native final-stage error to stored method | total final-stage error to true flow |
|---|---:|---:|---:|---:|---:|
| negative | 1.748 | 2.803 | 1.231 | 3.799 | 2.016 |
| near-radau | 0.9966 | 1.504 | 1.188 | 2.125 | 1.048 |
| exterior-16 | 9.714 | 1.468 | 1.450 | 1.679 | 5.101 |
| exterior-65536 | 17.236 | 1.575 | 22.969 | 1.934 | 6.629 |
| higher-order Radau control (not same order) | 0.9966 | 1.646 | 1.208 | 2.102 | 1.003 |

The native/format channels have 1,160 comparisons per variant. Among the 290 intended truncation comparisons, either exterior variant is strictly worse 251 times, tied 24, better 15. For the extreme one, its B-residual is strictly worse 1,108/1,160 times, native final-stage error worse 761/1,160, and true-flow total worse 932/1,160 (186 better, 42 ties). These are descriptive results for the selected parameterized diagnostic ensemble. The intended true-flow ties include polynomial forcing cases where both methods give the same map. The near-Radau total has one unresolved interval comparison; the other aggregate totals separate or tie.

In the **stiff** band the extreme exterior point's median B-residual ratio is 69.70, its native final-stage error ratio 7.81, and total ratio 44.21. In the **small** scaled-generator band its median native final-stage error ratio is slightly below one (0.949), but its intended truncation ratio is about 1,664. The extremely large principal defect makes the ordinary order expansion nonuniform in the family parameter, while the finite native solver may have different cancellation directions. No universal practical optimum is implied.

Within each method, last-stage reconstruction often improves native error over the weighted-slope expression, as in the earlier native study. For the extreme exterior branch 757/1,160 strictly better, 99 tied, 304 worse, median ratio 0.391; for Lobatto 732 better, 110 ties, 318 worse, median 0.361. This is a representation effect on the already computed stages, not a different order or exact method.

The message is specific: the theoretical residual minimax radius measures worst-case response to a *unit* residual in its prescribed norm. A different tableau can generate much larger actual residuals and much larger nonlinear principal discrepancies. Minimizing that radius alone therefore does not optimize actual accuracy, even within this exactly solved mathematical tradeoff.

### Exact scalar-decay check

The pointwise theorem in Section 2 has an independent interval replay on every scalar relaxation scale in this panel. All 160 comparisons of either exterior branch versus the Lobatto transition on scalar relaxation certify strictly worse exact intended decay error; all 80 negative-branch versus higher-order Radau scalar comparisons also certify strictly worse. For each of the five orders, the optimal parameter (4) is enclosed from the exact rational Padé values and the directed exponential reference at eight stiffness scales. The forty enclosures certify \(1<\lambda_*<\lambda_L\) and strict monotonicity across the scales. Representative midpoint displays:

| \(x\) | order 4 optimum \(\lambda_*\) | order 12 optimum \(\lambda_*\) |
|---:|---:|---:|
| 1/256 | 1.000390669 | 1.000150243 |
| 1 | 1.102396428 | 1.038616533 |
| 16 | 2.067304283 | 1.526748686 |
| 256 | 2.470818923 | 2.108592131 |
| \(2^{32}\) | 2.499999998 | 2.166666663 |

Their respective upper limits \(\lambda_L\) are 2.5 and 13/6. The interval widths are saved as exact power-of-two upper bounds, to avoid a tiny nonzero width rounding to zero in a decimal display. The theorem is for scalar decay; the damped rotation, nonnormal and forcing results need not have this pointwise optimum. The exact test-specific parameter shifts with the test scale and does not give an invariant choice among tableaux.

## 5. Replay

Requires Python, SymPy 1.14 and gmpy2 2.3.2, and two sibling packets:
- `rk-lstable-residual-principal-pareto/verify.py`, SHA-256 `5128eb2a223d81670dd9a7f0d98781ab277174e8ece360bff5a9bd30f80d0c9d`;
- `rk-accuracy-implicit-native-stage-solve/native_stage_solve.py`, SHA-256 `84b81248fdf9ee0d8e8c49097621a607881ca923deb2983433f7eb677db512be`.

Run `python -B -u native_frontier.py`. The final `RESULT_JSON` payload is retained in `results.json`; `--full` prints the full stratified tables whose exact deterministic JSON digest appears in the compact file. Sections 1–2 were independently proof-audited. The finite channel comparisons and algebraic root rounding are certified by the exact replay. No raw stage dumps or duplicate source tables are required.
