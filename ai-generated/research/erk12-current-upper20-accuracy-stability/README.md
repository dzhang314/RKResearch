# Accuracy and stability of the current exact 20-stage ERK12 upper witness

We independently evaluate the literal method from [erk12-f9-offmesh-interleaved-repeat-twelve](../erk12-f9-offmesh-interleaved-repeat-twelve/README.md), which proves a real 20-stage explicit tableau of exactly order twelve. This evaluation does not alter that existence theorem or the open 19-stage question. It answers a different question: how numerically attractive is the currently attaining construction?

## Exact coefficient identity and precision

The source method is defined by the uniquely certified root of six rational equations. We start with its already proved interval box of radius \(10^{-66}\), and apply the enclosing Krawczyk map with an exact rational inverse of the midpoint Jacobian. Each new box is checked to lie within the previously certified box. The maximum root radius is reduced first below \(1.343\cdot10^{-116}\), then below \(1.115\cdot10^{-217}\). The original literal chronological construction then gives all physical coefficient intervals with maximum radius below \(2.79\cdot10^{-196}\).

There is one additional exact structural zero needed to decide the binary rounding. In the source reverse construction, the row at \(Y=x\) is solved on the first five nonconstant donors for the features \((Y,Y^2,d,Y^3,Yd)\). A symbolic calculation in structural_zero.py proves that the covector

\[
 \left(-\frac{t^2}{2(t-2)},\frac{3t}{2(t-2)},-t,-\frac1{t-2},1\right)
\]

annihilates the first four donor columns and also the target whenever \(d(y)\) equals the source rational profile \(d_n(y)\). For the actual root the latter identity follows from its exact gate \(m_x=0\). The source certifies that the five donor columns are linearly independent, so the coefficient of the fifth donor is exactly zero. This is the reverse entry \((8,7)\), hence the unaltered physical entry \((14,13)\) (zero-based) after the four source folds. All other zeros are determined by the construction, and nonzero intervals separate their signs. No tiny unresolved number has been rounded to zero by a numerical threshold.

The resulting rigorous coefficient intervals uniquely determine correctly rounded binary-significand q=11,24,53,113,320,384 representations. We independently enclose every rooted-tree weight through grade thirteen using the actual physical tableau. All 7,813 lower-order relative residual intervals contain zero (maximum radius \(1.176\cdot10^{-122}\)), consistent with the source's separate **exact** algebraic order proof. We do not infer exact order from these intervals. All 12,486 grade-thirteen relative residual intervals exclude zero.

## Intrinsic coefficient and stability measures

| Measure | Exact witness profile |
|---|---:|
| Maximum \(|a_{ij}|\) | 46030.51065653 |
| Conventional principal L1 | 0.01279363406 |
| Conventional principal L2 | 0.00178873026 |
| Conventional principal maximum | 0.0008201749791 |
| Relative principal maximum | 5803.6893803 |
| First relative scalar-chain residual | 37.8421625870 |
| Negative-real-axis reach | 3.9875867648232615 |
| Imaginary-axis reach | 0 |
| Left half-disk radius | 0 |
| Tangent-disk radius | 1.9937933824116307 |

The relative residual is \(t!\,\mathbf b^T\boldsymbol{\Phi}_t(A)-1\); the conventional residual divides this by \(t!\sigma(t)\). Full rigorous norm enclosures and exact-format leakage coefficients are in scores.json.gz.

The four stability-region entries above are certified by interval polynomial arithmetic, not a grid plot. The first potentially nonzero even term of \(|R(iy)|^2-1\) occurs at degree fourteen, because the method has order twelve. Its coefficient is \(2(d_{13}-d_{14})\), where \(d_j=[z^j](R(z)-e^z)\), and its strictly positive enclosure is centered at \(1.5370077243\cdot10^{-8}\). Thus every small enough nonzero imaginary argument is unstable, proving zero imaginary reach and half-disk radius.

For the negative-real reach \(L\), strict negativity of the derivative of \(R(-x)\) through an isolated root interval at \(R(-L)=-1\) is certified by all negative Bernstein coefficients on \([0,L_{\rm upper}]\). The endpoint is isolated in a rational interval of width below \(10^{-60}\). Set \(r=L/2\). On the boundary of its tangent disk, use \(z=r(e^{i\theta}-1)\). Expanding \(|R(z)|^2-1\) into the Chebyshev cosine polynomial yields a polynomial in \(x=\cos\theta\) that vanishes at \(x=\pm1\). Its quotient by \(1-x^2\) has all strictly negative Bernstein coefficients on \([-1,1]\); the maximum upper bound is below \(-.9351\). Hence the entire circle is stable, and the maximum modulus principle gives the disk. A larger tangent disk includes an unstable negative-real point immediately beyond the first crossing. This proves the tangent disk radius is exactly \(L/2\). The explicit interval certificate is stability.json.

## Same-step empirical accuracy

Reuse the five independent ODE mechanisms, six initial states and three dyadic step sizes from the already frozen geometric-continuum holdout. The exact-real tableau is compared with the independently reconstructed external Feagin12-nearby (25 stages), Ono12 (25) and QD12 (32). This is one newly measured *internally generated construction*, not a new independent external author pedigree or a new ODE count.

There are 90 additional matched local records, with 13 intended/rounded arithmetic evaluations per record (1,170 MPFR steps), and no unresolved signed predictions. The largest rigorous exact-tableau versus binary320 intended-step discrepancy is below \(1.627\cdot10^{-93}\). The total valid records are 90/90 at binary24 and 53 significand bits. At q=11, only 50/90 pass every stage-validity check: QR 18/18, SPD 8/18, LP 7/18, shallow water 11/18, Vlasov–Poisson 6/18. The intended high-precision methods are all valid on this panel. This is direct evidence of poor finite-precision suitability at low precision, not a failure of the exact order proof.

Median of the per-mechanism median matched error ratios at q=53; the numerator is the 20-stage method in every case:

| Denominator formula | Exact intended truncation | Coefficient storage | Arithmetic | Total increment error |
|---|---:|---:|---:|---:|
| QD12 | 15027× | 82.94× | 1752× | 1522× |
| Feagin12-nearby | 31077× | 537.02× | 1320× | 1229× |
| Ono12 | 3897× | 28.08× | 1293× | 1083× |

These are unnormalized same-step accuracy ratios, not equal-cost adaptive-solver comparisons. In particular, attaining a much smaller stage count does not imply an efficient accurate integrator. One would need a separate step-size and RHS-cost optimization to compare solvers for a specified tolerance.

Among 270 same-order new-versus-prior paired truncation records, conventional L1 no-fit log-ratio skill is .6729 with rank .9074; signed principal contraction .8142/.9704; signed two-grade .9595/.9963. The latter loses some magnitude accuracy compared with smooth comparisons of the ordinary external formulas because severe higher-order and cancellation effects occur at the chosen steps. Among the valid oracle-arithmetic comparisons, max absolute tableau entry ranks all pairs correctly with magnitude skill .93275, while the small-step signed-prefix energy K0 ranks only one third correctly here (.0120 magnitude skill). The path majorant also ranks such extreme pairs correctly. This contrasts with our earlier ordinary-tableau comparisons, in which max entry was unreliable. A severe conditioning outlier is not evidence that max entry should universally rank well-conditioned methods.

The pure storage-perturbation prediction using signed coefficients through grade three remains highly accurate (skill .99997 on valid pairs), while the leading leakage grade/magnitude scalar has skill .2214 and rank .8805 here. Thus coefficient storage, operation-level arithmetic and exact truncation are still separate channels.

The practical result is unambiguous within this frozen panel: the currently proved near-minimal ERK12 construction is an important *existence* witness, but its high coefficients and large principal defects make it numerically inferior to the more conservative external order-twelve formulas. Its positive real/tangent reach alone would not reveal this. The result motivates including accuracy and conditioning alongside stage count and stability geometry, without conflating them into one fitted scalar.
