# Nonlinear implicit stage solves: certified branches, stopping tolerances, and attainable residual floors

This supplement to `../rk-accuracy-implicit-native-stage-solve/` tests actual nonlinear scalar-stage iteration and a finite-format obstruction to small stage residuals. It is deliberately a controlled monotonicity diagnostic, not a new independent application census or an equal-work comparison of production nonlinear solvers. The mathematical stage-residual inequalities are in `../rk-implicit-stage-residual-minimax/` and `../rk-explicit-first-stage-residual-minimax/`.

## 1. Exact intended and stored methods, genuine native Newton iteration

The five methods are implicit Euler (ordinary order 1), implicit midpoint, L-stable SDIRK2, trapezoid, and TR-BDF2 (all order 2). The last two have an explicit first stage. In TR-BDF2 the common implicit diagonal is \(1-\sqrt2/2\), its second row is \((\gamma,\gamma,0)\), and its final row and weights are \(((1-\gamma)/2,(1-\gamma)/2,\gamma)\). All nine paid ordinary rooted-tree conditions and a failing next condition are checked exactly. The intended coefficient field is quadratic or rational. Its coefficients and clocks are rounded once to 11, 24, 53 or 113 binary significand bits of MPFR, using the independently checked exact conversion from the parent packet. The exponent range is wide; this is not a hardware underflow/overflow test.

We use one step with \(h=1,t=0\), through 56 diagnostic cases:
- 32 scalar monotone cubic decays \(y'=-a y^3\), eight stiffness values \(a=2^{-8},1/4,1,4,16,256,2^{16},2^{32}\), four signed/small/large dyadic initial values;
- 24 shifted cubic decays \(y'=-a(y-g(t))^3+g'(t)\), the same eight stiffnesses, three initial values (including the exact forcing curve), with \(g(t)=3/4-t/2+(3/8)t^2+t^3/4\).

The first flow is a special unshifted case of the second. These are parameterized tests, not 56 independent model structures. The exact solution is
\[
 u(t)=g(t)+\frac{y_0-g(0)}{\sqrt{1+2at(y_0-g(0))^2}}
\tag{1}
\]
with \(g=0\) in the unshifted case.

At each strictly positive-diagonal stage, once its predecessors are fixed, the scalar stage equation for \(w=Y_i-g(c_i)\) reduces to
\[
 w+K w^3=V,\qquad
 K=a a_{ii}>0,\quad
 V=y+\sum_{j<i}a_{ij} f(c_j,Y_j)+a_{ii}g'(c_i)-g(c_i).
\tag{2}
\]
The left side is strictly increasing and onto the real line, so each stage has a unique root and the full triangular method has a unique exact solution, even at severe stiffness. For the exact reference on either the intended or stored tableau, recursively enclose the coefficients, previous slopes, K and V. The real root in (2) is increasing in V; it decreases with K when the root is positive, and increases with K when the root is negative. This gives rigorous endpoint brackets for an interval of K,V, reducing each scalar reference root to exact rational bisection on \(x+Kx^3=|V|\), for x≥0. Start from an integer upper bound at least |V| and stop with absolute interval width at most \(2^{-640}\), detecting exact roots along the way. The slope is then enclosed using the *shifted* root so no subtraction uncertainty is hidden. The interval reference output is the weighted slope expression, intersected with the final-stage enclosure for a stiffly accurate tableau.

The true-flow square root in (1) uses an independent integer-square-root enclosure of width \(2^{-640}\) at its exact rational argument. Root and coefficient interval arithmetic is exact rational arithmetic throughout. Its final maximum recorded widths across the entire panel are \(4.1544\,10^{-187}\) (intended output), \(4.1564\,10^{-187}\) (stored output and stages). These decimal widths are only display conversions of computed rational bounds.

### Three different ways of obtaining target-format stages

- **Loose native Newton:** assemble each stage's V,K and evaluate a safeguarded scalar Newton iteration at q-bit precision, with native stopping threshold \(2^{-\lfloor q/2\rfloor}\max(1,|V|)\).
- **Tight native Newton:** same program but native threshold \(2^{-(q+1)}\max(1,|V|)\).
- **Oracle stages:** individually correctly round each exact stored-method stage enclosure to q bits, verifying that its two enclosure endpoints give the same rounded value. This is an idealized stage-value control, **not** a practical solver and not a residual-minimizing stage vector.

The actual Newton iterations use only target-precision operations and native residual signs. Initialize a sign-adjusted bracket on \([0,|V|]\), attempt a Newton step, and fall back to its midpoint when the step is outside the current bracket. A stagnated grid is separately marked; its best native residual among the remaining candidates is retained. The native bracket is not treated as a rigorous exact-equation enclosure. There is an iteration cap (q+128), and no claim is made that a native residual test certifies the exact residual. The independent exact rational reference, not native Newton, determines errors. The explicit first stage's *value* is exact; its rounded slope arithmetic is still included in the next stages' residuals and in output arithmetic.

For all policies the native output expressions are direct weighted slopes, stage-value reconstruction, and their native midpoint average. Except for implicit midpoint the listed methods are stiffly accurate, so stage reconstruction is the already computed last stage. For midpoint it is \(2Y_1-y\). The same exact four signed channels as in the linear packet are enclosed: intended truncation, coefficient conversion, mathematical stage-solve error, and output arithmetic. For any native stage vector its actual residual is an exact rational number at each stage, evaluated with the **exact stored** coefficients, exact stored clocks, and exact polynomial RHS. The identity \(y_{\rm stage}-y_b=\ell^\top r_I\) is checked exactly (including the removed explicit first stage). The output-arithmetic term is also exact rational. A full zero stage residual implies the exact stored branch, by triangular monotonicity; in that event the stored output interval is collapsed to the exact point. Other comparisons of error magnitudes are made only on disjoint squared-error interval bounds, or exact ties from identical mathematical/native outputs (or equal point magnitudes). No unseparated strict comparisons are asserted. Ratios use display midpoints of narrow interval squared magnitudes, conditional on nonzero displayed baselines; they are descriptive.

## 2. Exact attainability of a stage residual at a fixed precision

For a monotone scalar stage equation (2), once the predecessors and the stored tableau are fixed, define the attainable exact value-residual floor in the target format \(\mathcal F_q\) by
\[
 m_q\coloneqq\min_{Y\in\mathcal F_q}
   \big| (Y-g(c_i))+K(Y-g(c_i))^3 - V\big| .
\tag{3}
\]
This is conditional on the fixed previous representable stages, not a simultaneous optimization of the whole RK scheme. In the tested range the unique real root lies inside the exponent range. If it is representable, the floor is zero. Otherwise the floor is the smaller of the two exact residual magnitudes at the adjacent representable values directly below and above the root. This follows from strict monotonicity on each side of the root; no search over all floating-point numbers is required. For a nonzero finite root outside clipping/subnormal issues, directed rounding of a sufficiently narrow independent exact-root enclosure identifies those two adjacent values. If the bracket straddles an exactly representable root, the exact rational stage equation at the candidate verifies it. The code explicitly performs these checks and verifies that the actual residual is never smaller than the floor.

This floor is not the same as rounding the exact root to its nearest value, nor is it an intrinsic tableau score. It captures a precise obstruction to a raw stage-residual stopping threshold in a specified arithmetic and conditional problem. If the exact-stage derivative is bounded below by \(d>0\) and above by D on the adjacent interval, the minimum residual lies between d and D times the distance from the root to the closer adjacent value, by the mean value theorem. In a stiff equation d may be large even when the state grid is fine. For the nonlinear test, the root equation derivative is \(1+3K(Y-g)^2\).

For the tight-solver and oracle-stage controls, recompute (3) at every implicit stage using its own actual **fixed** previous stages and exact stored equation. In particular compare the exact floor against the exact-equation counterpart of the native tight tolerance,
\[
                  2^{-(q+1)}\max(1,|V_{\rm exact}|).
\]
If the floor exceeds this number, no q-bit stage value can meet that exact residual criterion for those predecessors. The native equation used in Newton may nevertheless report that its own computed residual meets the threshold, because its assembled K,V and its residual evaluation are rounded. This is a direct, exact distinction, not a failure of a mathematical residual stopping theorem.

## 3. Results

There are 1,120 method/format/case combinations per stage policy, 3,360 attempted and completed solves, and 10,080 output programs. No oracle rounding remained unresolved, no native output was nonfinite, and no iteration reached the cap. The exact reconstruction and signed output-channel identities passed 3,360 and 10,080 times respectively; 44 solves have true zero residual at every stage.

Each iterative policy involved 1,568 implicit stage solves, in addition to 448 trivial explicit stages. Loose Newton: 1,564 native residual successes and four direct zero-root solutions, median four iterations on the implicit stages. Tight Newton: 1,258 native residual successes, 306 stagnations, four direct solutions, median five iterations. Maximum iteration counts were 61 and 141 respectively. All 1,120 oracle-stage vectors were correctly rounded. The actual tight solver agrees exactly with the oracle stage vector in 702/1,120 complete steps; loose Newton does so in 83/1,120.

The active accretivity guard passes exactly on all 20 stored method/format combinations of this panel. We verify the problem-conditioned nonlinear midpoint bound from the previous mathematical theorem on every actual residual for which the averaged derivative metric is positive. For the cubic shifted state, the exact averaged negative derivative between the approximate and exact stage values is
\[
 D_i=a(\widehat w_i^2+\widehat w_i w_i+w_i^2).
\]
It is enclosed as \(a[(\widehat w_i+w_i/2)^2+3w_i^2/4]\), avoiding signed cancellation in the lower bound. Then, for the midpoint's mathematical stage-solve error \(E_{\rm mid}\), the exact theorem predicts
\[
   4 E_{\rm mid}^2
       \le\left(\sum_{i\in I}\frac{\ell_i^2}{b_iD_i}\right)
                         \left(\sum_{i\in I} b_iD_i r_i^2\right).
\tag{4}
\]
An interval comparison establishes (4) on 3,348 cases; in the remaining 12 the positive lower bound on \(D_i\) is unavailable and the guarded theorem is not used. There are no contradicted or inconclusive inequalities among the 3,348 guarded checks. Equation (4) is a problem-conditioned derivative-weighted norm statement, not a fixed method score.

### A raw tight residual threshold often cannot be attained

The exact conditional floor calculation covers 1,568 implicit stages per tight and oracle policy (3,136 floor checks):

| conditional result | tight actual stages | correctly rounded oracle stages |
|---|---:|---:|
| actual residual equals its exact conditional minimum | 1110 | 1412 |
| exact floor itself exceeds exact counterpart of tight tolerance | 590 | 591 |
| actual exact residual exceeds this tolerance | 750 | 640 |
| native Newton reports residual met although exact floor exceeds exact tolerance | 318 | not a Newton solver |

For nonzero floors the median actual/floor ratio is exactly one in both policies, but maxima are about \(2.66\,10^9\) and \(1.98\,10^9\). A large ratio can be caused by a very small attainable floor; it is not a direct absolute-error statistic. The conditional predecessors differ across policies, so the floor rows should not be interpreted as comparisons of identical conditional equations. In particular correctly rounding the exact full method's stages does not necessarily minimize each later conditional residual after the earlier stages are rounded. Passing the specified native residual test alone is therefore not a certificate for its exact-equation counterpart, even in this simple scalar monotone problem.

### Iteration tolerance, output representation and the true solution

Tight versus loose native Newton, on the same output program and measured against the exact stored method:
- weighted slopes: 911 better, 194 tied, 15 worse; median displayed magnitude ratio 0.00183;
- stage reconstruction: 984 better, 128 tied, 8 worse; ratio 0.000607;
- midpoint: 961 better, 142 tied, 17 worse; ratio 0.000865.

This improvement is distinct from changing the mathematical output representation. Reconstruction versus weighted slopes gives:

| stage policy | better / tied / worse native error to stored method | median ratio |
|---|---:|---:|
| loose Newton | 567 / 52 / 501 | approximately 1 |
| tight Newton | 502 / 410 / 208 | 1 |
| oracle stages | 613 / 451 / 56 | 0.6584 |

The stiffness stratification is much stronger. In the tight stiff unshifted block, reconstruction wins 194/240 native comparisons, ties 14 and loses 32, with median ratio 0.07484; tight stiff forced block 147/180 wins, 18 ties, 15 losses, ratio 0.03387. With the correctly rounded stage oracle, the corresponding counts are 223 wins /17 ties /0 losses (median 0.004309) and 160 /20 /0 (median 0.008521). In small-step blocks reconstruction is often neutral or worse, especially under a loose stopping tolerance. This corroborates the distinct small-step/stiff-limit mechanisms for actual nonlinear stage solves; the numerical results do not identify a universal best output expression.

Absolute residuals may still be large even for oracle-rounded stages in severe stiffness. For the forced stiff block the maximum exact value-residual magnitude divided by |y| is about \(1.49\,10^6\) with the oracle stages. The largest stage-reconstructed native error relative to the exact stored method is only 0.001709 in the same block, whereas its weighted slope counterpart reaches about \(2.10\,10^6\). These are extreme stress-test maxima, not population statements or the assertion that both maxima occur on the same method. The direct slope computes a strongly state-sensitive derivative; the final-stage output does not need that derivative evaluation.

Finally, the total endpoint error relative to the actual ODE flow need not improve. Truncation is strictly the largest individual channel in 1,048/1,120 tight reconstruction runs and 1,020/1,120 tight weighted runs. Tight reconstruction versus tight weighted true-flow comparisons are 361 better, 410 tied, 349 worse. The difference between ordinary truncation, coefficient conversion, stage solve, and output arithmetic remains essential. A better solve or residual representation alone does not select a higher-accuracy method.

## 4. Replay

Requires the sibling `rk-accuracy-implicit-native-stage-solve/native_stage_solve.py` (SHA-256 `84b81248fdf9ee0d8e8c49097621a607881ca923deb2983433f7eb677db512be`), Python and gmpy2 2.3.2. Run:

    python -B -u native_nonlinear_solve.py

The `RESULT_JSON` payload in the final line before PASS is stored in `results.json`. Use `--full` to print the full stratified tables; their deterministic digest appears in the compact results. No external dataset, numerical RK reference, or random selection is required. The algebra, native arithmetic path, interval classifications, and conditional residual minima are reproducible; decimal magnitudes/ratios are display summaries.
