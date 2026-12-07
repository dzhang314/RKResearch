# Actual implicit-stage residual and output arithmetic: exact-channel MPFR replay

This is a deliberately controlled implementation study following the separate theorem in `../rk-implicit-stage-residual-minimax/`. It does **not** add 122 independent ODE structures to the application census. The model types and their parameter/initial-state variations are stress tests of the same five familiar generator mechanisms. The purpose is to see whether the exact stage-residual tradeoff matters for a specified numerical stage solver, and where it does not.

## 1. Design and exact error separation

Seven independently reconstructed ordinary methods:
- Implicit Euler (one stage, order one);
- implicit midpoint, two-stage Lobatto IIIC, and L-stable two-stage SDIRK with diagonal \(1-\sqrt2/2\) (order two);
- two-stage Radau IIA (order three);
- two-stage Gauss (order four);
- three-stage Radau IIA (order five).

The script constructs collocation tables by integrating exact Lagrange basis polynomials on the exact algebraic nodes, and checks all 36 paid rooted-tree conditions and a failing next condition for each method. It uses exact rational arithmetic and exact quadratic-field arithmetic \(a+b\sqrt D\) for all intended and stored step maps. Every coefficient is converted once to \(q=11,24,53,113\) bits of MPFR round-to-nearest, with independently stored intended row-sum clocks. An integer-square-root bracket of width \(2^{-768}\) certifies the same native rounded value at both ends for each intended algebraic coefficient. This is binary significand precision with MPFR's wide exponent range, not a hardware overflow/subnormal experiment.

All tests take one step with \(h=1,t=0\); scales in the vector fields vary over the listed ranges. The native solver forms the entire real stage-value block system \(I-A\otimes J\), assembles its forcing right-hand side, and uses scalar Gaussian elimination with partial pivoting and sequential sums at the target precision. This common dense solver is intentionally held fixed across methods; it is not an optimized DIRK or collocation production solver. For a forced row, the native RHS used in the output is evaluated as a stiff difference rather than separately expanding the forcing, while the assembled linear solve uses the expanded forcing. Their exact mathematical equality is checked through the exact residual identities. This choice makes the measured stage residual include both assembly and factorization arithmetic. It is specified rather than hidden as an intrinsic method property.

The five test mechanisms and counts are:
- **32 scalar relaxations:** \(y'=-a y\), \(a\) from \(2^{-8}\) to \(2^{32}\), four signed/dyadic input states.
- **56 damped rotations:** \(y'=Jy\), \(J=\left(\begin{smallmatrix}-a&-\omega\\\omega&-a\end{smallmatrix}\right)\), four dampings and seven frequencies, including \(\omega=5/2\) near the Radau-IIA2 minimax certificate's active imaginary frequency and \(\omega=2^{16}\); two initial vectors.
- **16 nonnormal generators:** \(J=\left(\begin{smallmatrix}-a&k\\0&-1\end{smallmatrix}\right)\), \(a\in\{1,4,256,2^{16}\}\), two coupling scales and two initial vectors.
- **12 forced relaxations:** \(y'=-a(y-g(t))+g'(t)\), \(g(t)=3/4-t/2+(3/8)t^2+t^3/4\), six stiffness values and two initial conditions (one exactly on the forcing curve). This is a scalar forced mathematical test, not an application-population claim.
- **6 mixed-scale diagonal generators:** \(J=\operatorname{diag}(-1,-a)\), three stiffness values and initial component scale ratios \(2^{24}\) and \(2^{-24}\).

The small/medium/stiff labels are diagnostic thresholds on the maximum magnitude of an entry of the scaled generator: at most \(1/4\), between \(1/4\) and 256, and at least 256. The bands are not stability classifications of all the methods. True-flow references use the exact elementary formulas for these systems. Every required exponential/trigonometric value is enclosed by MPFR at 768 bits with downward/upward rounding; \(e^{-a}\) for \(a\ge768\) is bounded by \([0,2^{-768}]\) using \(e>2\). The remaining algebra on these endpoint intervals is exact rational arithmetic. There is no high-precision RK reference or shared numerical integration error.

### Output programs and channels

For the stored tableau, put \(\ell^\top=b^\top A^{-1}\) and compute the exact stage residual of the *native* stage values:
\[
 r_i\coloneqq\widehat Y_i-y-\sum_j a_{ij}f(c_j,\widehat Y_j).
\tag{1}
\]
Use three mathematical output representations in every case:
\[
 \begin{split}
  v_{\rm weighted}&\coloneqq y+\sum_i b_i f(c_i,\widehat Y_i),\\
  v_{\rm stage}&\coloneqq(1-\ell^\top\mathbf1)y+\ell^\top\widehat Y,\\
  v_{\rm midpoint}&\coloneqq\tfrac12(v_{\rm weighted}+v_{\rm stage}).
 \end{split}\tag{2}
\]
For stiffly accurate methods, the second is simply the computed final stage, with no extra output arithmetic. For other methods, the exact reconstruction coefficients are rounded once to the target precision for the native stage-output program. The native midpoint averages the two already computed native outputs. Thus reconstruction-coefficient conversion is explicitly part of *output* arithmetic, not a change to the stored original tableau.

For Radau IIA2 also test the full-left-half-plane optimal correction \(\mu=(3/4,1/2)\), in two materially different native programs:
- `lhp-affine`: evaluate \((1-\mu^\top\mathbf1)y+\mu^\top\widehat Y+(b^\top-\mu^\top A)\widehat f\), converting the affine coefficients of the stored tableau once at the target precision;
- `lhp-residual`: compute the native weighted output plus \(\mu^\top\widehat r\), recomputing \(\widehat r\) at the same precision.

Both implement the same mathematical output correction. Their different native arithmetic is allowed to produce different results.

Let \(u\) be the exact-flow endpoint, \(v^*\) the exact intended-tableau step, \(v^q\) the exact stored-tableau step, \(v_\mu\) the exact mathematical output from the native approximate stages, and \(\widehat v_\mu\) its native implementation. The signed identity
\[
 \widehat v_\mu-u
   =\underbrace{(v^*-u)}_{\rm truncation}
   +\underbrace{(v^q-v^*)}_{\rm coefficient\ conversion}
   +\underbrace{(v_\mu-v^q)}_{\rm stage\ solve}
   +\underbrace{(\widehat v_\mu-v_\mu)}_{\rm output\ arithmetic}
\tag{3}
\]
is checked exact algebraically (the true-flow component is enclosed). We also use the *native error to the exact stored method*, namely the sum of the last two signed terms, to avoid attributing a tableau's truncation error to its implementation. Magnitudes use the stated Euclidean coordinates, divided by \(\|y\|_2\) for the initial state \(y\); there is no scaling-invariance claim across coordinate changes. Magnitudes of the exact channels do not add as scalars.

For the scalar/normal block cases we check the exact residual transfer operator and its weighted input norm, \(B=\operatorname{diag}(b_i)\), on every actual residual. For the rounded tableaux with \(BA+A^\top B\succeq0\), the negative-real midpoint theorem's exact norm bound is checked on each corresponding scalar/diagonal operator. The nonnormal cases check the exact residual transfer identity, not an imported negative-axis norm bound. All comparison counts of the stored-method and stage-solve errors use exact rational squared norms. The true-flow comparison is made only when its squared-norm enclosures separate strictly, apart from exactly identical native output vectors (ties). Overlapping intervals are unresolved rather than guessed.

## 2. Results

All 3,416 attempted method/format/case combinations completed, with no singular pivot or nonfinite native output. There are 11,224 output programs, all with exact signed-channel and transfer checks. The ordinary conditions, exact stage residual, stage-reconstruction identity, and normal-operator bound give respectively 36, 3,416, 3,416, and 9,752 checks. The negative-real midpoint bound was also checked on 1,200 rounded normal cases with the exact accretivity guard. Twenty-four of the 28 method/format combinations pass that guard; the others are not silently treated as accretive.

### Residual propagation can matter dramatically, but not at every step scale

Aggregate descriptive comparisons against the native weighted-slope program, over this **parameterized one-step panel**:

| alternative | better / tied / worse stage-solve error | median stage-solve ratio | better / tied / worse native error to stored method | median native ratio |
|---|---:|---:|---:|---:|
| stage reconstruction | 2432 / 103 / 881 | 0.18492 | 2277 / 504 / 635 | 0.29602 |
| midpoint output | 2640 / 103 / 673 | 0.50001 | 2227 / 871 / 318 | 0.53194 |
| Radau2 LHP affine (488 cases) | 308 / 0 / 180 | 0.67318 | 277 / 67 / 144 | 0.74989 |
| Radau2 LHP recomputed residual (same 488) | 308 / 0 / 180 | 0.67318 | 250 / 89 / 149 | 0.99390 |

The reported medians are ratios of magnitudes over cases with nonzero weighted baseline error, including zero alternatives. They are not ratios of separately averaged errors.

The scale dependence in the exact stage-solve channel is large. For stage reconstruction divided by weighted slopes:
- small scalar relaxation median ratio **24.64**, only 8/224 strictly better, 213 worse and 3 tied;
- stiff scalar relaxation median **\(3.3225\times10^{-5}\)**, 319 better, 17 tied and none worse;
- stiff damped rotation median **\(3.3307\times10^{-4}\)**, all 448 strictly better;
- stiff forced relaxation median **\(3.0518\times10^{-5}\)**, 167 better, one worse.
This is the exact mathematical response from the *same* native stages, before the output arithmetic. It agrees qualitatively with the vanishing weighted-output response at small steps and the vanishing reconstruction response at large scaled frequencies. The observed residual directions are not selected adversarially and need not reach the theoretical minimax norm.

The output arithmetic changes the picture. In the stiff forced panel, stage reconstruction is strictly better than weighted slopes in 167/168 native comparisons, one tie. At \(a=2^{32},\,y_0=3/4,\,q=11\), the weighted SDIRK2 program's error relative to the exact stored method, divided by \(|y_0|\), reaches \(1.6383988\times10^6\). The largest such normalized stage-reconstruction error in the entire 168-case stiff forced block is only \(0.00260417\) (Radau IIA3 at the same stiffness/input/precision). These are extremes of a selected severe stress block: a direct stiff slope multiplies a small error in a stage value by a huge generator coefficient, whereas the last-stage formula need not. They are not general method ranking statistics.

The full-half-plane minimax correction does not automatically beat the stage reconstruction for realized residuals. On all 488 Radau IIA2 cases, its affine implementation beats the stage formula's native error only 97 times, ties 45, and is worse 346 times. On the 64 stiff rotation cases it is worse all 64 times. This does not contradict the theorem: the minimax objective includes the small-step end and every residual direction, while stage reconstruction nearly annihilates the stiff-end residual response. The affine and recomputed-residual programs give identical exact solver-error comparisons and markedly different native comparisons, highlighting why the output expression matters.

### Accuracy relative to the exact flow remains a different question

For stage reconstruction versus weighted slopes, the total true-flow counts are 1,486 better, 504 tied, 1,425 worse, one unresolved. For midpoint versus weighted slopes: 1,305 better, 871 tied, 1,240 worse. The nearly balanced total rankings are unsurprising at these single-step scales. The truncation channel is strictly the largest of the four individual channel magnitudes in 3,114/3,416 weighted runs and 3,230/3,416 reconstruction runs. (This statement compares channel norms, not the norm of their sum.) Therefore neither the residual minimax theorem nor an improvement in the native stored-method channel justifies a universal accuracy claim. It does justify separating native stage-solver/output conditioning from ordinary principal truncation error and from coefficient quantization.

The result is a controlled comparison, not a population inference or equal-work comparison of nonlinear/stiff solvers. It uses only one linear stage solver, known analytical reference flows, and specified coordinate, arithmetic, and weighting conventions. Nonlinear iteration error, a problem-dependent stopping rule, adaptivity, and propagation over a long trajectory require separate tests.

## 3. Replay

Requires Python and gmpy2 2.3.2 (MPFR). Run:

    python -B -u native_stage_solve.py

The final `RESULT_JSON` line is stored as `results.json`. Run with `--full` for the complete stratified comparison and magnitude tables; their deterministic JSON SHA-256 is recorded in `results.json` without archiving repeated raw case volumes. The display-only square roots/medians in the digest are computed by a fixed 64-bit MPFR square root before conversion to binary64; all classification and algebraic assertions are exact. The run has no external data dependency.
