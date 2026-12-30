# Zero unattained infimum for five-stage fourth-order ERK principal error

The [fifteen-condition family](../erk-five-fifteen-conditions/README.md) gives an exact nonattainment result and a concrete trade-off between truncation error and numerical conditioning.

**Theorem.** Over the real numbers, the infimum of the norm of the fifth-order principal-error coefficient vector over five-stage explicit RK methods of exact order four is zero, for every norm on that vector space. It is never attained. In fact the conclusion holds when the tableaux are required to be rational. Along every sequence approaching this infimum, the maximum absolute tableau coefficient tends to infinity.

## 1. Proof

In the preceding rational family put

\[
 \epsilon\coloneqq 2-5a,\qquad
 a=\frac{2-\epsilon}{5},\qquad z=\frac{1+\epsilon}{1+2\epsilon}.
 \tag{1}
\]

Take positive rational \(\epsilon\) tending to zero. The two exceptional denominator-cleared weights are \(1+\epsilon\) for the fifth-order tall tree and \(1-\epsilon/4\) for the tree consisting of a root with a leaf and a three-vertex tall branch. All other conditions through order five are exact. Both trees have symmetry factor one.

Consequently the conventional principal-error coefficients are \(\epsilon/120\) and \(-\epsilon/120\), with all other entries zero. Under the unscaled normalization the corresponding coefficients are \(\epsilon,-\epsilon/4\). Thus, for instance,

\[
\begin{array}{c|cc}
 &\text{Conventional}&\text{Unscaled}\\
 \ell^1&\epsilon/60&5\epsilon/4\\
 \ell^2&\sqrt2\,\epsilon/120&\sqrt{17}\,\epsilon/4\\
 \ell^\infty&\epsilon/120&\epsilon
\end{array}
\tag{2}
\]

Every norm tends to zero by homogeneity. The classical order-five barrier excludes a zero residual vector in five explicit stages. If a sequence approaching zero had a bounded subsequence of tableaux, a further convergent subsequence would exist in the finite-dimensional coefficient space. Strict lower triangularity as well as every order condition is closed, so its limit would be a five-stage order-five tableau. This contradiction proves divergence of the coefficient norm along every minimizing sequence. The bounded-subsequence argument applies to any fixed finite number of stages whenever an unattained zero infimum exists.

The stability polynomial of our family is

\[
 R_\epsilon(z)=1+z+\frac{z^2}{2!}+
 \frac{z^3}{3!}+\frac{z^4}{4!}+(1+\epsilon)\frac{z^5}{5!}.
 \tag{3}
\]

Its coefficients converge to those of the fifth-order Taylor polynomial despite the divergence of individual tableau coefficients.

## 2. Coefficient growth and a confluence limit

For the explicit family in (1), expansion of the rational formulas gives

\[
 \begin{aligned}
 b_1&=\frac18+O(\epsilon),& b_2&=0,&
 b_3&=\frac{125}{216}+O(\epsilon),\\
 b_4&=\frac1{36\epsilon}+\frac{19}{108}+O(\epsilon),&
 b_5&=-\frac1{36\epsilon}+\frac{13}{108}+O(\epsilon).
 \end{aligned}\tag{4}
\]

The stage matrix remains bounded. In particular its fourth and fifth rows have the same limit \((1,-15/4,15/4,0,0)\), and

\[
 \lim_{\epsilon\to0}\frac{A_{5,:}-A_{4,:}}{\epsilon}
   =(33/4,-135/4,55/2,-1,0).
 \tag{5}
\]

These calculations also follow directly from the constant and first-order coefficients of the integer polynomial numerator data in the Lean certificate. If \(M\) denotes the maximum absolute tableau coefficient, then

\[
 \lim_{\epsilon\to0^+}\epsilon M=\frac1{36},\qquad
 \lim_{\epsilon\to0^+}\epsilon\|\mathbf b\|_1=\frac1{18}.
 \tag{6}
\]

This is an exact trade-off along this family, not a sharp universal rate for all minimizing sequences.

The coincident-stage limit has a meaningful interpretation as a method with a derivative evaluation. For an autonomous smooth vector field \(f\), define

\[
\begin{aligned}
 \mathbf k_1&\coloneqq f(\mathbf y),\\
 \mathbf k_2&\coloneqq f(\mathbf y+4h\mathbf k_1/15),\\
 \mathbf k_3&\coloneqq f(\mathbf y+h(\mathbf k_1/10+3\mathbf k_2/10)),\\
 \mathbf Y_4&\coloneqq\mathbf y+h(\mathbf k_1-15\mathbf k_2/4+15\mathbf k_3/4),\\
 \mathbf k_4&\coloneqq f(\mathbf Y_4).
\end{aligned}\tag{7}
\]

The limiting update is

\[
\begin{aligned}
 \mathbf y_+={}&\mathbf y+
 h(\mathbf k_1/8+125\mathbf k_3/216+8\mathbf k_4/27)\\
 &-\frac{h^2}{36}Df(\mathbf Y_4)
 (33\mathbf k_1/4-135\mathbf k_2/4+55\mathbf k_3/2-\mathbf k_4).
\end{aligned}\tag{8}
\]

For finite \(\epsilon\), rewrite the last two output terms as \((b_4+b_5)\mathbf k_4+(\epsilon b_5)(\mathbf k_5-\mathbf k_4)/\epsilon\). The two stages share the same earlier evaluations. Their stage-value difference divided by \(\epsilon\) converges to \(h\) times the vector in parentheses in (8), by (5). Taking the directional derivative at the shared stage gives (8) by (4). For sufficiently smooth \(f\), replacing the difference quotient by the integral of \(Df\) along the segment between the two stage values also gives a smooth extension to \(\epsilon=0\). The derivatives through degree five in \(h\) therefore inherit the limiting order conditions. The limit method has order five, but is not an ordinary RK tableau: it uses four vector-field evaluations and one Jacobian-vector product. Its stability polynomial is the truncated fifth-order exponential, so its order is exactly five.

## 3. Targeted roundoff experiments

The following one-step test isolates the singular mechanism rather than aiming to represent all ODE workloads. Four analytic test problems (linear decay, Riccati growth, logistic growth, harmonic oscillator) use dyadic \(h,\epsilon\). Coefficients are constructed as exact rationals and then evaluated with mpmath binary significand precisions 16, 24, 53, 113. A 200-bit reference uses the same tableau, separating execution/representation error from exact-arithmetic truncation error. Compare the usual direct weighted sum with the sum/difference evaluation above, with \(b_4+b_5\) rounded from its exact rational value. There are 864 low-precision one-step solves, plus references.

For \(h=2^{-4}\) and 53-bit arithmetic, median absolute one-step errors across the four problems are:

| \(\epsilon\) | Exact-arithmetic truncation error | Arithmetic error, direct | Arithmetic error, difference |
|---|---:|---:|---:|
| \(2^{-4}\) | \(2.80\times10^{-10}\) | \(2.41\times10^{-17}\) | \(2.41\times10^{-17}\) |
| \(2^{-12}\) | \(4.16\times10^{-11}\) | \(1.58\times10^{-16}\) | \(1.89\times10^{-16}\) |
| \(2^{-20}\) | \(4.14\times10^{-11}\) | \(1.16\times10^{-13}\) | \(5.18\times10^{-14}\) |
| \(2^{-28}\) | \(4.14\times10^{-11}\) | \(6.63\times10^{-11}\) | \(2.33\times10^{-11}\) |
| \(2^{-40}\) | \(4.14\times10^{-11}\) | \(4.52\times10^{-8}\) | \(5.73\times10^{-8}\) |

The principal error goes to zero, but the finite-step truncation error plateaus at the limit method's next-order error. Arithmetic error eventually dominates. The difference evaluation can reduce output cancellation but does not eliminate amplification of errors in the two nearly equal stage evaluations. At 24-bit precision it markedly improves the extreme-small-\(\epsilon\) cases, but it is not uniformly superior.

The experiment is not evidence that this family is a good practical high-order method. Rather, it is an exact counterexample to optimizing the principal-error coefficient norm alone without controlling conditioning. The four absolute-stability geometry measures likewise depend only on (3), not on the divergent weights.

## 4. Verification

[PolynomialTreeReplay](../../lean/RKCert/ReviewedNative/PolynomialTreeReplay.lean) reuses the integer polynomial operations and their evaluation lemmas in IntegerPolyRootReplay to certify symbolic elementary weights by checking all polynomial coefficients. [ConfluentFive](../../lean/RKCert/ReviewedNative/ConfluentFive.lean) uses literal integer polynomial numerators, proves that the two denominators do not vanish for \(0<\epsilon<1/10\), and checks all reviewed rooted-tree presentations through order five. Its arbitrary-small-defect theorem quantifies over every positive real tolerance and its unattained theorem invokes the existing order-five lower bound. The arbitrary-small-defect theorem in fact works over every ordered field, including the rationals. The same module proves the exact last-weight formula and the divergence bound \(\epsilon|b_5|\ge1/72\) for \(0<\epsilon<1/10\). The general real compactness argument, sharper asymptotic formulas, and derivative-method limit above are written proofs.

Run python3 -B experiment.py to regenerate experiment.json, which records the median errors and the distance to (8) at all tested parameters. The rational tableaus use the shared constructor from the preceding fifteen-condition family. No numerical optimization is used for the existence theorem.

The seven audited declarations pass Lean 4.34.1, 4.36.0, and 4.37.1 using standard foundational axioms only. The independent check_data.py compares 37 exact dyadic tableaux against the Lean polynomial numerator data, and verifies the confluent coefficients by exact rational arithmetic on their constant and first-order terms.
