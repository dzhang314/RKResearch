# Analytic functions in a bounded global Newton-coordinate RK implementation

The global confluent Newton implementation has so far evaluated rational operations and positive square roots. We extend the same exact derivative-access RK maps to exponentials, logarithms and simultaneous sines/cosines. The construction uses scalar-function divided differences in the algebra of stage input values. It does not recover small differences by dividing rounded function samples by small clock differences.

**Result.** For each fixed weighted-mean split and fixed finite analytic expression for the right-hand side, the global scaled Newton implementation has bounded operations as the step tends to zero, including the elementary functions above. On compact state sets with positive margins for logarithms, positive square roots and nonzero denominators, its increment implementation error is \(O(hu)\) in an ideal broad-exponent scalar arithmetic with unit roundoff \(u\), correctly rounded elementary primitives, and no range loss. The constant can depend on the order, expression and domain. The monotone logarithm expansion and the entire-function series have explicit truncation bounds rather than a fixed polynomial degree.

This concerns the same lifted derivative-access methods, not ordinary black-box Runge–Kutta stages. It also does not assert that changing basis improves every computation: the experiments find a benefit for the balanced order-16 method at moderate steps, and near ties or some losses elsewhere, with more scalar work.

## 1. A finite functional calculus in the stage algebra

Use the global confluent Newton algebra from the preceding packet. For a fixed list of clocks \(d_0,\ldots,d_{p-1}\), put
\[
 N_j(t)\coloneqq\prod_{i<j}(t-d_i),\qquad
 \mathcal A\coloneqq\mathbb R[t]/(N_p(t)).
\]
For the weighted-mean split the list is \(q\) copies of zero, the middle clock, and \(s\) copies of one, with \(q+s+1=p\). The scaled basis is \(\widetilde N_j=h^{\ell_j}N_j\), where \(\ell_j=\min(j,q+1)\), for positive step \(h\). The span of basis elements with index at least \(j\) is the ideal of multiples of \(N_j\) in \(\mathcal A\). This gives causal prefix arithmetic.

Take any element \(v\in\mathcal A\) and let
\[
 \lambda_i\coloneqq v(d_i),\qquad P_k(v)\coloneqq\prod_{j<k}(v-\lambda_j).
\]
These scalar values are well-defined even at repeated clocks. Each factor \(v(t)-v(d_j)\) is divisible by \(t-d_j\), so \(P_k(v)\) belongs to the suffix ideal at \(k\). In particular \(P_p(v)=0\). For any scalar analytic function \(f\) defined on a neighborhood of these values and the needed local branches,
\[
 \boxed{ f(v)=\sum_{k=0}^{p-1} f[\lambda_0,\ldots,\lambda_k]P_k(v). }
 \tag{1}
\]
The divided differences in (1) include their confluent values. To prove (1), take the Hermite interpolation polynomial of \(f\) at the list of values \(\lambda_i\). At every distinct stage clock \(d\) of multiplicity \(m\), the interpolant agrees with the derivatives of \(f\) at \(v(d)\) to at least order \(m-1\). If two different clocks have the same value, the interpolation multiplicity of that value only increases. The chain rule therefore gives the same Taylor coefficients of the two compositions through order \(m-1\) at \(d\). They represent the same element of the confluent algebra. This proves (1) without assuming distinct values or distinct clocks.

### Causal evaluation without small denominators

Write \(M_{ij}\) for the coefficient of \(\widetilde N_i\) in \(v\widetilde N_j\). The preceding fast multiplication algorithm gives its row at each successive stage. It is a lower-triangular matrix with \(M_{ii}=\lambda_i\): evaluating after multiplying by \(\widetilde N_i\) modulo the next clock factor multiplies the leading suffix coefficient by \(v(d_i)\).

Let \(P_{k,i}\) denote the coefficient of \(\widetilde N_i\) in \(P_k(v)\). Then \(P_{k,i}=0\) for \(i<k\) and \(P_{0,i}=1\) for \(i=0\), zero otherwise. Multiplying successively by \(v-\lambda_{k-1}\) gives at row \(i\)
\[
 P_{k,i}=(\lambda_i-\lambda_{k-1})P_{k-1,i}
             +\sum_{j=k-1}^{i-1}M_{ij}P_{k-1,j},\qquad 1\le k\le i .
 \tag{2}
\]
The terms in the sum are already available before evaluating row \(i\); within that row (2) proceeds in increasing \(k\). The scalar function coefficient is then \(\sum_{k=0}^i f[\lambda_0,\ldots,\lambda_k]P_{k,i}\). No division by a clock or value difference occurs in (2), including a coincident value. The full product recurrence is \(O(p^3)\) scalar operations per elementary-function occurrence before exploiting zeros, in addition to building the scalar divided differences. It replaces a potentially singular divided-difference computation in the physical evaluation basis.

## 2. Computing the scalar divided differences

For arguments \(w_0,\ldots,w_k\), denote the complete homogeneous symmetric polynomial of degree \(m\) by
\[
 H_m(w_0,\ldots,w_k)\coloneqq
   \sum_{i_0+\cdots+i_k=m}w_0^{i_0}\cdots w_k^{i_k}.
\]
The coefficient of \(z^m\) in \(\prod_j(1-w_jz)^{-1}\) is \(H_m\). Thus the sequence through degree \(L\) is computed from \((1,0,\ldots,0)\) by multiplying by each geometric series: for each \(w_j\), update in increasing \(m\) by \(H_m\leftarrow H_m+w_j H_{m-1}\). This is \(O((k+1)L)\) scalar work. In particular
\[
 |H_m(w)|\le\binom{m+k}{k}\rho^m\quad\text{when }\max_i|w_i|\le\rho .
 \tag{3}
\]
The divided difference of the monomial \(t^{k+m}\) at \(k+1\) arguments is \(H_m\). One algebraic proof compares the ordinary divided difference recursions via the geometric generating function; the polynomial identity then holds at repeated nodes as well. Applying this monomial identity to convergent Taylor expansions gives the following formulas.

### Exponential and trigonometric functions

Set \(x=\lambda_0\), \(w_j=\lambda_j-x\). For \(f=\exp,\sin,\cos\),
\[
 f[\lambda_0,\ldots,\lambda_k]
   =\sum_{m=0}^{\infty}\frac{f^{(k+m)}(x)}{(k+m)!}H_m(w).
 \tag{4}
\]
The formulas have entire convergence in the values, with repeated values allowed. The exponential needs one evaluation \(\exp(x)\) for the entire occurrence; simultaneous trigonometric evaluation likewise needs just one \(\sin(x),\cos(x)\) pair and uses the four periodic derivative pairs.

By (3), after extracting \(e^x/k!\) for the exponential, or using \(1/k!\) as a common absolute trigonometric scale, the omitted tail beyond \(m=L\) is bounded by
\[
 \frac{\rho^{L+1}}{(L+1)!}\frac1{1-\rho/(L+2)},
 \qquad \rho<L+2.
 \tag{5}
\]
This is a bound by the first omitted term times a geometric tail; the ratios of successive positive majorants decrease.

### Positive logarithm: a cancellation-free expansion

Require all \(\lambda_j>0\), and choose the largest value \(x=\max_j\lambda_j\). Set \(w_j=(x-\lambda_j)/x\). These numbers lie in \([0,1)\). For \(k\ge1\),
\[
 \boxed{\log[\lambda_0,\ldots,\lambda_k]
  =\frac{(-1)^{k-1}}{k x^k}
       \sum_{m=0}^{\infty}\frac{k}{m+k}H_m(w).}
 \tag{6}
\]
This follows from the Taylor series of \(\log(x)+\log(1+(t-x)/x)\); the factor \((-1)^m\) from the argument offsets cancels the alternating sign of its Taylor coefficients. All terms inside the sum are nonnegative. Centering at the largest positive value rather than the midpoint is important for avoiding cancellation among the terms. The degree-zero divided difference is simply the primitive \(\log(\lambda_0)\).

After extracting \(1/(kx^k)\), the tail is bounded by
\[
 \binom{L+k}{k-1}\rho^{L+1}
       \frac1{1-\rho(L+k+1)/(L+2)},
 \quad \rho(L+k+1)<L+2,
 \tag{7}
\]
where \(\rho\) bounds the maximum \(w_j\). Indeed \(\frac{k}{m+k}\binom{m+k}{k}=\binom{m+k-1}{k-1}\), and the ratio of consecutive majorants is \(\rho(m+k)/(m+1)\), nonincreasing for \(k\ge1\). A large positive value ratio makes this series expensive; the prototype has an explicitly reported work guard. It is not intended as a fast general-purpose logarithm algorithm for arbitrarily wide intervals.

### Truncation rule and roundoff

For each coefficient choose the first \(L\) at which the corresponding bound (5) or (7) is no greater than the unit roundoff \(u=2^{-b}\) for significand precision \(b\). The code takes a dyadic upper bound on the maximum exact offset formed from the stored scalar node values. For radii below one it uses a complement dyadic bound if the next power of two would equal one. All tests of the scalar tail majorant use exact rational arithmetic; its iteration count is kept separately from core floating-point work. In particular the rule is valid for coalesced rounded values, not merely a heuristic on a nominal step size. This does not constitute interval certification of the entire RK step.

Compute the normalized series from the highest degree down, and use the primitive evaluations at the first value as above. One can bound roundoff uniformly as \(u\to0\), not merely for a fixed truncation degree. Each monomial in the homogeneous-polynomial recurrence receives at most \(C(k+m+1)\) relative rounding factors, for a fixed absolute constant \(C\), because the recurrence paths cross at most \(k+1\) argument updates and \(m\) degree increments. The absolute error is consequently bounded by the corresponding positive majorant (3) times \((1+u)^{C(k+m+1)}-1\), with offsets formed by one subtraction or subtraction/division. Reverse summation adds at most \(m+1\) further rounding factors to a term of index \(m\). Taylor weights are rational constants rounded once. On compact sets of arguments these error majorants, after multiplication by the factorial weights in (4), sum to \(O(u)\); this follows by bounding the exponential factor in \(m\) and the linear factor \((k+m+1)u\) using the convergent exponential series. For (6), the positive arguments bounded away from zero and above give \(\rho\le\rho_0<1\); for sufficiently small \(u\), the inflated geometric ratio remains bounded by a fixed number less than one. The same estimate with the binomial majorants gives \(O(u)\). The finite powers \(x^k\) and the elementary primitive values have the ordinary bounded-error property on these domains.

This is an absolute coefficient estimate at fixed \(k,p\), not uniformly relative accuracy for a divided difference that may vanish (e.g. trigonometric). It includes the truncation allowances (5),(7). In the stage algorithm the rounded multiplication row diagonal approximates the exact value by \(O(u)\) on bounded sets. Exact divided differences are analytic functions of all their arguments, including coincident ones, and so these input errors are also locally \(O(u)\). Equations (1),(2) use only finite sums and products of bounded quantities. The scaled stage matrix, output weights and rational/square-root recurrences have the previous boundedness proof. Inducting through the finite expression tape and causal stages therefore gives coefficient errors \(O(u)\) without division by a small step or physical sample spacing. All output weights have a factor \(h\), hence the stated absolute increment error \(O(hu)\). The final addition to the original state is outside this comparison.

## 3. Independent algebra and primitive checks

The exact replay checks 148 rational configurations over orders two through twenty, balanced and no-final-block splits, each scaled and unscaled. For signed rational values including repeated/equal-node controls, the streamed products \(P_k\) match independent multiplication tensors, \(P_p=0\), and polynomial functional calculus (1) matches repeated multiplication for degrees below and above the algebra dimension. These are literal rational identities.

A separate replay checks 240 exact rational tail inequalities. It also performs 300 independent scalar function-divided-difference comparisons with repeated and distinct values, nearly coincident offsets \(2^{-20},2^{-100}\), and appreciably separated positive arguments. The reference uses a conventional confluent triangular table computed at 4096 and 4608 bits; its outputs converge to better than \(2^{-900}\) times one plus their maximum magnitude. Working precisions are 11,24,53,113,576 bits. Maximum observed errors divided by unit roundoff and the scale \(e^{\lambda_0}/k!\) for exp, \(1/k!\) for sin/cos, or by the absolute reference divided difference for log were 7.014, 2.012, and 33.165, respectively. This includes the comparatively wide positive-argument log controls, and the log series uses no alternating cancellation. These finite checks are not universal relative error constants.

## 4. Previously excluded application formulations

Use the remaining 11 equations of the prior frozen 37-model holdout, whose expressions require exp, sin/cos or log. Together with the previous 26 rational/positive-square-root models, this covers the entire preexisting panel. No new equation mechanisms or flow references are counted. The 11 formulations use 22 past dyadic starting states. Compare the same exact intended derivative map in the separated basis and the new scaled global basis for balanced and no-final-block head lengths, orders 6,8,12,16, steps \(H/2,H/512\), and precisions 11,24,53,113, where \(H\) is the frozen model scale.

All 352 intended-map comparisons at 576 bits agree to better than \(2^{-570}\) relative to the prior high-precision true increment norm; all 1,408 paired working-precision cells complete and their errors resolve above the comparison floor. All 352 scaled/unscaled comparisons at 53 bits give literally equal increment vectors (dyadic scaling is exact in this broad-exponent arithmetic); some operation counts differ because the code skips multiplication by unit constants. Thus the change of basis, not binary scaling itself, accounts for the observed implementation error differences.

Implementation error measures the difference from the separated 576-bit evaluation of the same intended map; it includes coefficient storage, arithmetic and the analytic series evaluation with its explicit tail allowance. Total local error measures the difference from the already frozen independently computed true-flow increment. Both normalize by that true increment norm, not by a fitted method-dependent quantity.

The balanced order-16 method at \(H/2\) gives median implementation-error gains \(\log_2(E_{\rm separated}/E_{\rm global})\):

| Precision | Median gain | Wins | Median core scalar work ratio |
|---:|---:|---:|---:|
| 11 | +2.356 bits | 18/22 | 2.83 |
| 24 | +2.220 | 21/22 | 2.88 |
| 53 | +1.546 | 18/22 | 3.05 |
| 113 | +1.960 | 20/22 | 3.35 |

At 113 bits this arithmetic gain generally does not change total error, whose median gain is about +.010 bits because truncation dominates; at 53 bits the median total-error gain agrees with the arithmetic gain. At \(H/512\) the gains are close to zero. Across all four balanced orders, the median at 53 bits is -.071 bits at \(H/2\) and zero at \(H/512\). The no-final-block cases are usually near ties, and sometimes materially worsen.

The new evaluator computes fewer transcendental primitives: each exp/log/sincos occurrence uses only the first value, instead of one primitive per distinct clock block. In this panel the median primitive-call ratio is 1/3 for the balanced family and 1/2 for the no-final-block family. Positive square-root calls retain the previous block count. The new evaluation uses more counted scalar additions, multiplications, divisions and negations (as in the preceding comparison), excluding constant casts, memory traffic and guards. Dynamic exact tail-selection iterations and the largest degree are reported separately; they are not included in the scalar counts. Thus the scalar work ratio is **not** an equal-wall-clock or total bit-complexity comparison. No arbitrary weight equates a transcendental primitive to a scalar operation.

## 5. Larger steps: same-map implementation errors only

For the same 11 equations and 22 starts, compare orders 8 and 16 at \(H,2H\), balanced splits. All 88 high-precision intended-map comparisons pass the independent same-map check at 576 bits and all 352 working-precision pairs resolve. Since there are no new independently checked true-flow references for these larger steps, normalize by the high-precision intended increment and report implementation error only.

For order eight the medians remain near zero. For order sixteen the arithmetic gains are:

| Precision | Step \(H\) | Step \(2H\) |
|---:|---:|---:|
| 11 | +2.807 bits (18/22 wins) | +3.926 (21/22) |
| 24 | +2.959 (21/22) | +4.306 (22/22) |
| 53 | +2.823 (21/22) | +4.047 (21/22) |
| 113 | +2.897 (20/22) | +3.624 (21/22) |

These observations corroborate the previous rational/square-root study: changing coordinates can reduce implementation error of this high-order derivative map at moderate steps. They do not establish its large-step exact-flow accuracy or stability, and do not justify choosing it at every order or problem type.

## Reproduction and scope

Use `reproduce.sh` with Python, MPFR/gmpy2 and the pinned prior packets. The canonical files retain the compact comparison data and summary, not the duplicate per-equation caches or prior true-flow references. No Lean proof, ordinary ERK stage improvement, universal relative accuracy bound, or population-level practical superiority is claimed.
