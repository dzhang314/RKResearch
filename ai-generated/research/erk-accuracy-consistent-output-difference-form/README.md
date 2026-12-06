# Consistent anchored output formation for explicit RK methods

A consistent RK method can be implemented in a form that automatically
preserves the mathematical first order condition when its output weights
are rounded. It can also improve the arithmetic used to form an increment.
This is an **implementation comparison**, not a new intrinsic tableau
accuracy measure. The particular output representation, operation order
and precision matter.

## 1. Exact identity and its effect on order conditions

For an RK method with \(\sum_i b_i=1\), write \(\mathbf K_i\) for the
stage slopes. The increment can equivalently be written

\[
 h\sum_{i=1}^s b_i\mathbf K_i
 =
 h\left(\mathbf K_1+\sum_{i=2}^s b_i(\mathbf K_i-\mathbf K_1)\right).
\]

This identity uses only the first order condition. Here we choose the
first stage as anchor: for an explicit method, it is the evaluation at
the initial state.

In the following comparison round the stage matrix \(A\) and all output
weights independently to nearest at \(q\) binary significand bits, and
write the rounded coefficients as \(\widehat A,\widehat{\mathbf b}\).
The mathematical method corresponding to the anchored representation is
the tableau with stage matrix \(\widehat A\) and output weights

\[
 \widetilde{\mathbf b}
 \coloneqq
 \left(1-\sum_{i=2}^s\widehat b_i,\widehat b_2,\ldots,
                        \widehat b_s\right)^{\mathsf T}.\tag{1}
\]

The first weight is implicit: it need not be representable as a single
\(q\)-bit number, and need not vanish if the intended first weight is
zero. No extra stage evaluations are needed.

For explicit methods this adjustment has a stronger property than merely
restoring the first order condition. For every rooted tree \(t\) with
\(|t|\ge2\), the first component of its Butcher weight vector
\(\boldsymbol{\Phi}_t(\widehat A)\) is zero, since the first row of
\(\widehat A\) is zero and \(t\) has at least one branch. Consequently,

\[
 \widetilde{\mathbf b}^{\mathsf T}
       \boldsymbol{\Phi}_t(\widehat A)
 =
 \widehat{\mathbf b}^{\mathsf T}
       \boldsymbol{\Phi}_t(\widehat A)
 \qquad (|t|\ge2).
\]

Thus this representation changes only the one-vertex elementary weight,
making it exactly one: **every higher-order residual is unchanged**.
The scalar stability polynomial changes only in its linear coefficient,
by addition of \(z(1-\sum_i\widehat b_i)\). This higher-tree assertion
uses explicitness, whereas the initial increment identity holds for
arbitrary consistent RK methods.

At fixed slopes the difference between the mathematical anchored and
independently rounded output increments is exactly

\[
 -h\left(\sum_i\widehat b_i-1\right)\mathbf K_1.
\]

At fixed rounded stage matrix, the error from storing the non-anchor
weights rather than the intended weights is instead

\[
 h\sum_{i=2}^s(\widehat b_i-b_i)(\mathbf K_i-\mathbf K_1).
\]

For a fixed sufficiently smooth problem and fixed tableau, the exact
stage-slope differences are \(O(h)\), so this contribution is
\(O(uh^2)\), where \(u=2^{-q}\), rather than the generally present
\(O(uh)\) term of independently rounded output. The error due to the
rounded explicit stage matrix is also \(O(uh^2)\): induction on the
stages gives an \(O(uh)\) perturbation of each stage state and hence
each stage slope. This is an asymptotic property of the mathematical
stored tableau, not a guarantee for the actual floating-point step.

No optimization of rounded output weights is required. In contrast,
the previous consistency-preserving rounding study kept every stored
coefficient a single \(q\)-bit value, preserved exact zeros, minimized
the maximum relative change, and sometimes changed higher-order
elementary weights. The two constructions answer different questions;
the present one does not solve the preceding discrete minimax problem.

## 2. Conditional arithmetic of output formation

Freeze the already-computed, finite \(q\)-bit stage slopes. All statements
here are componentwise. Assume round-to-nearest, no under/overflow,
separate operations and a positive power-of-two step size, so the final
scaling by \(h\) is exact. Define the exact corrections and the computed
correction by

\[
 S\coloneqq\sum_{i=2}^s \widehat b_i(K_i-K_1),
 \qquad
 \widehat S\coloneqq\operatorname{fl}\!\left(
       \sum_{i=2}^s\operatorname{fl}\!\left(
                   \widehat b_i\operatorname{fl}(K_i-K_1)\right)\right).\tag{2}
\]

In the second expression the sum is accumulated in stage order from
zero. The implemented anchored output is
\(h\operatorname{RN}_q(K_1+\widehat S)\). The usual relative rounding
model gives, with \(r\) nonzero non-anchor weights,

\[
 |\widehat S-S|
 \le
 \frac{(r+1)u}{1-(r+1)u}
       \sum_{i=2}^s|\widehat b_i|\,|K_i-K_1|.
\]

Indeed, the contribution of a term is multiplied by one possible
subtraction rounding, one product rounding and at most \(r-1\) subsequent
addition roundings; the product of these \(r+1\) relative factors
differs from one by at most the displayed constant, when \((r+1)u<1\).
If all differences are exactly representable, replace \(r+1\) by \(r\).
Sterbenz's lemma ensures exact subtraction for same-sign binary values
within a factor of two (subtraction of zero is also exact).

For comparison, direct accumulation with \(m\) nonzero weights has the
bound

\[
 \left|\operatorname{fl}\!\left(\sum_i\widehat b_i K_i\right)
                 -\sum_i\widehat b_i K_i\right|
 \le
 \frac{mu}{1-mu}\sum_i|\widehat b_i K_i|.
\]

These bounds concern formation of the output from fixed slopes, not the
error in computing the slopes. The anchored correction's absolute term
sum is often much smaller, as the slopes of a smooth ODE at a short step
are close. The final addition of \(K_1\) still incurs its own rounding;
the bound does **not** say that all output-formation error, all RK
arithmetic error or all stored-state error is \(O(uh^2)\).

For identical computed slopes \(K_i=K_1\), however, the correction
vanishes exactly, for arbitrary finite stored weights. The anchored
increment is precisely \(\operatorname{RN}_q(hK_1)\), even with a
non-power-of-two stored step. It therefore gives a single correctly
rounded multiplication for a constant slope.

There is no unconditional ordering of the implementations. For every
\(q\ge4\) the explicit midpoint method, starting at \(y=0\) with \(h=1\),
applied to the scalar affine equation

\[
 y'=1-2y+2\epsilon y,\qquad \epsilon=2^{-q-2},
\]

has exactly computed slopes \(K_1=1,K_2=\epsilon\) when the RHS is
evaluated as \((1-2y)+(2\epsilon)y\) in the specified binary arithmetic.
The direct increment is exactly \(\epsilon\). The anchored form computes
\(\operatorname{RN}_q(\epsilon-1)=-1\), followed by addition of one, and
loses the entire increment. Both representations have the same
mathematical tableau in this example. This is an arithmetic
counterexample, not a claim that the large midpoint step itself is an
accurate approximation of the exact flow.

Independent exact checks validate 690 rational equivalence and
effective-weight identities, 500 constant-slope binary cases,
720 mixed-scale conditional arithmetic-bound fixtures and the midpoint
counterexample in five precisions. The actual ODE panel below also
checks the conditional bounds in exact rational arithmetic for every
available output component.

## 3. Algebraic catalog

The catalog contains 67 distinct literal exact intended tableaux of
orders 2–12; the classical RK4/QD4 literal synonym is counted once.
At each of 11, 24 and 53 significand bits all independently rounded
weight vectors are represented by their exact dyadics (one previously
isolated stage coefficient is handled by an interval).

| Bits | RNE inconsistent | Anchored consistent | Implicit first weight not \(q\)-bit representable | Leading defective grade 2 |
|---:|---:|---:|---:|---:|
| 11 | 60 | 67 | 8 | 64 |
| 24 | 61 | 67 | 9 | 64 |
| 53 | 58 | 67 | 4 | 64 |

All formerly inconsistent tableaux have first defective grade exactly
two after the anchored adjustment. The only three tableaux not having this first defective grade
are classical Heun2, explicit Midpoint2, and the order-four 3/8 method.
The first two satisfy their complete exact order-two conditions; for
3/8 the first defective grade is three, unchanged. This was certified
from the exact order-two moments and the impossibility of satisfying the
grade-three chain condition with dyadic weights and stage coefficients.
One method (Fehlberg8) gets a nonzero implicit weight at an intended zero
first weight. The relative discrete minimax rounding problem excluded
such a change.

The anchored representation can substantially alter the *relative*
value of a tiny first coefficient. At 53 bits, among the inconsistent
tableaux with all original zeros preserved, the median maximum relative
coefficient change is \(5.75u\), with maximum \(2{,}823{,}692u\)
(Euler extrapolation order eight). The corresponding previous discrete
minimax median was \(1.2683u\). The anchored method nevertheless
preserves every grade-two-or-higher residual, illustrating why a raw
coefficient perturbation norm alone need not measure mathematical
stored-map fidelity. For classical RK4, specifically, the earlier
special balanced repair preserves order two; anchoring alone does not.

## 4. Frozen paired empirical comparison

All 67 distinct literal methods, three precisions, five previously
registered benign geometric/continuum models, six frozen states and
three step sizes yield 18,090 planned and observed cells. **No additional
ODE structures are counted.** The same archived reference flows,
state norms and RHS implementation are used. The models are continuous
QR of a nonnormal matrix flow, the symmetric positive-definite geodesic,
a logarithmic LP central path, smooth shallow water in primitive
variables, and a stellar Vlasov–Poisson phase-grid semidiscretization.
The three step sizes are successive quarters, and all are powers of
two.

Three output forms are compared using identical stage slopes, stage
matrix rounding, stage arithmetic and RHS evaluations:

* Direct: independent RNE stored weights, products and accumulation in
  stage order.
* Balanced: the exact globally minimal relative consistency-preserving
  rounding from the preceding packet when certified; otherwise
  unavailable. Accumulation is direct.
* Anchored: RNE non-anchor weights; accumulate weighted slope
  differences in stage order from zero, add the first slope once,
  multiply by the step size.

The third form does not compute or store the implicit first coefficient.
The median arithmetic-operation count increase in the literal output
code (counting products, differences and additions, including the
initial addition to zero) is five scalar operations per coordinate;
among formerly inconsistent methods it is six. These are not CPU
timings. This is MPFR RNE with a broad exponent range and separate
operations, not native IEEE hardware nor a fused instruction experiment.

The first five error channels are the same as the preceding
consistency-preserving comparison:

* Pure coefficient error: mathematical stored-map versus intended-map
  increments at the same original state, evaluated at high precision.
* Arithmetic error: computed increment versus its own mathematical
  stored-map increment at the same rounded input.
* Combined rounding at stored input: computed versus intended increment
  at that rounded input.
* Total increment: computed increment versus the true flow increment.
* Stored total: computed final rounded state versus the true endpoint.

Two new channels isolate output formation. Condition on the *actual*
computed binary stage slopes, compute the ideal combination with each
form's own exact mathematical weights by exact rational arithmetic, and
compare its norm to the actually formed increment. The conditional
output-formation error is the norm of their difference. The correctly
rounded reference is componentwise RNE of that exact rational increment;
the excess beyond correct rounding is the norm of the difference from
it. We record the fraction of correctly rounded components and whether
the entire output is correctly rounded. When the mathematical weights
differ, these correctness comparisons are to each form's own target,
not to a common unrounded mathematical map.

At 11 bits 5996/6030 coefficient cells and 5944/6030 arithmetic cells
are valid under the existing model stage checks; invalid channels are
absent rather than given arbitrary errors. At 24 and 53 bits all 6030
cells per precision are valid. We independently rechecked 68,827
archived baseline channel magnitudes and 77,021 archived balanced
magnitudes, with the same relative/absolute tolerances as before. Across
2005 high-precision rechecks at 320 versus 384 bits the maximum
disagreement is \(1.83\times10^{-93}\). The 270 rigorous isolated-tap
interval comparisons for the prior 17-stage order-eleven construction
give maximum discrepancy bound \(4.14\times10^{-96}\); its archived
finite-precision *stage* operation-margin certificate still applies
because the actual stage operations are unchanged. There are 18,004
valid arithmetic cells, 697,074 exact conditional component error-bound
checks across the forms, and 2,088,132 exact tests of subtraction
(and its Sterbenz sufficient condition).

Each reported statistic weights construction families equally, then
methods within family, models within method, and valid matched state/step
cells within model equally. Correctly rounded component fractions are
first computed within each cell. The comparisons are descriptive
interventions, not independent random observations or confidence
intervals. The named-only subset excludes extrapolation and internal
exact constructions; the split by RNE inconsistency is pre-specified.

### Main results

All-method anchored/direct median ratios and conditional correctness:

| Bits | Formation error | Correct components direct → anchored | Full arithmetic | Combined rounding | Stored total |
|---:|---:|---:|---:|---:|---:|
| 11 | .4505 | 52.00% → 92.38% | .8562 | .8430 | 1 |
| 24 | .4727 | 51.87% → 93.49% | .8735 | .8610 | 1 |
| 53 | .4654 | 52.39% → 93.49% | .8677 | .8540 | 1 |

At 53 bits the formation error is strictly smaller in 88.86% of the
weighted comparisons; 88.27% materially improve (ratio below .99) and
5.27% materially worsen (ratio above 1.01). The entire formed increment
is correctly rounded in 63.38%, versus 7.42% for direct accumulation.
The median ratio of the anchored correction's absolute term sum to the
direct sum's absolute term magnitude is .01139, and 99.96% of the
non-anchor slope differences are exactly representable, including
98.62% certified by the factor-two/zero sufficient condition. The
median ratio of the error in the anchored correction *before the final
anchor addition* to the direct output-formation error is .01085.
The final anchor addition is not included in that last ratio.

The improvement in full arithmetic error is smaller: 73.08% of the
53-bit comparisons strictly improve, with material improvement/worsening
69.15%/17.75%. Combined rounding strictly improves in 75.01%, with
material improvement/worsening 70.73%/14.37%. The median ratios remain
favorable when excluding any whole construction family (formation
.4573–.4747, arithmetic .8595–.8738) or model (formation .4621–.4693,
arithmetic .8287–.8860).

On the formerly inconsistent subset, the pure coefficient median
anchored/direct ratios are .02332, .03997, .02749, with strict improvement
95.51%, 95.29%, 95.71%, respectively. At 53 bits the corresponding
named-only figures are .02624 and 98.25%. The successive-quartered-step
median pure coefficient ratios are .09672, .02472, .006204, while the
conditional absolute term-scale ratios are .04553, .01148, .002877.
These observations are consistent with the extra power of \(h\) in
the correction.

At 53 bits comparing anchored with the previous *balanced* output on
the common inconsistent subset gives a nearly identical pure coefficient
median ratio (1.00024), but substantially smaller conditional formation
error (.4477 median, 97.77% strictly better) and arithmetic error
(.8659 median). The exact two schemes differ in their higher-order
coefficient defects, so this is a matched comparison, not identity of
their mathematical maps.

There is no large uniform final-state improvement. At 53 bits the total
increment median ratio is .999999; the weighted material
better/worse rates are 34.54%/10.94%. The final stored state has median
ratio one, 76.75% recorded exact error-norm ties, and material
better/worse rates of 5.31%/2.67%. For the severely cancellation-prone
20-stage order-twelve construction, the output-formation error median
decreases to .358 but full arithmetic and pure coefficient errors remain
essentially unchanged: conditioning inside the stages dominates. Conversely,
for the order-eight Euler extrapolation control, formation falls to .00984
and stored total to .706 (scope: the 53-bit panel). These results do not establish uniform improvement over all problems;
these are single-step tests, not adaptive or long-time integration
experiments.

## 5. Implication for the accuracy scorecard and replay

Conditional output formation is substantially improved in this frozen
panel by a simple exactly-equivalent expression, although the actual
stored-state benefit is modest. This reinforces the distinction between
mathematical tableau defects, storage leakage and arithmetic of a specific
implementation. It also gives a practical alternative to combinatorial
consistency-preserving weight rounding, without requiring that individual
implicit weights be representable. The midpoint counterexample, changed
operation count and remaining final-rounding/stage errors preclude a
universal implementation preference. **No extra intrinsic score or new
default scheme is adopted.**

From this directory, with Python, gmpy2 and python-flint installed, run

    ./reproduce.sh /path/to/ai-generated/research

The full raw comparison contains 161,242 baseline or balanced magnitudes
identical to values in already-published packets. The sealed compressed
observation archive omits those redundant values losslessly; a null
direct/balanced channel is an archive reference, not a measured zero or
an invalid channel. To reconstruct the exact full observations without
repeating the ODE solves, run

    python compact.py --repo /path/to/ai-generated/research --restore

The restoration checks all source hashes and the exact restored
compressed file hash; then the complete summary can be recreated by
summarize.py. The reproduce script regenerates all exact/empirical
results from scratch, compact/restores the raw observations, and checks
REPRODUCE.sha256. SHA256SUMS checks the complete distributed packet.
No prior raw datasets or cache files are copied into it.
