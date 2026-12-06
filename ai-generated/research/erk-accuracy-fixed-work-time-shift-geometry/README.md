# A shared error direction: step conversion and first-grade RK leakage

This is a bounded analysis of the cached signed endpoints of the
[fixed-RHS-work experiment](../erk-accuracy-fixed-rhs-work).
It adds no ODE trajectory, method family, application count or
default accuracy measure. It identifies an actual mathematical
redundancy in two error channels, rather than inferring the
dimension of accuracy from an unsigned PCA alone.

## 1. A leading-order identity

Fix a consistent explicit RK tableau \((A,\mathbf b)\), a smooth
autonomous vector field \(f\), and a finite time horizon \(T=Nh\).
All coefficients and the step may be perturbed by independent
binary conversion, but arithmetic evaluation of the resulting
maps is exact for the following argument. Let the stored step be
\(\widehat h\), and define

\[
 \delta\coloneqq\sum_i\widehat b_i-1,\qquad
 \Delta T\coloneqq N\widehat h-T,\qquad
 \tau\coloneqq(1+\delta)N\widehat h-T.
\tag{1}
\]

In particular

\[
 \tau=\Delta T+\delta N\widehat h.
\tag{2}
\]

For a fixed finite tableau the relative perturbations of its
nonzero coefficients are \(O(u)\), and
\(\widehat h-h=O(uh)\). Assume the exact and perturbed trajectories
remain in a compact smooth neighborhood of the true flow on
this horizon. Write \(\Psi_h\) and \(\widehat\Psi_{\widehat h}\)
for the mathematical intended and stored one-step maps.

**Claim.** Uniformly for small \(u,h\) under these assumptions,

\[
 \widehat\Psi_{\widehat h}^{\,N}(\mathbf y_0)
       -\Psi_h^N(\mathbf y_0)
 =
 \tau f(\varphi_T(\mathbf y_0))+O(uh+u^2).
\tag{3}
\]

Thus the leading endpoint perturbations from step conversion
and first-order weight inconsistency lie along the same
flow-tangent vector. They can reinforce or cancel; they
are not generally independent geometric error directions.

**Proof.** Stage induction shows that the change of each stage
state at a common starting point is \(O(uh)\). The stage slopes
within either method differ from the starting slope by \(O(h)\).
Using consistency of the intended method, the one-step change is

\[
 \widehat\Psi_{\widehat h}(\mathbf y)-\Psi_h(\mathbf y)
 =((1+\delta)\widehat h-h)f(\mathbf y)+O(uh^2).
\tag{4}
\]

Let \(\xi=(1+\delta)\widehat h-h\). For the intended discrete
trajectory \(\mathbf y_n=\Psi_h^n(\mathbf y_0)\), write \(\mathbf d_n\) for the stored trajectory minus the intended trajectory. It satisfies

\[
 \mathbf d_{n+1}
 =D\Psi_h(\mathbf y_n)\mathbf d_n+\xi f(\mathbf y_n)
   +O(uh^2+uh\|\mathbf d_n\|+h\|\mathbf d_n\|^2).
\tag{5}
\]

Here the Hessian of the one-step map is \(O(h)\), as follows
directly from its smooth explicit-stage expression.
Discrete Gronwall gives \(\|\mathbf d_n\|=O(u)\) throughout
the fixed horizon. The intended map and its variational
map are first-order consistent, so their state and derivative
propagators converge with \(O(h)\) error on this smooth tube.
The exact autonomous derivative identity

\[
 D\varphi_{T-t}(\varphi_t(\mathbf y_0))
      f(\varphi_t(\mathbf y_0))
 =f(\varphi_T(\mathbf y_0))
\]

therefore shows that each propagated leading forcing
\(\xi f(\mathbf y_n)\) equals \(\xi f(\varphi_T(\mathbf y_0))\)
at the endpoint up to \(O(uh^2)\). Sum (5) over \(N\) steps.
The propagated remainders sum to \(O(uh+u^2)\), whereas
\(N\xi=\tau\). This proves (3).

The constants depend on the fixed method and problem; they
are not uniform over escaping-coefficient families. A rounded
initial state \(\widehat{\mathbf y}_0\) adds the leading term

\[
 D\varphi_T(\mathbf y_0)
       (\widehat{\mathbf y}_0-\mathbf y_0)
\]

to (3), with the same-order remainder under an \(O(u)\)
initial perturbation. That term is generally not parallel to
the flow tangent. Actual arithmetic evaluation introduces
further implementation-specific perturbations, not covered
by (3). Explicit time can be handled by autonomous time
augmentation, as in the fixed-work protocol.

## 2. Exact binary phases and cancellation

In the archived experiment every horizon is a power of two.
Scaling a binary rounding by such a horizon is exact in the
broad-exponent model. Thus the normalized quantities
\(\Delta T/T,\delta,\tau/T\) are identical for all the states
and models at the same method, format and work cap. We verify
this and count the **180 distinct method/format/work phases**
only once, rather than treating the 2,880 repeated contexts
as independent binary rounding experiments.

Of these 180 phases, 114 have both \(\Delta T\) and \(\delta\)
nonzero. In 54 they have opposite signs, and in 60 they
reinforce. Six phases satisfy the exact first-order-cancellation
identity \(\Delta T+\delta T=0\). In that case

\[
 \tau/T=-\delta^2.
\]

There are no exact effective-time cancellations with both
sources nonzero in this specific design, for a simple arithmetic
reason. If \(N\) is a power of two, the nominal step is exactly
binary representable and \(\Delta T=0\). Otherwise \(N\) has
an odd factor greater than one. The dyadic rational product
\((1+\delta)N\widehat h\), when nonzero, retains that odd
factor in its numerator in lowest terms, so cannot equal
the pure power of two \(T\).

For example, at 53 bits and work 1024, both Feagin10 and
Ono10 traverse 60 steps. Their exact phases satisfy

\[
 \delta=2^{-56},\qquad
 \Delta T/T=-2^{-56},\qquad
 \tau/T=-2^{-112}.
\tag{6}
\]

Although the leading first-order time shifts cancel exactly,
the finite-step combined coefficient and grid error is not
of order \(2^{-112}\) in general. The remaining \(O(uh)\)
effects in (3) matter. This exact phase comparison isolates
higher-order storage sensitivity without introducing an
arbitrary cancellation threshold.

## 3. Cached signed-vector validation

Use the signed grid and coefficient error vectors
\(\mathbf g,\mathbf c\) of the fixed-work experiment, and
evaluate \(f\) in exact rational arithmetic at its cached
true-reference endpoint centre. This is one RHS evaluation
per existing state solely to form a diagnostic, not a new
trajectory solve or application count. We compare the
observed vectors to the signed predictions
\(\Delta T f_T\), \(\delta N\widehat h f_T\), and
\(\tau f_T\), where \(f_T=f(\mathbf y_\ast)\).
The physical weights are identical to the archived norms.
For the time-augmented model all 360 grid and 360
coefficient clock-component comparisons agree with the
predicted scalar time shifts in their archived binary64
diagnostic representations.

To avoid dividing by the tiny \(\tau\) in strong cancellation,
the robust joint discrepancy is
\(\|\mathbf g+\mathbf c-\tau f_T\|/
 ((|\Delta T|+|\delta N\widehat h|)\|f_T\|)\).
The observed cancellation fraction is
\(\|\mathbf g+\mathbf c\|/(\|\mathbf g\|+\|\mathbf c\|)\).
Both are descriptive problem-side geometry diagnostics,
not additional method scores. Squares of cosines measure
directional overlap without making a channel with a small
absolute magnitude disappear. Statistics retain the
fixed-work domain/model, family/method and state weights;
exact binary phases themselves are reported only once.

### Leading geometry

For the external-family subset at 53 significand bits,
work cap 1024, and nonzero first-grade coefficient defect,
the median fraction of each signed error vector's squared
norm in the one-dimensional flow-tangent direction is:

| Error channel | Median fraction |
|---|---:|
| Step conversion | 1.000000 |
| Tableau coefficient conversion | .999996 |
| Intended truncation | .470556 |
| Initial-state conversion | .046059 |
| Actual arithmetic | .102350 |

Zero vectors are excluded from their directional comparisons.
The median squared cosine between grid and coefficient
vectors (both nonzero) is .999991. By contrast, grid/input
and grid/arithmetic median squared cosines are .04606 and
.08997, and input/arithmetic is .15662. These are actual
geometric overlaps at the tested endpoints, not a claim
that the remaining channels are statistically independent
or that their population covariance has a fixed rank.

Of the 16 external 53-bit/work-1024 phases with both
first-grade and grid conversion nonzero, ten have opposite
signs. The median observed cosine of their two signed error
vectors is −.999994. In the domain/family-balanced comparison, the combined error
is smaller than **both** individual norms in 50% of contexts. The median predicted cancellation fraction
from the exact scalar shifts is \(1/3\); the actual vector
fraction has median .333335. Across all both-nonzero
external contexts, the median joint normalized discrepancy
is .001493 (about 0.15% of the sum of the predicted
individual magnitudes). At 64 calls it is .01307. At
24 bits the corresponding medians at 64 and 1024 calls
are .01800 and .002103. Large outliers remain, especially
for cancellation-prone internal constructions or extremely
small leading shifts.

### Exact first-order-cancel controls

The following medians are the observed combined norm
divided by the sum of the two individual norms, across
the same existing states/domains in each arithmetic phase.
They measure remaining **finite-step** error, not the
ideal second-order time shift alone.

| Format bits | Work | Method | Observed combined fraction |
|---:|---:|---|---:|
| 24 | 64 | Cash–Karp 5 | .008237 |
| 53 | 256 | Curtis8 | .002935 |
| 53 | 256 | Feagin10 | .000311 |
| 53 | 1024 | Feagin10 | .0000778 |
| 53 | 256 | Ono10 | .005950 |
| 53 | 1024 | Ono10 | .001488 |

The Feagin10/Ono10 pair has identical phase data (6) at
the larger budget, yet different residual finite-step
storage errors after cancellation of its first-grade
contribution. This exposes precisely why the signed
higher-grade order-condition residuals remain useful.

## 4. Consequence for the scorecard

Coefficient leakage and grid rounding still deserve
separate *source* diagnostics: one is a property of the
stored tableau, the other of the runtime step and work
schedule. But their leading endpoint effect shares one
mathematically identified direction. The signed
coefficient defect, not just its absolute value, matters
when it interacts with a rounded step. Initial-state
conversion and arithmetic generally cannot be represented
by that same direction. No extra intrinsic scalar or
fixed number of statistically independent axes follows.

The experiment only covers the frozen short smooth
horizons and per-format representations already described
in the fixed-work packet. User-side implementations
that round abscissae separately, localize events, change
step sizes adaptively, or use different time/state
representations require their own conversion accounting.
See also the concise [scorecard note](scorecard-note.md).

## Replay

With Python, gmpy2 and python-flint installed, run

    ./reproduce.sh /path/to/ai-generated/research

The optional second argument can point at a separately
staged copy of the fixed-work packet. The program reads
its hash-pinned signed observations, reference centres
and exact rounding phases, and regenerates the numerical
geometry summary. It does not integrate any ODE.
