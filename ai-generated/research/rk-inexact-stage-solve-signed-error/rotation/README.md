# A Poisson solve can get more accurate while its Runge–Kutta output gets worse

**Result.** In this controlled example, minimizing the inner solve’s natural energy error makes a particular angular readout less accurate. At equal inner work, retaining the directions of both truncation error and transported solver error predicted the better RK method in **34 of 36** trials. The corresponding root-sum-square of their norms got 28 right and was slightly **better** at predicting the size of the error ratio. The direction helped with ranking here; it did not produce a universally preferable scalar.

## Why the fixed-linear comparison matters

The state rotates with scalar angular speed taken from a discrete Poisson solve. The Poisson source depends on the state and is partly invisible to the exact angular readout; see the frozen [design](DESIGN.md). Specifically, the readout is the inner product against the antisymmetric vector \(\mathbf a=(1,0,-1)^\top\), and \(P\mathbf a=2\mathbf a\). A single zero-start Jacobi sweep produces \(\mathbf q/2\) and so reproduces **exactly** the angular readout of \(P^{-1}\mathbf q\) at every possible stage. It does not reproduce the full potential.

One zero-start CG step chooses \(\alpha\mathbf q\), where \(\alpha=(\mathbf q^\top\mathbf q)/(\mathbf q^\top\! P\mathbf q)\), and strictly improves on \(\mathbf q/2\) in the squared energy error whenever \(\alpha\ne 1/2\) and \(\mathbf q\ne0\). That improvement is irrelevant, or even counterproductive, for the angular observable. At the initial state in this example, Jacobi always reads the correct speed 1. CG reads \(19/21\) or \(19/17\) depending on the symmetric source mode. The squared energy errors for Jacobi and CG are \(1/16,17/336\) for the former mode and \(5/16,81/272\) for the latter. These rational identities are checked separately. The same direction of comparison held at all 288 nominal stage probes (nested probes in 36 settings, not independent equations).

## What was tested

Classical RK4 and 3/8 each take one step of the same size and use four one-iteration CG solves. The fixed-linear Jacobi run is a negative control for the mechanism, not a same-operation-count comparison of Jacobi against CG. The panel was fixed before evaluation: all \(\beta\in\{-1,0,1\}\), \(\sigma,\eta\in\{-1,1\}\), \(h\in\{1/4,1/2,1\}\) in the design. It is **one** additional benign execution mechanism and zero new catalogue entries. Exact solutions rotate by angle \(h+\beta h^2/2\); the reference and all rank comparisons are certified rationally. The maximum reference radius is \(3.614\cdot10^{-40}\).

The practical predictors all use the same two approximations: the principal local truncation vector scaled by \(h^5\), and the tangent response to replacing the exact Poisson solve by the first CG iterate, propagated through the nominal RK stages. Only their combination differs. No CG-run endpoint and no exact flow value is used in the practical predictor.

| Prediction | Correct pair rankings | Mean absolute log₂ error-ratio discrepancy |
|:--|--:|--:|
| Norm of the signed sum | **34/36** | 0.10773 |
| Root-sum-square of the two norms | 28/36 | **0.10391** |
| Sum of the two norms | 25/36 | 0.11332 |
| Solver-response norm alone | 27/36 | 0.15028 |
| Principal truncation norm alone | 25/36 | 0.40052 |

The signed prediction was 12/12 at each smaller step and 10/12 at step 1. Its two misses were \((h,\beta,\sigma,\eta)=(1,0,1,-1)\) and \((1,1,-1,1)\). Substituting exact truncation but retaining the same tangent solver response corrected both misses; signed ranking was then 36/36, versus 28/36 for the corresponding root-sum-square. These are deliberately contextual diagnostics, not new intrinsic quality scores.

## How the sign changes a ranking

Let \(\boldsymbol\tau\) be the exact-solve truncation error and \(\boldsymbol\delta\) the difference caused by the inner CG iterations after propagation through the actual RK stage recursion. Then
\[
 \|\boldsymbol\tau+\boldsymbol\delta\|_2^2
 =\|\boldsymbol\tau\|_2^2+\|\boldsymbol\delta\|_2^2+
 2\boldsymbol\tau^\top\boldsymbol\delta .
\]
This decomposition uses the actual errors and so is explanatory, **not** a predictor. Even if given the actual two magnitudes, omitting the cross term by taking a root-sum-square misranks nine of the 36 paired steps. The cross term is positive in 36 of the 72 method solves and negative in the other 36.

For example, at \((h,\beta,\sigma,\eta)=(1/4,0,-1,-1)\), the root-sum-square slightly favors RK4 (0.01970856 vs. 0.01971151). The cross term is larger for RK4 (\(1.47025\cdot10^{-6}\) vs. \(1.01641\cdot10^{-6}\)), after which **3/8** has smaller true error (0.01973727 vs. 0.01974583).

The practical signed criterion in the design passes for **ranking**, not necessarily for **magnitude**. Neither this rotation nor the separate heat pilot establishes how often signed transport will matter in a broader population. A reasonable follow-up on existing archived problems is to compare plain inner residual norms against *readout-projected* residuals before stage transport, while keeping the inner matvec budget fixed. Solver choice and the direction of the defect are essential to that comparison.

## Replay

```sh
sha256sum -c SHA256SUMS
python3 -I -B -S pilot.py | cmp - expected.txt
python3 -I -B -S pilot.py --rows
```

The Python program uses only the standard library. This is an exact one-step mechanism check, with rational comparisons and a rigorous trigonometric reference enclosure, not a Lean certificate or a floating-point solver benchmark. Displayed norm approximations and log-ratio diagnostics use floating point after the exact comparisons.
