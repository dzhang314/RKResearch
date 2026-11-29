# A fully checked concrete real zero of all eight 17/11 construction residuals

**Pinned theorem:** `ERKShort.isolated_real_root` proves, without any hypothesis, that there is a unique point of $\mathbb R^8$ in the closed sup-norm radius-$2^{-90}$ ball about the certified 192-bit rational center at which **all eight outputs of the generated rational register program are exactly zero**. [RealRoot.lean](RealRoot.lean) states it using the actual Mathlib reals, metric, closed ball, matrix norms and Banach fixed-point theorem. Its complete axiom audit in [realroot.log](realroot.log) is exactly `[propext, Classical.choice, Quot.sound]`: no `native_decide`, proof placeholder, untrusted arithmetic oracle, differentiability hypothesis, real interval hypothesis, or assumed matrix invertibility occurs.

The eight rational functions and their center are those compiled by the [trusted-kernel numerical packet](../erk11-seventeen-kernel-root-audit/README.md) from the [positive physical 17-stage method](../erk11-seventeen-double-real/README.md). This result closes the **numerical intervals -> actual real root** obligation. The formal theorem here is about that generated register program. Binding its eight outputs and subsequent stage coefficients to an explicit high-level native RK tableau, and instantiating the [physical rooted-order endpoint bridge](../erk-ordinary-endpoint-bridge/README.md), remain distinct obligations; this file is not itself `RKResearch.HasOrder 11 A b`. The hand/machine-assisted mathematical proof for the exact ordinary method is separate.

## Elements proved in Lean

* [IntervalSound.lean](IntervalSound.lean) proves true real containment for constants, points, sum, negation, product, and guarded reciprocal, including negative intervals and the Euclidean integer-division sign convention.
* [JetSound.lean](JetSound.lean) proves a stronger two-point result than a derivative sample: on any box pair $x,y$, each register's difference is **exactly** $\sum_j d_j (x_j-y_j)$, with all chosen $d_j$ in the recorded component intervals. The argument uses $ab-a'b'=(a-a')b+a'(b-b')$ and $a^{-1}-(a')^{-1}=-(a-a')a^{-1}(a')^{-1}$.
* [Evaluation.lean](Evaluation.lean) defines real expression semantics by well-founded recursion on the literal instruction address. Its `true_registers` theorem uses the kernel-checked trace, propagating both the actual center value and the two-point enclosure through **every one of 1,304** instructions; the eight concrete output addresses are checked valid. There are no unverified local arithmetic premises.
* [Precondition.lean](Precondition.lean) kernel-checks every one of the 64 entries of a scaled integer left inverse. The integer scale has 491 decimal digits and is nonzero. [MatrixSound.lean](MatrixSound.lean) proves actual real injectivity, real dot-product enclosure, and the magnitude inequality. [RealRoot.lean](RealRoot.lean) uses the literal residual and preconditioner, bounds the center and the **whole** preconditioned difference, and invokes [BanachRoot.lean](BanachRoot.lean). No determinant guess or approximate full rank is used.

## Replay

First build the preceding `erk11-seventeen-kernel-root-audit` source on Lean 4.36.0; call its output directory `SHORT`. In a pinned Mathlib environment at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with `Mathlib.Topology.MetricSpace.Contracting`, `Mathlib.Analysis.Normed.Field.Basic` and the ordinary tactic modules built, run
```
python3 -B build.py /tmp/erk17-native-real-build /absolute/path/to/SHORT --lean /absolute/path/to/lean
sha256sum -c manifest.sha256
```
The complete terminal theorem is expected to take several minutes to check. No precompiled object is part of this packet.
