# Two-sided marked cuts force an eight-edge path

This Lean result starts with scalar readings of the **literal** edge
matrix and clocks on at most ten vertices. It proves an eight-edge path
ending at an individually nonzero output, even when the unmarked
seven-edge sum is zero. It does not assume that an individual nonzero
path survives summation. This packet proves the graph step, not the
derivation of the scalar readings from ordinary order eight and not a new
stage bound.

Write $f_n=N^n\mathbf1$, and let $D_z$ be diagonal with entries $c_i-z$.
The hypotheses of `Words.eight_steps_of_marked` are
$b^T f_6\ne0$, $b^T f_7=0$, and the following calibration for a function
$\alpha$:

* For every $0\le r\le6$, a zero of $b^TN^{6-r}D_zf_r$ must be $z=\alpha_r$.
* For each $0<r<t<6$, the actual reading
  $b^TN^{6-t}D_{\alpha_t}N^{t-r-1}D_{\alpha_r} f_r$ is nonzero.

No characteristic-zero, positivity, equal-diagonal or triangularity
assumptions are used in this implication. For a general matrix the
conclusion is a walk of length eight; for a strictly lower triangular
edge matrix its vertices genuinely increase in physical stage order.
Silent outputs may be ancestors of live outputs.

The proof uses two finite covers. If there is no seven-edge output walk,
a six-edge walk from the true six-hop sum occupies seven distinct height
levels. At least two interior levels are singletons. A shifted clock mark
at each singleton kills the corresponding frontier. The actual one-mark
readings then calibrate its clock, whereas the doubly marked reading must
vanish. If a seven-edge walk exists but no eight-edge walk does, at least
four interior singleton levels occur. A two-cut contraction factors the
**whole** middle power entry through its singleton endpoints. The earlier
or later two marks force opposite sides nonzero; the vanishing seven-hop
sum forces the other two sides zero. Thus the entire middle entry is zero
and the exterior two marks give a second contradiction. Equal clocks on
different levels are allowed; no individual output is replaced by its
pooled mass.

## Reproduce

All seven source modules are listed in `closure.txt`, followed by a fresh
consumer. With the sibling `../../lean/RKCert/ReviewedNative` files and
pinned Lean 4.36.0 / its Mathlib search path, run:

```sh
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
python3 -B direct.py | diff -u direct-exact.txt -
python3 -B replay.py plan | diff -u closure.txt -
python3 -B replay.py run --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY" --build "$EMPTY" | diff -u native-exact.txt -
```

The native replay rejects warnings, enforces one process and a 30-second
cap per source, and has no precompiled RK project inputs. `first-check.tsv`
records the individual first warning-clean source runs. The fresh consumer
lists only the three standard axioms. `direct.py` is a separate integer
control for all height-six cardinality profiles and a height-seven
two-path cancellation, not a substitute for the kernel proof.
