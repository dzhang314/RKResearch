# Native refunded zero-score same-clock shear

This is the native companion to the
[written one-advance refund](README.md), separate from all
width-19 tableau applications. It uses the repository's reviewed
Butcher vector \(\Phi\) and ordinary scalar \(\operatorname{HasOrder}\).

The [module](../../lean/RKCert/ReviewedNative/LaggedZeroScoreShear.lean)
has a \(\mathrm{CommRing}\) profile core with an explicit numerical
affine row operator and actual unary intertwining premise.
For two shared grade-\(k\) rows it proves exact Butcher vector transport
through order \(2k+2\), a single edited-axis error at order \(2k+3\),
and only that axis and one actual unary advance at order \(2k+4\).
The elementary weight pairing and two exact zero reads give a
\(\operatorname{HasOrder}\) equivalence at any cutoff through \(2k+4\).
This argument does not invert factorials. The concrete field instance
uses the existing explicit invertible lower triangular row edit
\(v_i+a(v_j-v_i)\), \(a\ne0\), with the original guards
\(b_j=0\) and \((bA)_j=0\). Strictness and preservation of a common
clock are the already public re-anchor lemmas for this same edit.
A concrete ring version with a unit self-entry can supply the
abstract row action and unary intertwining independently.

## Local calibration and independent audit plan

The [historical module text](https://github.com/dzhang314/RKResearch/blob/caf4b500d7d6576d5abcb01bf1447893f4632644/ai-generated/lean/RKCert/ReviewedNative/LaggedZeroScoreShear.lean), SHA-256
`6dc49787556b686798d2a5125125858a5d468cdb8155556bbae92a15fe7d98fd`,
passed one bounded Lean 4.36.0 compilation against the pinned local
Mathlib and public NearOrderClockReanchor dependency. The only
diagnostic was an unused Fintype in the private supported-axis helper.
This calibration did not separately build a downstream audit module.

The [shared-covariance revision](https://github.com/dzhang314/RKResearch/blob/ea3ab357b781611ef0077be708dcf54ded186ff7) separately passed strict compilation and independent kernel replay, including the downstream audits, on Lean 4.34.1 and 4.36.0.

For a cold independent check after building the pinned local
dependencies, add the reviewed prebuilt modules and the new output
directory to LEAN_PATH. From the repository `ai-generated/lean`
root, run the pinned compiler (single job, 30-second bound):
```sh
timeout --kill-after=2s 30s lean -j1 --root=. \
  -o "$OUT/RKCert/ReviewedNative/LaggedZeroScoreShear.olean" \
  RKCert/ReviewedNative/LaggedZeroScoreShear.lean
timeout --kill-after=2s 30s lean -j1 --root=. \
  AuditLaggedZeroScoreShear.lean
```
The [audit](../../lean/AuditLaggedZeroScoreShear.lean) exposes the
three vector windows, the ring elementary weight and order theorem,
and the concrete field edit and order theorem. Verify that no
nonstandard or sorry dependency occurs. This proves the native
refund separately; it does not internalize the mathematically
derived width-19 chart hypotheses.
