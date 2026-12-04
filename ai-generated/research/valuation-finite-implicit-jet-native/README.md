# Finite implicit jets without a completion

Let R be a local domain, η a nonzero element of its maximal ideal, and
let S and H be two polynomials over R. Suppose a is an actual root of S,
z has the same residue as a, and the residue of S′(z) is nonzero. If
S(z) is divisible by η^(m+1), the polynomial divided difference gives
a−z divisible by η^(m+1). Hence if H(z)=η^m c with c a unit, H(a) is
nonzero. Only the value of the finite approximation and the exact leading
coefficient are needed. This result has no completeness, characteristic,
value group or ramification hypothesis, and no RK premise.

This is the algebraic step usable with the exact implicit-jet data in
[the clean-source proof](../sdirk-eight-depth-nine-clean-source-impossible/README.md).
It does not yet transport those concrete data or close that chart in Lean.

## Replay

The two modules compiled with Lean/Mathlib 4.36.0. The fresh audit reports
only the standard axioms on all three declarations. No other Lean version
is claimed by this replay.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" \
  --output /absolute/path/to/fresh-build
```
