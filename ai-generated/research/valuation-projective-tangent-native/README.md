# Projective residue directions of original polynomial solutions

Take a nonzero vector in the maximal ideal of a valuation ring. Dividing
by a coordinate of largest multiplicative valuation gives an integral
vector with one coordinate exactly one. If a polynomial vanishes at the
original vector, factor the nonzero scale to its first homogeneous degree.
Every higher homogeneous part then vanishes after reduction. Thus the
normalized residue is a common projective point of the first homogeneous
parts. The proof works for arbitrary value groups and does not require a
uniformizer, completeness or restrictions on ramification.

This packet formalizes that residue-transfer step, separate from the
original RK design, concrete coordinate changes and numerical empty-cone
certificates. It does not claim a new stage-count bound.

## Replay

The two modules compiled with Lean/Mathlib 4.36.0. The fresh audit reports
only the standard axioms on all three declarations. No other Lean version
is claimed by this replay.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py --lean "$LEAN" --mathlib-path "$MATHLIB_ONLY_LEAN_PATH" \
  --output /absolute/path/to/fresh-build
```
