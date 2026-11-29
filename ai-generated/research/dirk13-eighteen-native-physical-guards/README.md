# Actual physical scalar guards and causal tap solvability for real DIRK13

This packet binds the exact [selected scalar rule](../dirk13-eighteen-native-scalar-rule/README.md)
to the denominators used by the [real eighteen-stage DIRK13 construction](../dirk13-eighteen-repeated-pair-real/README.md).
All results apply to the same literal real root, weights and clocks as the scalar rule. They do not assume positive
weights or perform a numerical root search.

* The exact quartic endpoint signs locate the four existing roots in
  intervals with lower numerators `198710642758350`, `469951523290580`,
  `723379762739512`, `912498753641445`, upper numerators one larger,
  and common denominator `10^15`. Exact factorization and disjointness
  distinguish each new intermediate-value witness from the other three
  old witnesses. These are narrowed brackets on the same roots.
* The twelve cofactor masses and twelve nodal denominators have strict signs.
  In scalar order `[0,1,X₀,…,X₅,r₀,…,r₃]` the literal cardinal signs
  are `−,+,+,−,+,−,−,+,+,+,+,+`. The two equal half weights at the
  repeated proper clock are each nonzero. The ten literal physical new
  weights and the three scalar weights assigned to the old copies are
  therefore all nonzero.
* The seven literal eight-row old-bank pole factors at ratio
  `(1−r₃)/(1−r₂)` are all nonzero, and `1−r₂` is nonzero.
  The actual correction divisor `(B²)'(1−r₁)` is positive, where
  `B(c)=c(c−(1−r₂))(c−(1−r₃))`. The actual eighth-read shift
  `h−P₁(w)` is positive. The selected scale is nonzero.
* There is a genuine real solution for every right-hand side of each
  literal 7-, 8-, and 9-tap prefix. These systems respectively use the
  first 7, 8, and 9 features in `1,Y,…,Y⁵,g,h,Yh`, and exactly that
  many physical reverse columns. A common row-feature exchange
  `3↔6` (zero-based) suffices. The same Schur complement is checked
  on exact dyadic boxes and interpreted by real back substitution.

The two stock modules use a small successor-denominator arithmetic DSL.
Multiplying a polynomial by `X−z` is a coefficient recursion, and the
cofactor mass uses the exact reciprocal of each positive antiderivative
index. The native proofs identify those expressions with the real
Lagrange nodal polynomial and basis; both signs are proved for each
individual weight. Each dyadic input from the selected root/density
registers is tied to its previously checked range by kernel evaluation.
Solving the prefix systems is not a proof of the two unpaid exterior
reads on rows 7–8, the restored transpose laws, or the full old/new
eighteen-stage tableau. Those remain separate from this native packet.

## Replay

Use the pinned Lean 4.36.0 / Mathlib v4.36.0 environment described in the
[selected-root replay](../dirk13-eighteen-native-selected-root/README.md).
From here:

```sh
python3 -B build.py /tmp/dirk13-physical-guard-build --lean /path/to/lean
```

Pass `--scalar-cache /path/to/checked/olean` to take one existing directory
of checked scalar-rule dependencies. The first two modules can also be
checked using stock Lean once the stock root circuit is built. See
[native-replay.txt](native-replay.txt).
