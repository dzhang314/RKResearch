# Native real physical literal and genuine next-bush failure for the exact 21-stage ERK12 witness

This packet binds the **actual** coefficient list of the [published 21-stage real tableau](../erk12-twenty-one-real/README.md), at the [native oriented real root](../erk12-twenty-one-native-root/README.md). It proves that the reviewed `Fin 21` matrix is strict, identifies every actual row-sum clock, verifies unit mass and the first moment, proves ordinary order two, and **rules out ordinary order thirteen for this same tableau**. The mathematical construction and exact external replay already establish full order twelve; a native full `HasOrder 12` theorem is not part of this packet.

## Arithmetic and semantics

1. `LiteralCore.lean` proves coefficient-pair equality, interpretation of rational readings, padding and actual row accumulation, with `Init` only. `ScalarCore.lean` is the reusable rational polynomial quotient interface at a given nonmonic base root. Its proof works in any field satisfying the root and denominator guards.
2. `make_literal_ingress.py` first verifies the published uncompressed literal SHA-256. It converts each actual strict row to one common integer denominator. Each of 21 separate generated stock files proves the exact numerator coefficient sum against the published algebraic row clock, with no untyped normalization to a different tableau. The output weights are grouped over the same eleven actual clock labels, with three zero pools and four symmetric pairs. The labels and every actual weight are taken from the exact literal. The generated complement checks certify the four pairs have clock sum one.
3. `Physical.lean` binds these arithmetic gates to actual reviewed matrix multiplication. The general pairing equation holds for every real scalar function on the physical clock:
\[
 \sum_i b_i f((A\mathbf 1)_i)
   =\sum_{\text{four pairs }(u,v)} m_{u,v}\,[f(u)+f(v)] .
\]
The real finite index and coefficient sum are proved, not an assumed grouping of nominal clock data. Thus `ordinary_two` is the reviewed rooted predicate on this concrete matrix.
4. `make_scalar.py` generates seven centered even-moment circuits using the **literal** paired masses, the publication's polynomial root, \(s^2(v)\), and \(t(v)^2\). Each intermediate power is bound by an individually checked small pseudo-remainder, not a multimegabyte expansion. `EvenPhysical.lean` verifies all those equations as actual real paired moments. At centered degrees \(0,2,\ldots,10\) the values are \(1,1/3,\ldots,1/11\); the degree-twelve value is \(1/13+4096\,\mathrm{bushVal}(v)/13\).
5. `NextBush.lean` uses the literal symmetries and a small binomial identity to land
\[
 13\, b\mathbin{\cdot}(A\mathbf 1)^{12}-1=\mathrm{bushVal}(v)
\]
for the exact physical matrix. The strict positive native interval then gives `not_order_thirteen`. `exists_literal_physical` provides real specialization with strictness, order two and failure at thirteen without further assumptions. These final real theorems audit only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduction

Regenerate `literal21.json.gz` with the published ordinary construction's `build21.py --emit literal21.json.gz`. The Python generator for the scalar residues uses python-flint, but Lean checks every residue independently. The sharded Lean data are reproducible and their individual source digests are pinned in `generated.sha256`; no giant coefficient source dump or compiled oracle is distributed.

With `STOCK` the directory containing the four extracted Lean releases, run, for one of `4.34.1`, `4.35.0`, `4.36.0`, or `4.37.0-rc1`:

```sh
./replay_stock.sh "$STOCK" literal21.json.gz 4.36.0 "$WORK"
```

Then, with pinned Lean 4.36.0 on PATH, the same pinned Mathlib olean path as the repository, and compiled `RKResearch.OrderConditions` (and its dependencies) on `PROJECT_LEAN_PATH`, run:

```sh
./replay_pinned.sh "$WORK" "$MATHLIB_LEAN_PATH" "$PROJECT_LEAN_PATH"
sha256sum -c manifest.sha256
```

The receipt records stock kernels separately from pinned real semantics. It does not promote the recorded order-two theorem to a native order-twelve theorem by extrapolation.
