# The real strict SDIRK order-nine stage minimum

**Claim.** Thirteen is the least number of stages for a real diagonally implicit Runge–Kutta method of classical rooted-tree order at least nine having one common *nonzero* diagonal. An attaining tableau has positive diagonal and is not of order ten. The minimum does not assume positive output weights or nonnegative taps.

The [upper theorem](../sdirk-nine-thirteen-real-upper-native/README.md) gives a literal ordinary real tableau at width thirteen. For the converse, every competing strict tableau has no zero on its diagonal. At order nine the [nonsingular floor](../../lean/RKCert/ReviewedNative/NonsingularDIRKQuadraticFloor.lean) requires thirteen stages, without ever constructing the competitor's coefficient field. At order ten the same bound requires fifteen, ruling it out for the witness. [The join](../../lean/RKCert/ReviewedNative/SDIRKNineSharp.lean) therefore proves both exact order and the usual order-theoretic `IsLeast` of stage counts. [The independent importer](Consumer.lean) states each result without naming any coefficient generators or introducing additional hypotheses.

## Replay

First cold-build the arithmetic, roles and upper source packets in their documented order. Use their actual upper output as the *only* RK project object predecessor. From this packet:

```sh
python3 ../sdirk-nine-thirteen-real-upper-native/replay.py plan --packet . > "$d/sharp-plan.txt"
cmp "$d/sharp-plan.txt" closure.txt
python3 ../sdirk-nine-thirteen-real-upper-native/replay.py run --packet . \
  --lean "$FULL_LEAN_4_36" --mathlib-path "$MATHLIB_PATH" \
  --ancestor-build "$d/upper" --build "$d/sharp" > "$d/sharp.log"
cmp "$d/sharp.log" native-exact.txt
sha256sum -c SOURCE-SHA256SUMS
sha256sum -c SHA256SUMS
```

The ten public lower-bound ancestors plus the sharp endpoint and fresh consumer are all rebuilt from source. The output directory must start empty. The runner allows no project objects on the Mathlib path, compiles serially with a 30-second cap per file, and rejects warnings, errors and proof placeholders.
