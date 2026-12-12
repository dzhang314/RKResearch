# Exact six-coordinate check of the center-one rear tangent

The centered rear tangent is the coefficient of (Y) in the unprimitive gate at fixed diagonal and opening and at rear value (1+Y). It is not the slope of the moving diagonal.

For (x=1470a), the exact computation uses the monic relations (u^2=1+2u) and the cubic in (x) from the center-one equation. Two calculations give the same six integer coordinates of (1470^{42}) times the unscaled tangent: the constant-and-linear Horner read of the pinned tensor, and a signed-wedge calculation. A separate sum over the tensor coefficients in the oriented cubic ring modulo 1031 gives ([898,926,558]) for the normalized tangent in the basis (1,a,a^2). This also agrees with the projection of the exact six coordinates.

The [receipt](receipt.json) records both scales, all six signed integer coordinates, the 39 input hashes and the expected hash of the generated Lean data file. The latter is candidate data only. Lean checks of the two symbolic reads already exist; this calculation does not yet prove the numerical six-coordinate equality in Lean, the moving diagonal slope, or any higher coefficient.

Replay from this directory:

```sh
set -eu
sha256sum -c SHA256SUMS
work=$(mktemp -d)
(ulimit -v 262144; exec timeout --signal=TERM --kill-after=1s 9s python3 -I -B \
  "$PWD/exact-a01.py" "$(git rev-parse --show-toplevel)" "$work/out")
cmp "$work/out/receipt.json" receipt.json
```
