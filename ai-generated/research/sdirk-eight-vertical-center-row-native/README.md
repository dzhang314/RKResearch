# Lean-checked vertical-center row and minor identities

The divided row can be factored at each of the three vertical centers before specialization. The explicit center row avoids dividing by a possibly zero evaluated factor. After taking the polynomial quotient by the monic factor and then evaluating, the center row is the vertical quotient row multiplied by the remaining factor. The determinant of three such rows acquires its cube.

This is a symbolic link to the vertical quotient minor, not a finite-field certificate or an exclusion of the vertical chart. The center-specific arithmetic and the cubic branches are separate. This result does not prove the unrestricted SDIRK8 lower bound in Lean.

Verification on Lean 4.36.0 (run inside `ai-generated/lean`):

```sh
lake build RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenterReadAudit
```

The seven audited declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.
