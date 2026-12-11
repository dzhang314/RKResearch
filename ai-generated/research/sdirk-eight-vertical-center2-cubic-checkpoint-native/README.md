# One Lean-checked coefficient in the center-2 vertical calculation

The monic coefficient model represents quotient elements by fixed-length vectors. Its arithmetic is verified by an injective interpretation in the ordinary polynomial quotient. Using the cubic factor with coefficients $(826,961,892,1)$ in characteristic 1031, Lean checks a basis shift, a dense product, and one coefficient of the actual normalized column. The latter is the third component of normalized column 1 at the literal input values U=559, V=2. Its coefficient vector in that cubic quotient is (381,182,575).

Lean 4.36.0 verified all three identities. The focused audit reports only standard axioms. This checks one component in the cubic quotient, not the full degree-27 inverse or the physical center-2 exclusion.

From the `ai-generated/lean` package:

```sh
lake build RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter2CheckpointAudit
```
