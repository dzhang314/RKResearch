# Restoring the SDIRK8 legacy divisors

The original rational constructor computes five nodal derivatives,
as well as two scalar factors \(\ell\) and \(\delta\). The extended
[legacy comparison](src/AuditSDIRK8LegacyL.lean) proves that the
integer packet evaluates the same factors at the selector root
after clearing the common denominators. The scales are \(D^9\) for
each nodal derivative, \(6D\) for \(\ell\), and \(30D^3\) for
\(\delta\). These three comparisons hold in every characteristic-zero
field. No claim that the factors are nonzero is needed for them.

The nodal derivative proof reuses the previous affine fold and
observes its Horner value as the product of the nine differences
from the omitted stage. For the scalar factors, the integer cubic
also factors over every commutative ring at the selector root:
\[
 \delta_{\mathrm{num}}=-54(X-D)(X-4D)(X-7D),
\]
where \(X\) is the integer packet's scaled moving clock. This
algebraic identity does not assume that any difference is a unit.

The [receipt](LEGACY-DIVISOR-REPLAY.json) records strict compilation
and independent kernel replay on Lean 4.34.1 and 4.36.0, using the
[same setup as the legacy weight proof](LEGACY-WEIGHT-READ.md).
The earlier weight-only sources remain available at
[their original revision](https://github.com/dzhang314/RKResearch/tree/44f93b23d131e80c1355d56c5a89c49e28f6a710/ai-generated/research/sdirk8-packed-seed-proof).
The grouped product's remaining factor and scale identities, the
reciprocal equation, the actual real root, and tableau order are
separate obligations.
