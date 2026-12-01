# Original real DIRK14 M6: the zero-reverse, two-forward core cell is impossible

**Exact scope.** No real ordinary order-14 lower triangular
RK tableau of width 19 with full E11 and its original double
gain E7 to E8 has actual invariant cores k=0,z=2. Together
with the earlier z=0 and z=1 results stated below, this
excludes **k=0 in the original M6 gain**, not the entire
gain or unrestricted width 19. The real interval is still
19–21. Other gain locations are unaffected.

Use the actual [original M6 flags](../dirk14-m6-original-low-core-exits/README.md):
the literal marked endpoints, true forward/reverse strips
and ranks up to f7, M7^0, and the real C(2) premise already
derived at the original width-19 tableau. Here the actual
cubic adjoint d is a nonzero constant/affine polynomial
multiple of q, not a higher-flag numerical surrogate.
The true f5 is either 3 or 4 by the cap U_f+wP1 and
strict growth; if f5=3 then f4=2 and noninvariance gives
F4=span(h,v) with actual head v=w+u (u∈U_f). In the
genuinely affine case normalize d=q(C−ρ). The actual
pair with E6 gives q(C−ρ)v=qP(c), deg P<=5. The
actual cubic line satisfies d h=0 pointwise by its
localized true grade-three read in qP5, even
at numeric ρ, and there are at least thirteen
nonzero q numerical pools. Thus the active or
inactive status P(ρ)=0 is unaffected by adding
a multiple of h to v or nonzero rescaling.

The actual exhaustive dispatch for k=0,z=2 is:

| Original partition | Independent exit |
|---|---|
| Every numerical q pool is zero | [True two-forward zero-pool exit](../dirk14-m6-corefree-two-forward-zero-pool-exclusion/README.md) |
| Nonzero pool and constant reflected d∝q | [Whole constant-reflected dispatch](../dirk14-m6-original-zero-reverse-two-forward-constant-complete/README.md) |
| Nonzero pool, genuine affine reflected factor and f5=4 | [All five saturated terminal cases](../dirk14-m6-corefree-two-forward-affine-saturated-complete/README.md) |
| Nonzero pool, affine reflected, f5=3, P(ρ)!=0 and nonliteral second core | [Inactive signed duplicate](../dirk14-m6-corefree-two-forward-affine-unsaturated-inactive-signed-duplicate-exclusion/README.md) |
| Nonzero pool, affine reflected, f5=3, P(ρ)!=0 and both axes literal b=q=0 | [Inactive literal two-axis proof](../dirk14-m6-corefree-two-forward-affine-unsaturated-inactive-two-ghost-exclusion/README.md) |
| Nonzero pool, affine reflected, f5=3 and P(ρ)=0 | [Genuine active physical pole](../dirk14-m6-corefree-two-forward-affine-unsaturated-active-reflected-exclusion/README.md) |

The f5=3 inactive split is exhaustive:
by pointwise q(C−ρ)v=qP there is no raw q at
ρ when P(ρ)!=0; by d h=0 and b h=0, every
row touched by the local h is a literal
b=q=0 coordinate ghost. Thus there is
at least one literal axis, and the
two alternatives above distinguish
the exact whole U_f, not just zero
numerical masses. The active branch
does not assume any literal core
axis and does not use an inactive
plateau or saturated products. Its
true grade-five source finds the
unavailable axis clock before
its exact all-position norm.

Finally the [original low-core theorem](../dirk14-m6-original-low-core-exits/README.md)
excludes z=0 and bounds z<=2,
and the [original k=0,z=1 dispatch](../dirk14-m6-original-zero-reverse-one-forward-complete/README.md)
excludes z=1, including both
reflected factors. Consequently
k must be one or two in the
original M6 gain. The remaining
z=1 cells use a local h and
nonzero numerical q pools by the
low-core theorem; z=2 still requires
independent treatment at both
reverse-core dimensions. This does
not import any proof from M5, where
the true rank and E8 bands differ.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The manifest pins the exact case
endpoints and the k=0 corollary
without new scalar or Lean code.
