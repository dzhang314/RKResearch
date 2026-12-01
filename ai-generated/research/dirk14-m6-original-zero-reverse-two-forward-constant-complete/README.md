# Real DIRK14 width 19: original M6, no reverse core, two forward cores, constant reflected factor

**Scoped theorem.** A real ordinary order-14 lower triangular
RK tableau of width 19 cannot have full E11, original M6 double
gain E7 to E8, invariant-core dimensions k=0, z=2, and actual
reflected cubic d a nonzero constant multiple of the reverse head q.
This concerns original physical stages; it never deduces an
unrestricted width-19 exclusion. The real interval stays 19–21.

The original rank bands and literal endpoint hypotheses are already
bound in the [original M6 low-core proof](../dirk14-m6-original-low-core-exits/README.md).
Nonzero d may be scaled to d=q in this cell. The forward band yields
f5<=4, and f5>=3 by true strict pure growth from f3=1. No lower flags
or stage deletions are asserted after normalization. The dispatch is:

| Original partition | Exact exit |
| :--- | :--- |
| Every numerical q pool is zero, regardless of constant or affine reflected factor | [Zero-pool two-forward-core exit](../dirk14-m6-corefree-two-forward-zero-pool-exclusion/README.md) |
| Some numerical q pool is nonzero; actual f5=4 | [True grade-five tests and degree-ten signed products](../dirk14-m6-corefree-two-forward-constant-saturated-fifth-exclusion/README.md) |
| Some numerical q pool is nonzero; actual f5=3; U_f has two literal b=q=0 coordinate axes | [Unsaturated two-literal-ghost transfer](../dirk14-m6-corefree-two-forward-constant-unsaturated-two-ghost-exclusion/README.md) |
| Some numerical q pool is nonzero; actual f5=3; U_f lacks those two literal axes | [Unsaturated genuine signed duplicate](../dirk14-m6-corefree-two-forward-constant-unsaturated-signed-duplicate-exclusion/README.md) |

The last case first derives one actual cubic coordinate ghost and a
second clock-local grade-six line g, then proves exactly two physical
q-live entries at g's clock, not two more ghosts. Its exact exclusion
keeps both original rows throughout. If the clock is a root of the
fixed forward quintic and both rows are early, the decisive read is
the true grade-seven A(CR) on the two different g amplitudes. In all
other placements the chronological two-cut uses the true reverse row
at a and a one-coordinate grade-six prefix correction, without
ascribing an early copy to an unavailable actual row read.

Together with the zero-pool exit, the remaining original M6 cell with
k=0,z=2 requires **nonzero numerical q pools and a genuinely affine
reflected factor** d=q L_r, with nonconstant L_r. This dispatch does
not transfer q's true E10 annihilation to that affine case. Other
ranges of k,z and other placements of the extra gain are unaffected.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The manifest binds the four exact cited case endpoints. There is no
new compiler or scalar assertion in this dispatch.
