# Original real DIRK14 M6: one reverse core and two forward cores require nonzero numerical q pools

**Exact scope.** A real ordinary order-14 lower triangular
RK tableau of width 19, with full E11, the original double
gain E7 to E8, and actual invariant-core dimensions k=1,z=2,
cannot have zero q pools on every numerical clock.
In particular this excludes neither the nonzero-pool
part of this cell nor any k=2 branch. The unrestricted
real DIRK14 interval stays 19–21.

The [original E10 certificate](../dirk14-m6-one-reverse-two-forward-zero-pool-true-e10/README.md)
earns an actual node-local cubic d spanning U_r,
exactly eight raw q-supported labels, and
E10=Ann d=B∞, by the original M6 grades. This is
neither E8=B8 nor a statement that individual
ordinary weights or signed q coordinates vanish.
At saturation it also provides the true M4=U_r+qL
and M5=U_r+qL P1, with the actual simple exception
at the root of L. The following cases exhaust the
original fifth and fourth ranks by their actual
backward caps and strict pure growth:

| Original rank | Exact independent exit |
|---|---|
| f5=3, so f4=2 and the fourth is noninvariant | [Literal h masks, E10 class algebra, and paid fifth-debut obstruction](../dirk14-m6-one-reverse-two-forward-unsaturated-zero-pool-exclusion/README.md) |
| f5=4 and F4=U_f | [True compensated forward bank through F7](../dirk14-m6-one-reverse-two-forward-zero-pool-invariant-fourth-exclusion/README.md) |
| f5=4 and F4!=U_f, allowing f4=2 or 3 | [Actual reverse-last class quotient and three weighted proper debuts](../dirk14-m6-one-reverse-two-forward-zero-pool-escaping-fourth-exclusion/README.md) |

All cases explicitly distinguish the raw duplicate
weights, the signed class sums, and a numerical
q pool. Repeated numeric terminal clock 1 is
handled by retaining the literal terminal as
its own class. No f5=4 product is spent in the
unsaturated result, and no different M5 rank
opening is used as a hypothesis.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

This dispatcher pins the actual branch endpoints.
No new arithmetic or Lean check is asserted.
