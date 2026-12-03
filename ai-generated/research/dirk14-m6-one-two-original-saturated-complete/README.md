# Original real DIRK14 M6 (1,2): the entire saturated fifth rank is impossible

**Exact theorem.** An original real ordinary lower triangular
19-stage order-14 Runge–Kutta tableau with full \(E_{11}\),
actual \(M_6\) double gain \(E_7\to E_8\), and actual core
ranks \((k,z)=(1,2)\), cannot have \(f_5=4\).
This includes both escaping and invariant fourths,
without any signed-pool or physical class assumption
on the original input. It does not exclude width 19
unrestrictedly.

The [original one-two reduction](../dirk14-m6-one-two-original-nonlocal-complete/README.md)
earns nonzero numerical \(q,bw\) pools and a
genuine local nonzero cubic \(d\in U_r\).
The [original saturated escaping exclusion](../dirk14-m6-one-two-live-bw-local-saturated-escaping-complete/README.md)
then forces \(F_4=U_f\).
In this case the [actual invariant class setup](../dirk14-m6-one-two-live-bw-saturated-invariant-no-headed-pole-exclusion/README.md)
§1 gives the full two-carrier class trace
and nonzero multiplier \(R\propto L_r\),
of degree at most one.

## Exhaustive invariant split

1. **No actual head at a root of \(R\).**
   With no optional headless \(q\)-live label,
   or if that label is origin, the off-pole
   invariant theorem above applies, including
   constant \(R\). Otherwise the label is
   proper: the [complete proper headless proof](../dirk14-m6-one-two-live-bw-saturated-invariant-proper-headless-complete/README.md)
   applies. The optional label cannot be the
   forward unit, since it is a nonterminal
   root of \(G=xD\).
2. **An actual head at the affine root \(p\).**
   The optional headless factor is absent,
   since its different root would have to
   divide the same affine \(R\).
   If \(p\) is nonformal, use the
   [actual pure nonformal exclusion](../dirk14-m6-one-two-live-bw-saturated-invariant-nonformal-headed-pole-exclusion/README.md),
   which includes numerically canceled
   \(q\) at \(p\). Otherwise \(p\) is on
   the fixed formal grid, and exactly one
   of the following applies:
   * At forward origin use the
     [headed-origin exclusion](../dirk14-m6-one-two-live-bw-saturated-invariant-headed-origin-pole-exclusion/README.md),
     keeping the arbitrary high charge on
     the unique far ordinary class.
   * At forward unit use the
     [headed-unit exclusion](../dirk14-m6-one-two-live-bw-saturated-invariant-headed-unit-pole-exclusion/README.md),
     whose exceptional sixth moment uses
     its arbitrary actual pure-zero diagonal.
   * At a proper formal head its ordinary
     class is unique and a high-live pure
     exists. If the ordinary class is
     high-silent or a pure precedes it in
     retained inverse order, use the
     [silent or pure-first exclusion](../dirk14-m6-one-two-live-bw-saturated-invariant-headed-proper-pole-pure-first-or-silent-exclusion/README.md).
     The actual complementary ordinary-first,
     high-live chronology is the
     [ordinary-first exclusion](../dirk14-m6-one-two-live-bw-saturated-invariant-headed-proper-pole-ordinary-first-exclusion/README.md).
     The equality of the two numerical clocks
     is used without identifying either actual
     class.

This exhausts all saturated ranks. Combining this
with the separately proved
[unsaturated invariant-fourth exclusion](../dirk14-m6-one-two-live-bw-local-invariant-fourth-complete/README.md),
the remaining original M6 \((1,2)\) possibility
is the live-pool, local-\(d\), \(f_5=3\) **escaping**
fourth. No claim is made here about that residual
or about other original rank cells. The documented
overall real DIRK14 interval stays 19–21.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

The two modes pin every original prerequisite and replay
the distinct invariant endpoints with their canonical
exact receipts. The dispatch is the written proof.
No Lean is used.
