# Exact order fourteen for the 32-stage explicit tableau

The [32-stage tableau](../../../../research/erk-signed-reverse/order-14-factorial-32/tableau-14-factorial-32.json)
has exact order 14 over every nonzero commutative unital ring in
which \(14!\) is a unit. The Lean theorem `exists_32` gives one strict
explicit tableau that satisfies every order condition through 14 and
fails order 15. This certifies the existing upper bound, not the smaller
real or paired bounds.

The shared checker verifies 2,439 graft pairs on 200 basis vectors
instead of enumerating 53,272 rooted-tree conditions. The failure of
order 15 is checked on [one tree](../../../../research/erk-signed-reverse/order-14-factorial-32/witness-14-factorial-32.json).
Twice its integer balance is \(D^{15}\), where the common
coefficient denominator \(D=363212671966554009600000\) divides
\((14!)^4\). This rules out order 15 after every allowed coefficient map
without assuming that 15 is invertible.

The [shared recipe](../README.md#generate-and-check-the-packets)
generates [24 modules](GENERATED-SHA256SUMS), totaling 1,078,718 source
bytes. The static data are split into two providers for the older
compiler's artifact size limit; the tableau and checked equations
are unchanged. [Audit14.lean](Audit14.lean) checks the theorem and
the next-order exclusion on Lean/Mathlib 4.34.1 and 4.36.0. See the
[replay receipt](REPLAY.json) and [identical audit output](Audit14.log).
There was no whole-package or Lean 4.37 RC replay.
