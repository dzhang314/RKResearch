# Twenty-five explicit stages at order sixteen over arbitrary coefficient rings

**Theorem.** Let \(R\) be a nonzero commutative unital ring.
Any ordinary explicit Runge–Kutta tableau of denominator-cleared
order at least sixteen over \(R\) has at least **25 stages**.
There is no characteristic, ordering, sign, or nonzero-weight
hypothesis on the coefficient ring.

This raises the all-ring lower bound from 24 to 25. The
char-zero and ordered-field entries were already 25. The
proof is a written theorem with exact arithmetic replays
and established structural dependencies, not an end-to-end
native Lean theorem. It gives no new upper bound.

## 1. The actual tableau over a paid field

First let \(K\) be a field with \(16!\ne0\). The
[paid physical ingress](../erk16-paid-physical-weak-ingress/README.md)
uses the actual order equations to exclude every width below 24.
At exactly 24 its two scalar alternatives exhaust the original
strict tableau. They use the same true numerical trace
\(V=yb\,Q(y)-dP(y)\) and its original support.

* In the **weak-four** alternative, there are four numerical
  contrast labels (possibly with repeated physical rows).
  The exact four-label hull multiplied by \(Q\) annihilates
  the seven required \(X\)-weighted global tests. The
  physically latest contrast row has nonzero reflected clock
  \(a\) and \(Q(a)\ne0\); the actual reverse primitive gives
  the two first stopped moments there. When \(\deg Q\le3\)
  the [paid low-degree exit](../erk16-paid-low-degree-weak-ports/README.md)
  excludes this. For \(\deg Q=4\), the actual latest row of
  a different clock \(c\) pays the masked reverse test
  \(I_{0,c}(X(X-a)Q)=0\), since every later active row
  has clock \(a\). The
  [all-paid quartic exit](../erk16-paid-weak-four-quartic-second-stop/README.md)
  excludes it. No injectivity of the whole clock map is used.
* In the **weak-five** alternative there are exactly five
  actual contrast rows, namely the original origin and four
  distinct nonzero nonunit clocks \(u,a,h,z\) in physical
  chronology. Put \(q(X)=Q(1-X)\). The actual forward mask
  and actual reverse output give the two outer pairs,
  with \(q(u)q(z)\ne0\), and the contrast moment law gives
  the six \(X(1-X)\)-weighted global tests. For degrees
  through two use the same paid low-degree packet; in
  degree three the
  [opposite-end cubic exit](../erk16-paid-weak-five-cubic-reflected-exit/README.md)
  treats all paid characteristics. In degree four the
  [projection arithmetic](../erk16-paid-weak-five-quartic-projection/README.md)
  puts both actual outer parameters \(u,v=1-z\) on the
  degree-seven hull outside three certified primes. The
  [integer hull certificate](../erk16-paid-weak-five-quartic-parameter-hull/README.md)
  excludes a pair on that hull in every paid field. In the
  three remaining characteristics, the
  [exceptional-fibre proof](../erk16-paid-weak-five-quartic-exceptional-primes/README.md)
  uses the genuine cost-two forward mask at \(a\) and the
  cost-one reverse mask at \(h\) to exclude all geometric
  pairs. Their factors kill precisely the earlier origin
  and \(u\) on the forward side, and the later \(z\)
  on the reverse side. Both tests are earned from the same
  original tableau within the supplied rooted grades.

This excludes width 24 and hence proves the stated bound over
every field with \(16!\ne0\), whether ordered or not.

## 2. Lift back to every nonzero coefficient ring

The denominator-cleared order equation for the tall tree of
size sixteen reads
\[
                       16!\,b^T A^{15}\mathbf 1=1 .
\]
Thus \(16!\) is a unit in \(R\), even if \(R\) has zero
divisors, is nonreduced, or has mixed residue characteristics.
Choose *any* maximal ideal of \(R\). The quotient is a field
and the coefficient map preserves the identity, hence also
the equation above and the invertibility of \(16!\). Its
characteristic is zero or a prime greater than sixteen.
All original cleared rooted equations and all strict
lower-triangular zeros survive entrywise. In that residue
field the paid tree denominators through order sixteen are
units, so the image has exactly the order definition used
in §1 (in particular no loss from clearing denominators).
The number of physical stages is unchanged; a coefficient
becoming zero does not change that count. The field lower
bound therefore applies to the original tableau.

This argument uses a usual maximal-ideal quotient, not
characteristic-zero localization. A nonzero coefficient ring
of small prime characteristic is impossible already by the
tall-tree equation; no additional exception is left.
