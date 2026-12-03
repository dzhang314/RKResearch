# Complete seventh-seven, eighth-ten exclusion at exactly seven seed labels

Let a strictly explicit original 25-stage tableau have
ordinary order sixteen over a characteristic-zero field
or over characteristic \(103\). Suppose the original
pure ranks, in rooted grade (tree size minus one),
satisfy \(f_7=7,\ f_8=10\), and the reflected quadratic
seed has exactly seven numerical labels. **No such
tableau exists.** This is a written join of independently
pinned original-coordinate proofs. It does not close
other eighth ranks or assert an unrestricted width-25
exclusion or a new stage bound.

## 1. The simultaneous numerical and physical budget

Use \(c=A\mathbf1,\ y=1-c\) and
\(d=2A^{\mathsf T}(yb)-y^2b\).
The [original census](../erk16-width25-full-eighth-lower-middle-census/README.md)
gives \(f_5=5,f_6=6\), the true full \(E_8\) band,
positive actual fifth fit of rank two, the genuine
quartic/tertiary base pair \((Q,P)\), and at least five
numerical labels of its true contrast \(V=ybQ(y)-dP(y)\).
Let \(h\) denote original nonorigin blind rank, \(m\)
the number of physical seed rows, \(v\) the number of
numerical contrast labels and \(k\) the number of
physical contrast rows. The origin is not silently
counted in the nonorigin blind carrier.

The signed \(d\)-pools vanish at all seven seed labels,
so \(m\ge14\). The positive single-advance rank gives
\(h\ge3\). With the separate original terminal the
budget is \(m+h+k+1\le25\) and \(5\le v\le k\).
Thus \(h\in\{3,4,5\}\); at \(h=5\) only \(v=5\)
is possible, and at \(h=4\) only \(v=5,6\).

The [actual clock span lemma](../erk16-width25-seven-seeds-seventh-seven-blind-outside/README.md)
gives \(\dim(F_7+CF_7)=8\) and seed restriction rank
\(\min(5,s)\), where \(s\) is the number of seed
labels with \(Q\ne0\). Its seed kernel is contained
in the rank-\(h\) blind carrier. In particular \(s\ge5\)
if \(h=3\) and \(s\ge4\) if \(h=4\).
At a seed-only nonzero \(yb\)-pool,
the pointwise fit and zero signed \(d\)-pool force
\(Q=0\), so at most \(7-s\) such labels occur.
There must be at least eight nonzero \(yb\)-pools:
otherwise their monic hull of degree at most seven
would annihilate its own degree's worth of
\(Y\)-weighted moments, contrary to the paid Cauchy
Gram. These counts distinguish a numerical pool
from the number of actual contributing rows.

## 2. Rank-three blind carrier

* **Five numerical labels.** If a numerical forward
  zero is present, use the
  [zero-label five-contrast proof](../erk16-width25-five-label-zero-clock-arbitrary-repeats/README.md).
  If none is zero, use the
  [dead-origin-safe five-nonzero proof](../erk16-width25-dead-origin-five-nonzero/README.md).
  Both are directly scoped to the true grade-four mask
  and permit original physical repeats. Thus this
  step does not invoke the earlier unearned physical
  origin guard in the lower-middle census. In fact
  seven physical contrast rows could not occur in
  this subcase: \(14+3+7+1=25\) would leave no extra
  contributor to \(yb\), and the five contrast
  labels plus at most \(7-s\le2\) seed-only pools
  cannot supply eight nonzero numerical pools.
* **Six numerical labels.** The
  [guarded six-contrast transfer](../erk16-width25-seven-seeds-six-contrast-guarded-transfer/README.md)
  closes \(m=15\) and the earned true-contrast or
  \(Q(1)=0\) origin arms without any unwarranted
  dead-origin reduction. The
  [literal repeat and numerical-zero proof](../erk16-width25-seven-seeds-six-contrast-repeat-zero/README.md)
  closes every repeated physical case and the dead
  origin with a separate numerical zero contrast.
  Finally the
  [dead-origin six-nonzero proof](../erk16-width25-seven-seeds-six-contrast-dead-origin/README.md)
  closes the unassigned physical origin with six
  distinct nonzero forward contrast clocks.
  No larger blind rank is imported into those proofs.
* **Seven numerical labels.** The count is exactly
  \(14+3+7+1=25\). The
  [direct seven-contrast proof](../erk16-width25-seven-seeds-seven-contrast-nine-pools-103/README.md)
  earns the true contrast origin and its actual
  marks from this saturated layout, closes eight
  pools in both stated domains, and closes nine
  pools in characteristic \(103\). Its
  [separate good-place transfer](../erk16-width25-seven-seeds-seven-contrast-nine-pools-charzero/README.md)
  closes nine pools over characteristic zero.

## 3. Rank-four and rank-five blind carriers

For \(h=4,\ v=5\) the
[complete rank-four five-contrast dispatch](../erk16-width25-seven-seeds-rank-four-five-contrast-dispatch/README.md)
covers repeated physical rows, dead and other original
origins, and the possibly extra live zero-seed row
with its eight/nine-pool split. The extra ninth pool
was not discarded by counting only the five contrasts.

For \(h=4,\ v=6\) the count \(14+4+6+1=25\)
forces six distinct actual contrasts and origin seed
or true contrast. Each contrast is a nonzero \(yb\)-pool:
its unique actual contrast contribution is nonzero and
the seed contributions at that clock sum to zero by
the literal fit and the vanishing signed \(d\)-pool.
There can be at most \(7-s\le3\) additional seed-only
pools, so there are eight or nine in total. The
[eight-pool proof](../erk16-width25-seven-seeds-rank-four-six-contrast-eight-pools/README.md)
closes both original origin types for eight.
For nine, the
[genuine seed-origin proof](../erk16-width25-seven-seeds-rank-four-six-contrast-nine-pools-seed-origin/README.md)
closes one origin type, and the
[grade-twelve true-origin pairing](../erk16-width25-seven-seeds-rank-four-six-nine-true-origin-exit/README.md)
closes the other. The latter includes the independently
earned nonzero partner and does not require a
singleton leakage, exact first position, or a
reducible pencil.

For \(h=5\) we have \(m=14,\ v=k=5\) by the
saturated physical count, hence \(m+h=19\).
The
[complete saturated five-contrast dispatch](../erk16-width25-five-contrast-root-one-reverse-only/README.md#4-the-saturated-positive-original-chart-regardless-of-partner)
covers both original origin types and also the
zero partner, in the two stated domains. None of its
applications needs a dead-origin shortcut, since
all 25 physical roles are accounted for.

This exhausts the simultaneous rank-seven,
eighth-ten, exactly-seven-label cell. The larger
seed census (including its separate zero-fifth
case) and \(f_8\le9\) are outside this theorem.
