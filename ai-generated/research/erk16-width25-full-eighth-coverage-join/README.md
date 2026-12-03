# Original width-25 full-eighth chart: exact current coverage

Consider an original strict explicit width-25 tableau of
ordinary order sixteen, over a field of characteristic
zero or \(103\). This note concerns **only \(f_8=10\)**,
where \(f_j\) is the original pure rank in grade \(j\)
(rooted size minus one). It joins the scoped exclusions
below and isolates the remaining cells. It does not
give an unrestricted width-25 exclusion or a larger
unconditional stage floor.

Write \(S\) for the distinct reflected quadratic-seed
labels, \(m\) for the number of physical seed rows,
and \(h\) for the original compensated nonorigin blind
rank. Let \(r\) be the actual fifth fit rank whenever the
single fifth advance has earned it. These counts and
grades always refer to the original physical tableau.

## 1. The maximal seventh rank is closed in both domains

The [maximal-middle ingress](../erk16-width25-maximal-middle-band-ingress/README.md)
applies at \(f_7=9,\ f_8=10\), earns the full original
band and excludes fewer than seven seed labels.
The [exactly-seven proof](../erk16-width25-maximal-middle-seven-seed/README.md)
excludes equality over every paid field. For \(|S|\ge8\),
the [positive-fit exit](../erk16-width25-codim-two-positive-fit-rank/README.md)
and the [rank-zero exit](../erk16-width25-codim-two-rank-zero/README.md)
finish in characteristic zero. In positive paid
characteristic the remaining rank-zero
[necessary prime list](../erk16-width25-codim-two-rank-zero-finite-residual/README.md)
is \(17,31,163,953,1327\), so \(103\) is also excluded.
No conclusion in those five residual primes follows here.

## 2. Lower seventh rank and a single fifth advance

The [lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md)
gives \(f_7=7\) or \(8\), at least seven distinct seed
labels, and the actual band. If \(f_6=6\) then \(f_5=5\).
The fifth fit then has rank zero or two. The zero case
with \(f_7=7\) is excluded there; the only remaining
zero cell here is \(f_7=8,\ h=8\), with \(F_6\) wholly
blind but \(F_7\) not wholly blind. This cell is open.

For positive rank two, the same actual quartic pair
has at least five numerical contrast labels and \(h\ge3\).
If \(|S|\ge8\), then \(m\ge15\), and the physical count
leaves \(h\le4\). At \(h=3\) it leaves at most six
physical contrasts, and **the whole cell is closed**
in characteristic zero and 103:
* Five numerical labels including zero are excluded by the
  [zero-clock proof](../erk16-width25-five-label-zero-clock-arbitrary-repeats/README.md)
  over all paid fields, irrespective of physical repeats.
* Five numerical labels all nonzero are excluded by the
  [dead-origin-safe five-label proof](../erk16-width25-dead-origin-five-nonzero/README.md)
  in the two stated domains, also irrespective of physical
  repeats. In particular no former unearned origin guard
  is needed for this join.
* Six labels, hence exactly six physical contrasts, are
  excluded by the
  [single actual inner stop](../erk16-width25-six-contrast-one-inner/README.md).
  Its physical count independently earns the original
  origin guard, and its good-place proof is in the same
  two domains.

At \(h=4,\ |S|\ge8\), the count instead forces \(m=15\)
distinct seed rows and exactly five physical contrasts.
This single-fifth-advance cell remains open at both
\(f_7=7\) and \(f_7=8\); in the latter the
[seventh-fit rank cap](../erk16-width25-fifteen-seed-seventh-fit/README.md)
earns the whole blind carrier in \(F_7\), **not** a
paid advance of every such axis at grade at most seven.

For \(|S|=7\), the census forces \(f_6=6\). In the
positive \(h=3\) case with five numerical contrasts,
the two five-label scalar/mask proofs above still
apply. The exactly-seven case otherwise remains
unjoined: in particular the six/seven numerical cases
have no general reduction here, and positive bigger
blind rank or the rank-zero \(f_7=8\) case is not
settled. The hypotheses of the six-label proof
above should not be dropped from a coverage claim.

## 3. Lower seventh rank and \(f_6=7\)

This necessarily has \(f_7=8\) and \(|S|\ge8\).
At \(f_5=6\) the actual count and the
[first-mark refund](../erk16-width25-f5-six-first-mark-refund/README.md)
exclude the whole tuple \((6,7,8,10)\) over all paid
fields, without an \(F_4\) assumption.

At \(f_5=5\) the fifth step is double. If \(m=15\),
then the fifteen seeds are distinct by the lower-middle
census. The seventh-fit cap excludes \(h\le3\), and
the [two-mark refund](../erk16-width25-f6-seven-two-mark-refund/README.md)
excludes \(h=4\) over all paid fields. The remaining
double-step chart with \(m=15,\ h\ge5\) or with
\(m\ge16\) is not resolved by these results. In
particular no classification of its actual sixth
generator is imported from the single-step case.

The lower eighth-rank chart, including the
[separate \(f_8=9\) structural census](../erk16-width25-eighth-nine-backward-census/README.md),
is outside this join. The above exclusions therefore
do not change the known numerical floor.
