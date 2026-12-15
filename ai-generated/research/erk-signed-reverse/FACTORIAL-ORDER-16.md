# Exact ERK order sixteen in 43 or 44 stages

The same projected construction gives a **44-stage** tableau of
exact order 16 over every nonzero commutative unital ring in which
\(16!\) is invertible. This improves the previous 45-stage bound.
Two **43-stage** tableaux suffice between them over all such fields,
local rings and finite-characteristic rings. These are upper
bounds; they do not improve the smaller real upper bound.

The [shared constructor](projected_middle.py) reuses the order-15
forward chart and the grade-six reverse bank. It adds three reverse
sites and recovers a missing reverse direction by projection.
The universal construction uses an asymmetric grid. The two
43-stage constructions use symmetric grids with one fewer site.

The 44-stage denominator divides \((16!)^4\). For the 43-stage
pair, the gcd of the two common denominators is
\(475003403534499840000000\), which divides \((16!)^3\).
In an admissible local ring at least one denominator is a unit.
For finite characteristic, apply the same argument to the primes
in the characteristic and combine the tableaux entrywise across
the prime-power factors by the Chinese remainder theorem. This
does not give a 43-stage upper bound over arbitrary nonlocal rings.

## Replay

From this directory, run:

~~~sh
python -B verify_projected_pair.py --order 16
python -B projected_middle.py 16              # 44 stages
python -B projected_middle.py 16 --grid 1     # first 43-stage tableau
python -B projected_middle.py 16 --grid 2     # second 43-stage tableau
~~~

The replay pins the three generated JSON hashes, then checks the
tableaux by [exact graded spans](AUGMENTED-SPANS.md), independently of
the construction. For each tableau the normalized tall and bushy
order-17 defects have coprime numerators, so checking them also
establishes exact order over the stated coefficient domains.
This Python replay uses exact arithmetic. The 44-stage construction
also has a [Lean certificate](../../lean/audit/augmented-order/erk16/README.md);
that certificate does not cover the 43-stage pair.
