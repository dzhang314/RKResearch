# Explicit methods of orders 17 and 18 by the same projection

The [shared constructor](projected_middle.py) gives a **50-stage**
order-17 tableau over every nonzero commutative unital ring with
\(17!\) invertible. This saves one stage over the
[previous universal construction](order-17-factorial-51/README.md).
Over fields, local rings and finite-characteristic rings inverting
the respective factorial, **49 stages** suffice at order 17 and
**56 stages** at order 18. The [57-stage](order-18-factorial-57/README.md)
uniform bound at order 18 remains unchanged. None of these upper
bounds is a minimum or improves the smaller real upper bounds.

## Where the stages were saved

Keep the earlier forward matrices, with 22 rows at order 17 or
27 at order 18. Start from the same eleven reverse rows in both
cases. Instead of adding enough rows for all the reverse polynomial
coefficients, let the quadrature samples supply some of them. The
numbers of additional rows and of missing coefficients sum to four:

| Order | Added reverse rows | Missing coefficients | Live samples | Stages |
|---:|---:|---:|---:|---:|
| 17 | 2 | 2 | 10 | 50 |
| 17 | 1 | 3 | 10 | 49 |
| 18 | 3 | 1 | 8 | 56 |

All use 17 quadrature sites and two endpoint identifications. In
the live samples the missing coefficients must be separated from
a polynomial of dimension seven. The first construction has one
extra sample. The other two require square inverses, for which
we allow extra primes and vary the grid.

## Exact verification

From this directory run:

~~~sh
python -B verify_projected_pair.py --order 17
python -B verify_projected_pair.py --order 18
~~~

To print a tableau, run `python -B projected_middle.py 17` for
the 50-stage method, or use order 17 or 18 with `--grid 1` or
`--grid 2` for the shorter pair.

The [replay](verify_projected_pair.py) pins all five JSON hashes and
common denominators. It passes the generated coefficients to the
independent [graded-span check](AUGMENTED-SPANS.md) for **all**
ordinary rooted order conditions. At grade \(p+1\) it checks the
normalized defects of the bush and of the tree whose root has six
leaf children and a bush of order \(p-6\) as its seventh child.
Their numerators are coprime in each case. Thus the orders remain
exact under the indicated base changes, not just over the rationals.

The 50-stage denominator is \(771571778531264815104000000000\).
The two 49-stage denominators have gcd
\(38279408032847036030976000000000\), and the two 56-stage
denominators have gcd \(24292701251614465173504000000000\).
Each displayed integer divides the fourth power of the relevant
factorial. Hence in a local ring at least one denominator in each
pair is a unit. In finite characteristic choose one tableau per
prime-power factor and combine entrywise by the Chinese remainder
theorem. This does not justify taking one member of the pair over
an arbitrary nonlocal ring. The checks are exact arithmetic, not
Lean certificates.
