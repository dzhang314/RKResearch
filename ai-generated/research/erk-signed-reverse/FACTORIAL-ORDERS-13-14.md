# Smaller factorial-unit ERK tableaux at orders thirteen and fourteen

There is a 29-stage explicit Runge–Kutta tableau of exact order
13 over every nonzero commutative unital ring in which \(13!\)
is invertible. There is a 32-stage tableau of exact order 14
under the corresponding \(14!\) hypothesis. These improve the
previous uniform bounds of [30](tableau-13-weighted.json) and
[33](tableau-14-weighted.json). The smaller upper bounds over
the real numbers are unchanged. Both literals have exact arithmetic
replays. The [29-stage order-13 certificate](../../lean/audit/augmented-order/erk13/README.md)
and the [32-stage order-14 certificate](../../lean/audit/augmented-order/erk14/README.md)
check exact orders 13 and 14 on Lean/Mathlib 4.34.1 and 4.36.0.
The smaller paired constructions below still have arithmetic replays,
not native Lean certificates.

The [order-13 literal](order-13-factorial-29/tableau-13-factorial-29.json)
uses a seven-donor projected reverse chart. A retuned grade-six
forward chart and two tiers of receiver compensation preserve
the forward pairings while allowing endpoint aliases.
The [order-14 literal](order-14-factorial-32/tableau-14-factorial-32.json)
instead uses two reverse modes: two donor rows are removed and
one asymmetric scalar site is added. These descriptions explain
the stage savings; the proof of order below checks the final
literal tableaux directly, without having to reconstruct either
chart.

The common coefficient denominators divide \((13!)^4\) and
\((14!)^4\), respectively. The verifier scales \(A,\mathbf b\)
by the common denominator \(D\), forms each Butcher weight vector
recursively from the children, and compares the integer numerator
of the elementary weight times the tree factorial to \(D^{|t|}\).
The 20,299 conditions through order 13 and 53,272 through order 14
all vanish exactly. Polynomial evaluation and the allowed
inverses transport every equality to any of the stated rings.

Exactness survives reduction as well. The normalized order-14
defects for the order-13 tableau include \(53/66\) and \(11/675\);
their integer combination with coefficients \(330,-16200\)
is one. The order-14 tableau has a normalized order-15 defect
\(1/2\), a unit in every allowed coefficient ring. Thus the
next-order conditions cannot all vanish after any such
coefficient change.

## Replay

From this directory, run:

~~~sh
python -B verify.py 13 --all --stages 29 \
  --literal order-13-factorial-29/tableau-13-factorial-29.json \
  --witness order-13-factorial-29/witness-13-factorial-29.json
python -B verify.py 14 --all --stages 32 \
  --literal order-14-factorial-32/tableau-14-factorial-32.json \
  --witness order-14-factorial-32/witness-14-factorial-32.json
~~~

The two witness files give the actual nested rooted trees.
The previous verifier commands and literals are unchanged.
## One fewer stage over fields and local rings

Every field, every local ring and every nonzero commutative ring of
finite characteristic in which the relevant factorial is invertible
admits **28 stages at order 13** and **31 at order 14**. These are
upper bounds for ordinary explicit methods, not minima and not new
upper bounds over the reals.

The [shared constructor](projected_middle.py) projects away two
reverse coordinates in both cases. For order 13, retain six rows of
the [eight-row chart](SHARP-PAID-ERK-GRADE-FIVE.md) instead of seven.
For order 14, retain the same nine rows but remove one scalar site.
The two grids use the origin and both signs of the following radii
in the centered reverse coordinate:

- Grid 1: (1,2,3,4,5,6), all divided by six.
- Grid 2: (1,2,3,6,7,8), all divided by six.

Each grid gives (11+6+13-2=28) or (11+9+13-2=31) stages after the
two endpoint identifications. There are seven measurements for seven
unknowns, so the reconstruction now uses rational inverses, rather
than requiring a left inverse over the factorial localization.
This is why one must check the actual denominators for each grid.

The [pair replay](verify_projected_pair.py) pins four JSON digests and
denominators. It regenerates each tableau, checks its digest, and
runs the same exhaustive literal verifier and the same next-order
witnesses as above. For each order, the gcd of its two denominators
divides the fourth power of the corresponding factorial. Consequently
the denominators generate the unit ideal in every admissible ring.

In a local ring at least one denominator must then be a unit. In
finite characteristic, decompose the ring into its prime-power
characteristic factors by the Chinese remainder theorem. In each
factor one of the two denominators is prime to its characteristic
and hence invertible. Combine the tableaux entry by entry in the
product of the factors. The same next-order defects hold in each
factor. This argument does not give a single shorter tableau over the
factorial localization or imply the shorter bounds over arbitrary
nonlocal rings.

From this directory, run `python -B verify_projected_pair.py`.
For either individual shorter tableau use, for example,
`python -B projected_middle.py 13 --grid 2` to print the JSON.

The [shared denominator split and two palm tests](PALM-TRANSPORT.md)
extend the paired exact-order bounds to admissible algebras over clean
rings, including some nonlocal rings of characteristic zero. This
extension uses written mathematics and exact arithmetic, not native Lean
certificates for the paired tableaux.
