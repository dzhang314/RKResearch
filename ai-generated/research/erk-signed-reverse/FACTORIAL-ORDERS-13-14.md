# Smaller factorial-unit ERK tableaux at orders thirteen and fourteen

There is a 29-stage explicit Runge–Kutta tableau of exact order
13 over every nonzero commutative unital ring in which \(13!\)
is invertible. There is a 32-stage tableau of exact order 14
under the corresponding \(14!\) hypothesis. These improve the
previous uniform bounds of [30](tableau-13-weighted.json) and
[33](tableau-14-weighted.json). The smaller upper bounds over
the real numbers are unchanged. These are literal certificates
with exact arithmetic replays, not Lean certificates.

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
