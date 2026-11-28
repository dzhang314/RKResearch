# Four real 15-stage order-ten tableaux with all abscissae in the step

The [non-origin centered tableau](README.md) has four distinct real
embeddings for which all 15 stage abscissae are in \([0,1]\). The
condition is on the row sums of the Butcher matrix, not on their order
in the tableau or on the signs of the weights. It is not a claim of
stability, monotonicity, or a new stage bound.

## The centered literal

The middle root of the cubic for \(\tau=de\) is in the rational interval
\((0.06098473268,0.06098473269)\). At this root both the inner quadratic
for \(d,e\) and the head quadratic for \(a,b\) have distinct real roots.
Both pairs have sum strictly between zero and two, positive product,
and positive \((1-r_1)(1-r_2)\), where \(r_1,r_2\) denote that pair's
two roots. The last condition makes both roots less than one, since
both greater than one would contradict the sum bound. Positive product
and positive sum make both roots strictly positive.

The eleven constant physical abscissae are in \([0,1]\); in particular
the first five are exactly
\[
  0,\quad 1/8,\quad 253/700,\quad 253/388,\quad 3/4 .
\]
The other four abscissae are the complements of the two inner and
two head roots. Independently choosing their order in each pair gives
four ordered tableaux, all of exact order ten. The other real-splitting
cubic root is negative: its inner product \(de=\tau<0\) gives an inner
root below zero and hence a physical abscissa above one.
At the third cubic root the inner discriminant is negative. This gives
exactly four in-step tableaux out of the eight real embeddings of
the centered field (signature \((8,2)\)).

## Comparison with the earlier two literals

The [original triadic](../erk10-fifteen-q3/README.md) and
[dyadic](../erk10-fifteen-q2/README.md) fields are both totally real.
For each of their three cubic roots, the remaining two monic
quadratics split with positive discriminant. Each field therefore
gives 12 real ordered tableaux. Along with the eight above, that is
32 distinct real ordered tableaux from these three literals. Within
each literal, the physical row sums recover the coefficient field
generators. Between the three literals, physical abscissa 11 is
respectively \(-1/3,3,1/2\), so there is no overlap, and neither
of the first two literals has all its abscissae in the step.
The already certified rooted equalities and nonzero next-order
defect transport through every field embedding.

## Exact replay

Run `python3 -B verify-real-embeddings.py` from this directory
and compare `real-exact.txt`. The standard-library code uses only
rational interval operations and exact integer square-root bounds for
its branch evaluations. Three disjoint intervals with opposite
endpoint signs exhaust the roots of each cubic. It checks the two
quadratic discriminants and evaluates all 15 literal clock
coordinates on every real branch, not just the fixed outer clocks.

The companion Lean module independently checks the cubic and
quadratic sign receipts, the centered in-step quadratic inequalities,
and the eleven constant abscissae. It is core Lean and was checked
on 4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1. The embedding argument
and its connection to the literal tableau are mathematical; this is
not a new native rooted-tree certificate. To regenerate its exact
coefficient data, run:

```sh
python3 -B generate-real-scalars.py /tmp/ERK10RealEmbeddingScalars.lean
cmp /tmp/ERK10RealEmbeddingScalars.lean \
  ../../lean/RKCert/ReviewedNative/ERK10RealEmbeddingScalars.lean
```
