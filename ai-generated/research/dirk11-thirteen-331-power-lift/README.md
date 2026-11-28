# A 13-stage DIRK11 tableau through characteristic 331^32

The [characteristic-331 tableau](../dirk11-thirteen-f331-k3/README.md)
has a fixed-support lift through exponent **32**. For every integer
1 ≤ k ≤ 32, reducing [the highest literal](tableau-331-power32.json)
gives an exact order-11, 13-stage ordinary DIRK tableau over any nonzero
commutative ring of exact characteristic 331^k.

The two exact replays check all 3,047 normalized rooted order equations
through order 11. The lift checks these equations at each successive
precision using child-index multisets. The independent check at
exponent 32 instead generates the catalogue by adding one leaf in all
possible places. Its order-12 bush defect has residue 125 modulo 331,
so it is a unit at every listed precision and remains a unit under
the canonical map to the target ring. The first diagonal is zero and
the second diagonal has residue 89, so it too is a unit and the
method is genuinely DIRK.

## Fixed-support lift and clock separation

Keep the 79 originally nonzero matrix entries and seven nonzero weights
as the only variables. The Jacobian of the normalized order equations
in those variables has rank 86 modulo 331. The replay obtains its
columns by changing one coordinate by 331 and taking the divided
difference modulo 331², and records its independently selected 86
pivot rows. For each new digit it solves those pivot equations, then
checks **every** rooted equation modulo the new precision.

This proves uniqueness of the supported lift at every attained
precision: a first differing digit would lie in the kernel of the
full-rank Jacobian. The two initially equal clocks at physical stages
2 and 5 are 83259 and 25003 modulo 331², respectively. Thus imposing
their equality together with this exact support would already prevent
the first lift. This does not constrain reconstructions that allow
the support to change.

The pivot equations alone determine a compatible candidate in the
331-adic integers. The remaining equations have been verified only
through exponent 32. No 331-adic, characteristic-zero, or real
tableau is claimed from the finite checks.

## A moving-clock family

The clock separation above is a **fixed-support** obstruction. The
same certified base literal admits a one-parameter family over every
ring in the theorem. In particular the stage-2 clock can be set equal
to the stage-5 clock without increasing the stage count. Relative to
the published literal, this specialization makes exactly one previously
zero entry nonzero, namely the tap A[6,3] (one-based indexing). It is
1655 modulo 331² and vanishes again modulo 331.

Let u and v be the original stage-2 and stage-3 clocks. The parameter t
may be any element for which t and t−v are units. Here v is a unit
(it is 204 modulo 331). Keep the weights and all other clocks fixed.
Use (t/2,t/2) for the first two entries of row 2, with all further
entries zero. For each row i ≥ 3, write (h,j,k) for the entries in
columns 1, 2 and 3. Replace this triple by (h′,j′,k′), where

    j′ = j u (u − v) / [t (t − v)]
    k′ = k + j u (t − u) / [v (t − v)]
    h′ = h + j + k − j′ − k′.

The old triple evaluated on the clock nodes (0,u,v) and the new one
evaluated on (0,t,v) give the same weighted sums for polynomials of
degree at most two. In particular the row sums for i ≥ 3 are unchanged.
The first and second diagonal entries are still zero and a unit,
respectively, so the family remains ordinary DIRK.

To prove the full order conditions, work first in the coefficient
ring Z/(331³²). Write D = t(t−v). Multiplying any entry of the modified
stage matrix by D gives a polynomial in t of degree at most three,
as is immediate from the three formulas and the linear second row.
The stage weight for a tree of size r is homogeneous of degree r−1
in the matrix entries: each child contributes one matrix action and
its own stage weight, so the total degree counts tree edges. Thus the
normalized order defect multiplied by D^(r−1) is a polynomial of
degree at most 3(r−1) ≤ 30 for r ≤ 11. All 3,047 defects vanish at the
31 samples t = 1,…,31, checked by the arithmetic replay below. At
these samples D is a unit, and the Vandermonde matrix of evaluations
has unit determinant because the sample differences are all units.
All coefficients of every cleared defect therefore vanish. Reduce
and map the coefficients to the target ring, then cancel the unit
D^(r−1), to get the order conditions for any allowed t.

The order-12 bush defect is unchanged: the stage-2 weight is zero
and all other clocks are fixed. Its residue 125 modulo 331 makes
it a unit, so the order is exactly 11. The stage-5 clock is 178
modulo 331, so t = c₅ is an admissible choice (it is neither 0 nor
v modulo 331). This family concerns only the finite precisions
in the theorem and does not establish existence over the 331-adic
integers or the reals.

## Replay

Run these commands from this directory with Python 3.10 or later:

    python3 -B lift.py --exponent 32 --output /tmp/dirk11-331-power32.json
    cmp tableau-331-power32.json /tmp/dirk11-331-power32.json
    python3 -B verify.py
    python3 -B moving_clock.py

The original residue tableau has a pinned end-to-end Lean proof.
The higher-power extension and the moving-clock family use exact
arithmetic certificates, not end-to-end Lean theorems.
