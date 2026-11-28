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

## Replay

Run these commands from this directory with Python 3.10 or later:

    python3 -B lift.py --exponent 32 --output /tmp/dirk11-331-power32.json
    cmp tableau-331-power32.json /tmp/dirk11-331-power32.json
    python3 -B verify.py

The original residue tableau has a pinned end-to-end Lean proof.
This higher-power extension is an exact arithmetic certificate, not
an end-to-end Lean theorem.
