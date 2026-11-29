# Six active quadratic-defect labels are impossible in seventeen real DIRK13 rows

Use the genuine `D1=0` normalization, and let `d=D2` in physical
forward coordinates. Among the branches in the
[Radau-slice analysis](../dirk13-real-seventeen-radau-clean-slices/README.md),
this excludes all `r=6`, where `r` counts distinct numerical labels
with at least one nonzero entry of `d`. The remaining counts are
`r=7` or `r≥12`; no claim of a complete seventeen-stage obstruction.
It also proves individual, not just pooled, zero weight off the
Radau grid in the surviving `r=7` branch.

## An invariant-mask extension of the three-debut test

Let `U⊂F6` be any subspace invariant under multiplication by the
actual physical clock. Its projection to each numerical clock
block is inside `U` by spectral interpolation. Consequently it
is the direct sum of its single-clock blocks `U_x`. On any site
of nonzero pooled output weight the local constant vector is not
in `U_x`, since `b` kills `U⊂F6`. Ordinary degree-twelve
quadrature needs at least seven such sites, hence at least six
nonzero ones. No signs or simple physical labels are needed.

For each site call it detected when the constant on the current
prefix of its block is outside the restriction of `U_x`. This
first happens at a single physical row if it happens at all, and
is monotone. Choose the first three detected distinct nonzero
sites `a,t,z` in chronological order and let `I` end at the third
detection. At each chosen site choose a linear detector supported
on its block through its own detection, zero on the restricted
`U_x`, and equal to one on the constant. Extended by zero it
annihilates all of `U`. This is ordinary vector-space separation
on the physical arrays, not numerical clock collapsing.

For `p=X(X-a)(X-t)(X-z)T`, `T∈P2`, make one vector `u_p∈U`
agreeing with `p(c)` throughout `I`. At `0,a,t,z` use zero. At
any other label already represented in `I`, the local constant
is still undetected, so choose one element of its local `U_x`
matching that prefix constant and multiply it by `p(x)`. Sum the
local elements. The agreement is through the ENTIRE prefix, not
just the three selected rows. Causality makes `A(p(c)-u_p)` zero
there. Both `Au_p` and the genuine residual `A p(c)-Jp(c)`
belong to `F7`; `deg p≤6`, and `J` is integration from zero.
Thus on the three detectors the image of `F7` contains

    ((Jp)(a), (Jp)(t), (Jp)(z)).

These vectors have rank three: zero implies `Jp` would have four
distinct double roots (including zero), yet `deg Jp≤7`. The
joint map of the detectors annihilates `U`, hence `dim F7-dim U≥3`.
Since `dim F7=6`, **every such invariant subspace of F6 has
rank at most three**. This is the invariant analogue of the
[physical ghost-axis bound](../dirk13-real-seventeen-at-most-three-ghosts/README.md).

## All individual weights off the fixed grid are zero in the low-r chart

Now suppose `6≤r≤11`. Because `d` kills all scalar `P10`, its
sum at each individual numerical label is zero (use interpolation
on the actual r active labels). The previous Radau-slice proof
then says the pooled `b` measure is the positive fixed seven-point
origin Radau rule, and every numerical *whole-site* indicator
`v_x` belongs to `E6`: it annihilates `Ann E6=d P4(1-c)`.

At a site of zero pooled `b` the profile of `v_x` is zero by
pairing it against scalar `P6` and using the ordinary positive
integral Gram; thus `v_x∈F6`. For each `u∈E6`, the coordinate
product `v_x u` is a genuine pure of grade at most twelve. Its
output vanishes. Therefore the physical product column `b v_x`
belongs to `Ann E6` and equals `d R(1-c)` for `deg R≤4`.
This polynomial vanishes at the reflected labels of every other
active `d` block, since their actual `b v_x` entries are zero.
There are at least five such labels (or six if `x` has no `d`).
It follows that `R=0` and **each** physical weight in this block
is zero. This is stronger than pooled cancellation, and proves
that every actual nonzero weight lies at a Radau site. It does
not require that all head or ghost clocks lie at Radau sites.

## The local kernel count

Across all numerical blocks define

    U=⊕_x {u supported at x : Σ_{c_i=x} b_i u_i=0
                                 and Σ_{c_i=x} d_i u_i=0}.

This is clock-invariant, lies in `E6` by the `d` tests, and has
zero profile by pairing against ordinary `P6` (the `b` tests).
Thus `U⊂F6`. There are exactly seven blocks with a nonzero local
`b` row, by the individual weight result. There are r blocks
with a nonzero local `d` row. Where both rows are present they
are independent: the local sum of `b` is the strictly positive
Radau weight and that of `d` is zero. Thus the exact kernel
dimension is `17-(7+r)=10-r`. At `r=6` this is four, in
contradiction with the invariant three-debut test.
