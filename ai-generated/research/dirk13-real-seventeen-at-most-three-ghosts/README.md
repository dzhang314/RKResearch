# At most three genuine ghosts in the normalized seventeen-stage DIRK13

For a hypothetical real ordinary DIRK of rooted order thirteen in
seventeen physical rows, make the clock-preserving normalization
`D1=0`. Write `d=D2` in forward coordinates. Then among the rows
there are at most **three** with `b_i=d_i=0`. These are exactly the
*genuine ghosts* of the [Radau-slice analysis](../dirk13-real-seventeen-radau-clean-slices/README.md),
not merely rows of zero weight or nominally silent internal roles.
Together with the [grade-four confinement](../dirk13-real-seventeen-fourth-grade-ghosts/README.md),
there are exactly two or three genuine ghosts, and `dim F4=2`.
Nothing here excludes both remaining cases.

## Physical coordinate argument

Use the actual forward spaces `E_j` (columns of available tree grade
at most `j`) and `F_j` (pure zero-profile columns). The
[ordinary staircase](../dirk13-real-seventeen-c2-essential-adjoint/README.md)
gives `dim F6=5`, `dim F7=6`; the
[quadratic adjoint flag](../dirk13-real-seventeen-quadratic-adjoint-flag/README.md)
gives `Ann E6=d P4(1-c)`. For a ghost `i`, the actual coordinate
column `e_i` is in `E6` since its pairing with that entire
annihilator is zero. Its scalar degree-six profile is zero: pair
against each evaluated scalar polynomial in `P6`. On `e_i` this
pairing is zero because `b_i=0`, and on `E6` it is the nonsingular
ordinary integral Gram of the profiles, paid through grade twelve.
Thus `e_i` itself lies in `F6`. The coordinate subspace `U` on all
`k` genuine ghosts is a subspace of `F6`, not a construction ansatz.

At least seven distinct numerical sites have nonzero pooled output
weight: otherwise the square of their scalar hull has degree at
most twelve and zero quadrature against its strictly positive
integral. Ghost weights are all zero. There are therefore at least
three distinct nonzero clocks on nonghost coordinates. Choose
`a,t,z` to be the first, second and third such clock *debuts* in
forward physical chronology. Let the prefix end at the third
debut. On every nonghost row in that prefix the clock belongs to
`{0,a,t,z}`; atom/clock repetitions outside the selected rows and
all ghost clocks are unrestricted.

Put `H=X(X-a)(X-t)(X-z)`. For `T∈P2`, write `p=H T`, and let `u_p`
be the vector agreeing with the evaluations `p(c)` on the ghost
rows and zero at every other row. It belongs to `U`. Then
`p(c)-u_p` is identically zero through the third debut. Causality
makes `A p(c)` and `A u_p` agree at all three selected coordinates.
The latter is a member of `F7` since `U⊂F6`. The primitive
residual `A p(c)-(Jp)(c)` is likewise a genuine `F7` member: the
input scalar degree is at most six and `Jp(X)=∫_0^X p(s)ds` is its
primitive model. Hence the vectors

    ((J(HT))(a), (J(HT))(t), (J(HT))(z)),    T∈P2,

all lie in the projection of `F7` to those three physical rows.
This projection kills every vector in `U`, so its rank is at
most `6-k`.

The displayed primitive vectors have rank three, with no
ordering or positivity hypothesis on `a,t,z`. In fact if all
three coordinates are zero, `Jp` also vanishes at zero by its
normalization, and `(Jp)'=p` vanishes at all four distinct sites
by construction. A nonzero polynomial with four distinct double
roots has degree at least eight, but `deg Jp≤7`. Thus `p=0`, and
`T=0`. It follows that `3≤6-k`, so `k≤3`. The same proof works
for any choice of genuine zero-model physical axes in `F6` with
at least three distinct nonzero clocks outside them. It does not
assume the clocks are simple, that a row is C(5), or that its
incoming taps follow a parametrized family.

## Grade four and the discarded rank-two template

By grade-four confinement `F4⊂U`, so `2≤dim F4≤k≤3`.
If `dim F4=3`, it is the whole three-coordinate space `U`, and
therefore invariant under physical clock multiplication. The
[ordinary outgoing two-detector gain](../../lower-bounds/proof-dependencies/dirk_universal_grade_seven_surplus_and_grade_six_terminal_head_20261123.md)
then forces `dim F5≥5`. The next strict gain gives `dim F6≥6`,
contrary to its exact rank. Thus `dim F4=2`. When `k=2` the same
argument gives `dim F5=4` (the opposite inequality follows
from the next strict gain).

Independently of exact order, this obstruction delimits the
four-dirty rank-two forward template. Its assumed `F6` consists
of four full coordinate axes and one spread mode `V`, and its
proposed `F7` is those axes plus `span(V,cV)`. If the real causal
rows pay `A F6⊂F7` on those four axes, and all primitive residuals
through grade seven lie in that same `F7`, the exact rank argument
already forbids a third distinct nonzero clock off the axes.
One may therefore retain the exact two-clean-row construction and
its independent signed scalar rules, but neither changes this
third-clock gate. No `AV` or displaced-pole equation is needed
for the failure.
