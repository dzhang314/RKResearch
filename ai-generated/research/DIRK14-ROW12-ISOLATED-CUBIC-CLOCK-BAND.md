# A rooted Gram and rank reduction for the isolated DIRK14 cubic

Keep the real, ordinary order-14, width-20 case of a zero output weight whose first receiver is row 12, with nonpure dead axis and full sixth receiver-tail rank. The [model-plane proof](DIRK14-ROW12-MODEL-PLANE-AND-TERMINAL.md) leaves an unmeasured row 19 with the preceding seven measured clocks distinct. In that subcase the cubic defect on the tail is supported only at 19.

The proof first uses that isolated cubic to recover a global single-clock defect, then identifies the first extra rooted Gram and its clock multiples. On the actual advancing model plane the paid fourth-profile products rule out rank four. The only remaining rank in the isolated distinct-seven subcase is three, with one independent fourth profile. The unrestricted DIRK14 interval remains **20–21**.

The exact partial countermodel at the end shows why the active submatrix identities alone are insufficient. Its ordinary order is seven. The perturbation preserves word **values**, not exact word order nine or fourteen.

## Global paid consequences of the isolated row-nineteen cubic

Keep the real width-20,
ordinary order-fourteen, one-dead row-twelve receiver bank.
This note assumes the isolated tail situation
`d|_(12:20)=d19 e19`, with `d19 != 0`, for the genuine
forward cubic `d=Ac^2-c^3/3`. In particular it applies to the
unmeasured-row-19/distinct-seven residual of the separate
monomial-plane gate. It does not assume the two missing higher
tap moments, and does not exclude this residual.

Let `S=12:20`, `B=diag(b)`, and put `delta=d19, lambda=c19`.
The published bank gives
`F6^-|_S` and `F7^-|_S` ranks five and seven, respectively,
equal to their global dimensions. Restriction to `S` is therefore
injective on both pure spaces. The dead axis is seventh pure
but is not sixth pure. Also `A^T Bd` is a fourth reflected pure.
All forward rooted pure grades through seven agree with the
word spaces, by the tight seams.

### The global cubic is a single-clock indicator

The true rooted square gives `B(d^2) in F6^-`, and
`Bd in F3^-`. On the tail `d^2=delta d`, so injectivity gives
`B(d^2-delta d)=0` globally. The forward parent-product
`d^2-delta d` is a genuine sixth pure; the residual can only be
at the dead coordinate, where the dead axis is not sixth pure.
Thus `d^2=delta d` on **all** stages.

The reflected clock advance
`(C-lambda I)Bd in F4^-` likewise vanishes on the tail and
hence globally. Its forward counterpart is fourth pure, so
again there is no surviving dead-coordinate error:
`(C-lambda I)d=0` globally. Consequently the active set
`D={i: d_i=delta, b_i != 0}` is at a single clock `lambda`,
and the exact cubic output gives `sum_(i in D)b_i=0`. Row
nineteen is in `D`, so at least one earlier live active site
has that same clock. This does not require a Vandermonde count.

In fact `lambda=c2 != 0` and `delta=lambda^3/6`. If
`c2=0`, `C(2)` either leaves only an outgoing origin tap
`a21=-a22` in the second row, or the row is literally zero;
in both cases the first two word reads agree, contrary to
`E11^+` full. More explicitly, starting with the constant,
every positive-grade word vanishes at both first coordinates
when the first two clocks are zero, by lower triangularity and
`A1=c`. With `c2 != 0`, `C(2)` gives `a22=c2/2`,
so `d2=c2^3/6 != 0`; the global indicator proof applies
even if stage two is the dead stage. The last nonunit guard
also gives `lambda != 1`.

### Both actual mixed primitives pay globally

For each actual forward column `g in E4^+`, the profile
`d g` (pointwise product) is a genuine pure combination of
grade at most seven. Its masked column belongs to `F7^-`:
indeed it annihilates `E6^+` by the rooted product at total
grade at most thirteen and has terminal entry zero. These two
conditions characterize `F7^-` by the reverse tight seam.
It agrees on the tail with `g19 Bd`. Hence
```
g_i = g19   for all live i in D and all g in E4^+.
```
In particular all these rows have the same forward reads
through grade four, not merely the same clock or cubic.

There is also a reverse mixed profile, paid by ordinary forward
rooted order without assuming that the reflected tableau has
ordinary rooted order. Define `v=d ⊙ (A^T Bd)`. For every
`g in E6^+`,
```
g^T v = b^T [d ⊙ A(d ⊙ g)] = 0.
```
The cost before the output root is at most
`3+(1+3+6)=13` and the exact model is zero. The terminal
entry of `v` is zero, hence `v in F7^-`. It is zero on
the tail except at nineteen, where its value is
`delta a19,19 (Bd)19`. Injectivity now gives
```
d ⊙ (A^T Bd) = delta a19,19 Bd
```
at every stage.

These two constraints have an actual matrix interpretation.
Let `p=min D` and `A_DD` be the active live submatrix. The
dead stage, even if its cubic is nonzero, has no contribution
at any live active row: all earlier active rows are before
the first receiver, and the only active tail row is nineteen;
its tap is `z19=0` because `z` annihilates the actual
third reflected pure with isolated nonzero read there.
From the forward equality for `g=Ad` and the reverse mixed
profile, respectively,
```
A_DD 1 = a_pp 1,
b_D^T A_DD = a19,19 b_D^T,       a19,19=(1-lambda)/2.
```
The equalities are compatible with the zero active weight sum;
they do not by themselves force equality of the two eigenvalues.

### What is still missing

The two mixed equations are not the square of the fourth
reflected pure. On the measured rows, `Td^-` is a nonzero
multiple of the actual tap vector `r_i=T_i,19`; on the
isolated cubic branch every factor of the *cubic itself*
in a measured weighted sum drops out. The known five tap
moments still leave a two-dimensional affine barycentric
kernel, with the eighteenth tap nonzero. Two further independent
tap moments, or an actual additional restriction with equivalent
rank, would finish that Vandermonde route. In particular simply
treating the fourth reflected pure as a new cubic and using
its square is not a paid identity. Even the square of a
genuine *forward* grade-four column against the supported
true grade-six model lift costs grade fourteen before the
output root, i.e. ordinary order fifteen. No lower-degree lift
of the advancing plane is available from the paid bank.

## The first extra rooted Gram in a single-clock isolated cubic

In the
isolated-cubic DIRK14 residual, ordinary output conditions through order
eight reduce to word conditions and the already paid mask identities.
At order nine the only remaining root products are the three entries
of a two-column fourth-profile Gram. At order fourteen this same Gram
is zero with each of six clock multipliers. It detects the previously
frozen partial active-block model; a separate exact perturbation
distinguishes all three Gram coordinates while the entire word bank
through order nine stays unchanged. This does not exclude every
isolated cubic or claim independence under the full word-order-14
constraints.

### Inputs and the two fourth profiles

Use the notation of the global isolated cubic note, or assume the
following identities directly. There is one dead output weight.
The actual cubic `d=Ac^2-c^3/3` satisfies `d^2=delta d` on all
stages and is supported at a single clock. Its live active sites
have the same forward elementary reads through grade four. The
actual forward and reflected first and second primitive identities
hold. And the reflected cubic is a nonzero multiple of `Bd`:
```
A^T B(1-c)^2 - B(1-c)^3/3 = kappa Bd,   kappa != 0.
```
This last condition is a word seam, not ordinary reverse order.

Define the two real grade-four pures
```
u = Ad - sigma d,
v = A c^3 - c^4/4 - nu d.
```
Choose `sigma` and `nu` using the common live active reads, so
both vanish there. In the isolated row-nineteen case
`sigma=(Ad)19/d19` and `nu=((A c^3)19-c19^4/4)/d19`.
Products and powers of physical columns below are pointwise.

### The first extra rooted conditions

Grade means the number of vertices below the output root, so a
branch with child subtree of size `j` costs grade `j`. By
`C(2)`, branches of size one or two are clock polynomials. A
size-three branch is a multiple of `A c^2=c^3/3+d`. A size-four
branch is a combination of `A c^3` and `Ad` (the input child's
degree-three profiles are combinations of `c^3,d`). Multiplying
an existing word profile by a clock polynomial gives a word
combination; its formal scalar model is multiplied accordingly.

Through grade five there is at most one branch of size at least
three. At grade six the only new pair is 3+3, where the product
of the nonpolynomial parts reduces by `d^2=delta d`.
At grade seven the pair 3+4 reduces by the equal live fourth
reads: the product of `d` with any fourth profile agrees on
live stages with a scalar multiple of `d`. Its actual
remainder can only be at the dead coordinate. Thus elementary
profiles through grade six reduce exactly to words; those at
grade seven may also have a dead-coordinate remainder, which
the output weight kills. All these reductions preserve the
formal scalar model, since each split-off defect has zero model.

At grade eight, a grade-seven child can acquire one more
primitive but no further nontrivial side branch. Its dead-axis
remainder still contributes zero because
`b^T A e_j=b_j(1-c_j)=0`. Pairs 3+3 or 3+4 with extra clock
factors still collapse as above. A pair 3+5 contributes, after
subtracting clock terms, only a contraction `b^T(d g)` with
a grade-five word combination `g`. The actual reflected cubic
identity translates this to the word contraction
```
kappa^(-1) b^T [(1-c)^2 A g - (1-c)^3 g/3].
```
It has maximum grade eight and zero exact model after
integration since `J` is adjoint to integration from `x` to
one, taking `(1-x)^2` to `(1-x)^3/3`. No three-branch
nonpolynomial product fits in grade eight.

Only the pair 4+4 remains. Split its two branch profiles into
the two pures `u,v`, their clock parts, and their scalar multiples
of `d`. All terms except the products of `u,v` have just been
handled (or are word terms with a clock factor). Conversely
each of `u^2,uv,v^2` is an actual zero-model combination of
ordinary grade-eight profiles. Thus, if the word conditions
through order nine hold, ordinary order nine is equivalent to
the three additional equalities
```
G_0=0,   G_n=sum_i b_i c_i^n (u_i,v_i)^T (u_i,v_i).
```
The Gram may have fewer independent entries in a cell with
dependent heads. Ordinary order fourteen pays every
`G_n=0` for `0 <= n <= 5`; indeed grade is `8+n`.
This statement uses no monomial-plane model or distinct-label
assumption.

### Two exact chart gates and the localization cost

A degree-five-or-lower real polynomial whose values have the
sign of `b_i` at every nonzero head row, allowing zeros but
with one strict read, is forbidden by the trace of the clocked
Gram. In particular coherent signed fibers with at most five
sign gaps cannot carry a nonzero fourth head without such a
contradiction.

On the live inactive sites the form of weights `b_i` is
nondegenerate. The degree-six clock profiles give a
seven-dimensional positive subspace there: the live active
pool cancels at a single clock, and the ordinary clock moments
integrate every polynomial square through degree twelve.
The span of `u,v,Cu,Cv,C^2u,C^2v` on the inactive sites is
totally isotropic by the Gram and orthogonal to degree-six
clock profiles by the paid linear pure moments. If its rank
is `r`, it forces at least `7+r` positive and `r` negative
inactive weights, so the number of live active sites is at
most `12-2r` in the one-dead width-20 case.

One cannot replace `b` in this Gram by the rank-nine tail
weights `s_i=b_i Z_i`. In the monomial model, the actual
grade-six lift `Ztilde` has model `x^k`; subtract the genuine
clock monomial `c^k` to get a sixth pure. The clocked global
Gram pays `b^T(c^k u^2)=0` for `k<=5`, but the difference
to the desired tail square is
`b^T[(Ztilde-c^k)u^2]`. Its grade is fourteen before the
output root (ordinary order fifteen). The grade-six lift
cannot be priced at the degree of its scalar model. A reverse
fourth-profile square is also not supplied just by taking a
transpose.

### Exact independence test in the partial fixture

The replay takes the previous exact rational active-block
fixture. Its first clocked Gram modulo 101 is
```
[ 1  90 ]
[90  27 ]
```
so the rooted bank detects the fixture, without requiring a
tail model. The replay computes all six matrices exactly and
prints their residues.

For a distinct independence check, consider `A'=A+U M V^T`
with an arbitrary real two-by-two matrix `M`. The two columns
of `V` are supported on stages 1 through 5. They kill all
degree-two word profiles and read `d,c^3` as the two coordinate
directions. The two columns of `U` are supported on the twelve
later inactive positions `6:10,12:18`. They annihilate every
actual reflected word row through grade four and are
`B`-orthogonal to both original fourth profiles.

The triangular perturbation preserves all word values through
grade eight (order nine): in a marked word the rightmost mark
needs at least three original steps before it to escape
`V^T`, and the leftmost mark needs at least five original
steps outside it to escape `U`. With a mark this costs at
least nine. All clocks and both actual cubic profiles stay
fixed by the same annihilations; the perturbation also
preserves the active, dead-tap and terminal constraints of
the fixture. The fourth heads simply change by `U M`.
Consequently their grade-nine Gram changes by
```
M^T (U^T B U) M.
```
The twelve-variable reflected annihilator equations have
rank seven; adding the two head cross-pairings gives rank
nine. The selected two-dimensional subspace has nondegenerate
`B`-Gram. Hence the exact differential of the three symmetric
entries at `M=I` has rank three. They are not determined by
these word and active/eigen data on this exact affine family.

This final test keeps word **values** through order nine, not
the untested higher word equations. In particular the base
fixture already has word errors at order eight by the structural
reduction above. It is a functional and rank independence
check, not an existence result on the exact word-order-nine
variety or on the full isolated order-fourteen cell.

## One strict inactive dimension from the actual clock exit

Keep the global isolated
cubic and its fourth-profile Gram. Let `D` be the live active
cubic sites, let `J` be the other live sites, and let `L` be the
span of the two fourth heads and their first two clock
multiples, restricted to `J`. Put `r=dim L`. In the
unmeasured-nineteen, seven-distinct-measured-clock tail,
```
|J| >= 7+2r+1,        |D| <= 11-2r           (r>0).
```
If `r=4`, this leaves only two or three live cubic-active
stages. It gives the same strict bound at `r=4` even without
the distinct-clock assumption, using the published noninvariance
of the restricted reflected sixth space.

Indeed the `b`-form on `J` is nondegenerate. The degree-six
clock profiles span a positive seven-space `P`, since removing
the active pool at its one clock leaves every scalar quadrature
moment unchanged. The true fourth heads vanish on live active
sites and their first two clock shifts are still pure through
grade six. Thus `L` is totally isotropic and orthogonal to
`P`. The next clock advance of every element of `L` is a true
pure through grade seven and still vanishes on live active
sites, so it belongs to `(P+L)^perp` by ordinary degree
payment `7+6=13`. If the advance leaves `L`, we need
`dim(P+L)^perp>=r+1`, which gives the displayed bound.

It cannot stay in `L` in the stated distinct-seven case.
Extend the head band by its actual forward columns and apply
`B`; it is a subspace of `F6^-`, and the extension of the
masked vectors from `J` by zeros is unique. If `L` were
invariant on `J`, so would be its masked extension. Its
restriction to the tail is injective by the nine-site bank.
Its tail entries are zero at nineteen (active) and twenty
(literal terminal). A nonzero clock-invariant subspace supported
on the other seven distinct-clock sites would contain one
physical axis, by diagonal polynomial projection. But no such
axis belongs to `F6^-|_S`, because it would pair nontrivially
with the actual measured column `Z` in the annihilator.
This contradicts invariance.

At `r=4`, the masked extension together with the nonzero
line `Bd` already spans all five dimensions of `F6^-`:
the two supports are disjoint. The line `Bd` is invariant.
Thus invariance of `L` would imply invariance of
`F6^-|_S` even with repeats, contrary to the published
one-exit bank. No additional square or unpaid primitive
is used in this argument.

## No rank-four inactive band in the isolated distinct-seven cubic

In the ordinary real width-20,
one-dead DIRK14 row-twelve receiver chart, suppose the actual advancing
model plane is `x^k P1`, `1 <= k <= 5`. Keep the isolated residual:
row nineteen is unmeasured and rows 12 through 18 are measured at
seven distinct clocks. The rank-four inactive band of genuine
fourth profiles and their first two clock advances is impossible.
In fact the remaining isolated distinct-seven band, if it exists,
has rank exactly three and only one independent fourth head.
This does not exclude rank three or the unrestricted chart.

The new cost saving is that at rank four there is an actual
nonzero fourth pure `H` whose clock advance `CH` is **also grade
four**, not five. This makes three genuine tail square moments
payable at order fourteen despite the grade-six advancing lift.

### The actual pure clock band

Use the published nine-site bank, model-plane reduction and isolated
cubic globalization. Put `S=12:20`, `I=12:18`, and let `D` be the
live active cubic sites and `J` the other live sites. The genuine
cubic `d` is a single-clock indicator, with nonzero read at stage
nineteen and zero at all other tail sites. It is a nonzero pure,
and all live active reads through grade four agree. Let
`L4=span(u,v)|_J`, where
```
u=Ad-sigma d,     v=Ac^3-c^4/4-nu d
```
are the two genuine fourth heads, zero on the live active sites.
Set `L5=L4+C L4`, `L6=L5+C^2 L4` on `J`. Each masked extension
of a vector in `L6` is a member of `F6^-`, since
`B F6^+=F6^-`. This is the actual extension by zero outside
the live inactive sites; the dead coordinate is already masked.

There is no nonzero clock-invariant subspace of `L6`. Otherwise
its masked extension, restricted to the tail, is injective by
the rank-five pure restriction in the published bank. By the
active-site and terminal pure reads, this restricted space is
supported on `I`. Diagonal polynomial projection on the seven
distinct clocks would put a physical coordinate axis in
`F6^-|_S`. This is impossible: its annihilator contains the
actual column `Z`, nonzero at each of the seven measured sites.

Suppose `dim L6=4`. Then `dim L4=2`: one fourth head and two
clock advances could give at most three. The rank of `L5` is
three. Rank two would make `L4` invariant, while at rank four
`L5=L6` would be invariant since `C L5 subset L6`.
The map `L4 -> L5/L4` induced by `C` thus has a one-dimensional
kernel. Take a nonzero `H` in that kernel. Its clock multiple
is independent of it, since otherwise its line would be
invariant. Thus `H,CH` span `L4` on the live inactive sites.

Choose the true forward fourth-pure lift of `H` in the span
of the fourth heads, and likewise for its clock multiple.
They both vanish on live active sites. The difference between
the actual clock advance of `H` and the chosen fourth lift of
that advance is a fifth pure supported only at the dead site.
The nonpure dead-axis hypothesis `e_j notin F6^+` makes this
difference zero. Hence `H,CH` are both actual grade-four pures.
The full fifth/sixth advances give the global decomposition
```
F6^+ = span(d,H,CH,C^2 H,C^3 H).
```
Indeed the four head columns have rank four on `J`, while
`d` is nonzero on the disjoint live active set, and
`dim F6^+=5`.

### The supported models lower the square cost

Normalize the supported model generator `Z` to model `x^k`;
`Z` and `CZ` each have a genuine grade-six lift whose only
difference is at the dead site. The actual supported bank
contains `Z,CZ,C^2 Z` in `W=(F6^-|_S)^perp`. On `I) write
`s_i=b_i Z_i` and use the published positive terminal-subtracted
degree-four clock Gram. It is strictly positive on nonzero
polynomials through degree four and all seven `s_i` are
nonzero. At stage twenty `H=0` by the literal terminal pure
read; at nineteen `H=0` since that site is live active.

Since `H,CH` are grade four, the actual `C^3 H` is grade
six. Pair the masked clock advances of `H` through that degree
with the three supported cyclic columns; exactly
```
sum_(i in I) s_i H_i c_i^n=0     (0 <= n <= 5)
```
follows. The seven-vector of those reads is nonzero: otherwise
the entire tail restriction of `BH` would vanish, against
injectivity and the nonzero live head. The six-row Vandermonde
kernel on seven distinct clocks is the barycentric line,
so each `H_i` on `I` is nonzero.

Subtracting the scalar monomials from the true
grade-six lifts and using the displayed pure decomposition
gives, on all live sites,
```
Z  = c^k     + alpha d + H P(c),
CZ = c^(k+1) + beta  d + H Q(c),       deg P,deg Q <= 3.
```
On the seven measured sites, `d=0` and `H` is nonzero. Comparing
the actual `CZ` read with the clock advance of the first
formula gives `Q(c_i)=c_i P(c_i)` at all seven distinct
clocks. Hence `Q=xP` identically (degree at most four), so
`deg P<=2`.

Now for `n=0,1,2` use the first formula and `d H=0` on live
sites to obtain
```
sum_(i in I) s_i H_i^2 c_i^n
   = b^T[c^(k+n) H^2] + b^T[c^n P(c) H^3] = 0.
```
The left misses no supported contribution: the terminal and
active nineteenth reads of the head are zero, and `Z` is
supported on the tail. The last equality uses **genuine
paid rooted products**. In the first term the exponent is at
most seven, and up to two clocks can be included at no grade
increase by replacing factors `H` with `CH`. The grade is
then at most `4+4+5=13`. In the second term each exponent is
at most four, and up to three clocks are free the same way;
the grade is at most `4+4+4+1=13`. Both scalar models are
zero. We have not charged a true grade-six lift as merely
its monomial degree.

On the seven measured sites, the degree-four clock space is
positive of dimension five for the signed diagonal form of
weights `s_i`, so its orthogonal complement is nondegenerate
of dimension two. The six linear moments place `H,CH` in
that complement; the three square moments make their span
totally isotropic. The two columns are independent because
all seven head reads are nonzero and their clocks are
distinct. A two-dimensional nondegenerate form cannot
have a two-dimensional totally isotropic subspace. This
excludes rank four simultaneously for the two- and three-site
live active pools.

Finally (L4) is nonzero: otherwise `Ad-sigma d` would be
a fourth pure supported only at the dead site, hence zero,
making the common-clock cubic line invisible to **all**
reflected words, contrary to full `E11^-`. A band of rank at
most two with a nonzero head would contain a nonzero clock-
invariant subspace (apply the same successive rank argument).
And two independent fourth heads with a rank-three sixth band
would likewise make either `L4` or `L5=L6` invariant.
Thus the only remaining rank here is three with a single
fourth head. No conclusion about that band follows from the
free-clock square payment: its clock advance need not remain
in grade four.

## The isolated cubic active-block equations do not yield a diagonal contradiction

**Exact partial countermodel.** In the
isolated row-nineteen cubic residual, the paid globalization forces
a live active set `D` at one nonendpoint clock `lambda=c2=c19`, with
`sum b_D=0` and the two actual submatrix equations
```
A_DD 1 = sigma 1,       b_D^T A_DD = tau b_D^T,
tau=(1-lambda)/2.
```
If stage two is live, then `sigma=lambda/2`. Neither the trace
nor the chronology of these equations forces a new zero diagonal
or contradicts the existing five-diagonal endpoint condition.

### Exact active submatrices

With just the first and last active stages, the matrix and weights
```
[ sigma        0 ]       b_D^T = (-w,w),    w != 0
[ sigma-tau  tau ]
```
satisfy both identities for every real `sigma,tau`. In particular
when `sigma=lambda/2` and `tau=(1-lambda)/2`, both pivots are
nonzero for every `lambda != 0,1`, and the trace is `1/2`.
The equality `lambda=1/2` merely makes this block a scalar
matrix; the off-diagonal active tap need not be nonzero.

More generally these active equations permit arbitrary middle
diagonals. For `m=|D|>2`, choose them as `u_i` for
`2 <= i < m`. On each middle row place only its diagonal
`u_i` and first-column value `sigma-u_i`. Give the final
row diagonal `tau`, set its entry at middle column `i` to
`(tau-u_i)b_i/b_m`, and choose its first-column entry to give
row sum `sigma`. All but the first weighted column equations
hold by construction; the first follows by summing them and
using `sum b_D=0`. This uses only nonzero live weights and makes
no assumption on exterior coupling.

### Exact completion with actual cubic profiles

The companion rational generator specializes these active identities
inside a lower triangular width-20 matrix. It is a countermodel to
the listed equalities and **not** a tableau in the order-fourteen
rank-nine chart. Exact replay verifies:

* `c=A1` and the actual forward `C(2)` and reflected `D(2)`
  equations. The output quadrature pays polynomials through degree
  thirteen, with the literal terminal `c20=1, a20,20=0, b20=1/56`.
* The actual cubic is `d=(e2+e19)/162`, with
  `c2=c19=1/3` and `b2=-b19=-1/10`. The actual reflected
  cubic `A^T B(1-c)^2 - B(1-c)^3/3` is `8 Bd`.
  Both global indicator identities and both paid active mixed
  identities hold. The two active sites have equal elementary
  profile reads through grade four.
* The only zero output weight is stage eleven, whose first later
  tap is at twelve. Its tap at nineteen is zero and its outgoing
  tap satisfies the six scalar annihilations through degree five.
  Row nineteen nevertheless has nonzero taps to all seven
  physical sites 12 through 18.
* The zero diagonal indices are exactly `1,8,10,16,20`;
  stage ten is the nonliteral zero-diagonal endpoint
  (`c10=0`), outside the active block. Thus the *conclusion*
  of the five-diagonal endpoint condition is compatible with the
  active mask, the two mixed identities and literal chronology.

The fixed rational elimination uses 129 equations of rank 112,
then checks the specialized result directly. Its tableau digest
is `7a89980b2d1f4e70c2a53424c2210e6eebaf9d84bdc5ad30e26f52d7c9200745`,
using compact JSON of rational strings for `[c,b,A]`.

The exact ordinary tree replay gives output order **seven** (52
failures at order eight) and terminal-row order **four** (four
failures at order five). For example
`b^T (A c^3)^2-1/144` is nonzero, with residue 37 modulo 101
in the replay. We have **not** imposed the monomial-plane bank,
its positive signed Gram, the supported reflected ranks, or
the full barycentric tap equations. The replay therefore does
not show that the order-fourteen exception survives. It shows
why the active equations, even with actual cubic profiles and
the endpoint conclusion, are insufficient as that proof route.

### Why the obvious fold is unavailable in the actual chart

Removing an invariant invisible cubic direction would give a
formal quotient of the word realization. Here the cubic line
is clock-invariant and has zero output, but cannot be invariant
under `A`: otherwise its column would be killed by every
reflected word, contrary to the full eleventh reflected space.
Dually `Bd` cannot be an `A^T` eigenvector: the full eleventh
forward space excludes this, and in the isolated tail the
nonzero row-nineteen reflected tap fan-out already shows it.
Thus the same-clock active pool does not justify deleting a
stage or changing the zero-diagonal count. The exactly-five
endpoint lemma is a further necessary placement condition,
not a folding theorem. This leaves the full signed-model
exception open without the unpaid fourth-profile square.

Replay the partial fixture and Gram test with `python3 -B dirk14-isolated-fourth-gram-replay.py`.


## The remaining square reservoir at inactive rank three

**Result.** Keep ordinary real width-20,
one-dead DIRK14, the critical monomial model plane `x^k P1`,
`1<=k<=5`, and the isolated distinct-seven tail: stage nineteen
is unmeasured and the seven sites `I=12:18` are measured at
distinct clocks. After the rank-four exclusion, the inactive
band has one fourth head and rank three. The conclusions below
are necessary conditions and an order-payment barrier, not an
exclusion of this remaining band.

Use the previous notation: `B=diag(b)`, `Z,CZ` have true
grade-six lifts differing only at the dead site,
`s_i=b_i Z_i` on `I`; the positive degree-four clock form
for `s` has two-dimensional nondegenerate orthogonal
complement `U` on `I`. The isolated cubic `d` is a
single-clock indicator; on the tail it is supported at
nineteen. The unique fourth head `H` vanishes on the live
cubic-active sites, and may be chosen from the two heads
above. All true pures through grade seven have zero read at
the literal terminal. Masked forward seventh pures belong
to the reflected seventh pure space, which, like the sixth,
restricts injectively to the tail. A "lift" below concerns
the actual grade of a forward profile; statements only about
its live reads allow a correction at the single dead position.

### A constant barycentric base and its lifts

Put `N(x)=product_(i in I)(x-c_i)`. Since `H,CH,C^2H` have
grades four, five, six, their paid cyclic tests give the
five linear moments of `s_i H_i` through exponent four.
In particular
```
s_i H_i N'(c_i) = ell(c_i)
```
for a nonzero affine polynomial `ell`. Nonzeroness follows
from pure restriction injectivity, as the head is zero at
nineteen and twenty. Every masked sixth pure, after normalizing
at the measured sites, has a polynomial numerator of degree
at most three, by the three tests of `Z,CZ,C^2 Z).
The four independent measured restrictions are exactly this
cubic polynomial room: the fifth pure direction is the
isolated axis supplied by `Bd). Subtract a multiple of
`d` to cancel the nineteenth read before extracting these
four measured coordinates.

Choose the true sixth pure `K` normalized by
```
s_i K_i N'(c_i)=1  (i in I),   K19=0.
```
If `ell` is constant, `K` is just the fourth head after
rescaling. The polynomial numerator `x^3` has a true
sixth pure lift with zero read at nineteen, so this lift
agrees with `C^3K` on the tail. Their difference is seventh
pure, and the masked seventh restriction is injective,
hence they agree on all live sites. If `ell` is not
constant, rescale the fourth head to `ell=x-a`. Then
`(C-a)K-H` is seventh pure and has zero tail restriction,
so vanishes on all live sites by the same argument.
Polynomial division by `x-a` now gives true sixth-pure
lifts of `C^j K` on live for all `0<=j<=3):
use `K` and the head multiplied by scalar polynomials
through degree two. Thus in either branch the live sixth
pure space is exactly
```
span(d,K,CK,C^2 K,C^3 K).
```
And `K,CK` span `U` by their barycentric numerators.

Comparing the actual true grade-six lifts of `Z,CZ`
on the seven distinct sites, where `K_i!=0` and `d_i=0`,
gives on all live sites
```
Z  = c^k     + alpha d + K P(c),
CZ = c^(k+1) + beta  d + K x P(c),    deg P<=2.
```
Indeed initial norms allow two multipliers of degree at most
three; their comparison gives `Q=xP` identically by the
seven evaluations (degree at most four).

### Exactly what a shorter lift could do

Any nonzero advancing-plane column with a true grade-five
lift is proportional to `Z`. To see this, such a lift agrees
with a multiple of the dead axis strictly before row twelve.
Its product by `C-c_j I` is therefore a grade-six column
supported on the tail, hence a multiple of the supported
line `R`. The scalar equation
`(x-c_j)F in span(model(R))`, with `F in x^k P1` and
`F != 0`, forces `F` proportional to `x^k` by degree.
Thus no advancing vector has a grade-four lift: the only
candidate is `Z`, whose clock multiple would then also
have a grade-five lift and is independent.

If `Z` does have a fifth-grade lift, necessarily
`R` has model proportional to `(x-c_j)x^k`. The actual
primitive of the lift, on live sites, equals its clock
advance divided by `k+1` by the paid cyclic transfer.
Both sides are now grade-six, so the pure error at the dead
site is zero as well. The lift's dead-site value is nonzero
(no supported fifth vector exists), hence
`a_jj=c_j/(k+1)`. This possibility is **not** ruled out.
In particular the bank only forbids a fifth lift for the
row-twelve-zero witness and for the literal supported line,
not for every mixture considered separately.

More generally, a nonzero reweight `q(C)Z` with a true
grade-five lift belongs to `W0` by its next clock advance.
Writing it in `W0=L+span(e20)`, the scalar model of degree
at most five forces the terminal axis coefficient to zero
(the terminal model has degree seven). The preceding argument
then leaves only the original `Z` direction. Thus a genuinely
new clock reweight cannot obtain a shorter advancing lift.

To track the paid degrees precisely, the measured numerator
of any fifth pure has degree at most two, by four linear
moments (use its first clock advance and the cyclic bank).
After subtraction of the isolated `d` read this is the
full live congruence, by sixth restriction injectivity.
The fifth pure dimension is three or four.
In the constant branch, dimension three means its head
part is `span(K,CK)`; dimension four also gives a true
fifth-grade lift of `C^2K`. In the affine branch,
dimension three means head part `span(H,CH)`; dimension
four gives a true grade-five lift of `K`, and of
`CK,C^2K` by division by `x-a`. These statements do not
assert that both branches have fifth rank three.

### Constant numerator: two order-fifteen contractions

Normalize `K=H` in this branch and write
`P=p0+p1 x+p2 x^2`. The pure `C^3H` has a genuine grade-six
lift modulo the dead site. Its square and one clock moment,
together with the literal fourth-grade costs, give
`b^T c^m H^2=0` for every `0<=m<=7`. The active part
in the formula for `Z` drops out. Put
```
T_j=b^T c^j H^3,     M_n=sum_(i in I) s_i c_i^n H_i^2.
```
Here `T0=T1=0` are paid (grade at most thirteen), and
```
M0 = p2 T2,
M1 = p1 T2 + p2 T3,
M2 = p0 T2 + p1 T3 + p2 T4.
```
The two-by-two matrix with entries `M0,M1,M2` is the
Gram on the basis `H,CH` of the nondegenerate `U).
Hence `T2,T3` cannot both vanish. Both have cost at most
fourteen before the output root: use the grade-six lift of
`C^3H` for `T3`. This is a precise order-fifteen
reservoir, without needing a condition for `T4`.

If `Z` has no grade-five lift, `P` is quadratic and the
fifth pure dimension is three. If `Z` has a fifth lift and
the fifth pure dimension is three, `p2=0` and invertibility
forces `p1 T2!=0`. If the fifth pure dimension is four,
`Z` has a fifth lift and `T2=0` is paid by the fifth lift
of `C^2H`; then invertibility forces `p2 T3!=0`.
These are all exact alternatives, not proposed additional
order-fourteen conditions.

### Affine numerator: the residual sixth component

Write `H=(C-a)K` on live and
`P=P(a)+(x-a)P1`, with `deg P1<=1`.
The two complement pairings with the nonzero `H` are
```
R_n=sum_(i in I) s_i c_i^n K_i H_i
    = b^T[c^n P1(c) K H^2] + P(a) b^T[c^n K^2 H],
      n=0,1.
```
The clock term of the expansion is paid: use the true
sixth lifts of `C^j K`, `j<=3`, to pay
`b^T c^(k+n) K H=0` (cost at most thirteen).
The active term vanishes because `dH=0` on live sites.
Since `K,CK` are a basis of the nondegenerate complement,
`R0,R1` cannot both vanish.

* If the fifth pure dimension is four, `K,CK,C^2K`
  have true fifth lifts, and the first term in `R_n`
  is paid. Hence `P(a)!=0` and one of the two
  `K^2 H` contractions is a nonzero order-fifteen
  remainder.
* If the fifth pure dimension is three and `Z` has a
  fifth lift, `P(a)=0`, and one of the two `K H^2 P1`
  contractions is a nonzero order-fifteen remainder.
* Otherwise `K` and `Z` need grade six and `P(a)!=0`.
  The displayed complement contractions have terms of
  ordinary orders fifteen and seventeen; the latter
  cannot be dropped by simply dividing by the head's
  clock factor. If `k<=4`, `P` must be quadratic:
  otherwise the true lift of `(C-a)Z` would have
  model degree at most five and defect `H P` of
  grade at most five, contrary to the unique possible
  fifth-lift direction.

There is a smaller conditional test in this last branch.
The two contractions `S_n=sum_I s_i c_i^n H_i^2`, `n=0,1`,
cost at most order fifteen by expansion; in particular
`S0=P(a)b^T K H^2`, since its clock and `H^3P1` terms
are paid. If both `S0,S1` vanished, the actual compressed
clock `T=Pi_U C|_U` would have to be a size-two Jordan
block at `a`. Indeed `TK=CK` and `H=(T-a)K`. The two
zeros make `H` null and `TH` orthogonal to `H`, so
`TH=rho H`. The cyclic pair `K,TK` gives eigenvalues
`a,rho`. Distinct eigenvalues of a self-adjoint operator
on this nondegenerate two-space would make the null
eigenline orthogonal to both eigenlines, impossible.
Hence `rho=a` and the operator is not scalar because
`K,TK` are independent. This only identifies a remaining
spectral exception; it does not assert either contraction
vanishes at order fourteen.
