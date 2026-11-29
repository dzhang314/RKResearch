# Two new rows cannot lift the real 15-row midpoint DIRK to order thirteen

**Claim.** Fix either real orientation of the [15-stage optimal order-12
midpoint tableau](../dirk12-fifteen-midpoint-real-upper/README.md). Keep
its fifteen physical rows unchanged and append **any two** ordinary
lower-triangular stages. Allow the new clocks and all their coefficients
to vary arbitrarily, including repeats, exterior clocks and diagonals;
allow all seventeen output weights to be redesigned with any signs.
The resulting tableau cannot have order 13. This does not rule out
a different 17-stage DIRK or change the real interval 17–18.

## Why reweighting the four old ghosts cannot help

Write c=A1 and h=Ac²−c³/3 (componentwise powers). In the old block h
vanishes on all eleven live rows; the ten distinct scalar labels there
include both 0 and 1. On the four remaining rows its physical values are

| clock | 1/8 | 1/6 | 4/11 | 1/2 |
|---|---:|---:|---:|---:|
| h | 1/3072 | −1/1296 | 1/7986 | −1/4272 |

These follow directly from the rational ghost block and its scale 1/2;
the actual [low forward theorem](../dirk12-midpoint-real-forward-native/README.md)
and final [real certificate](../dirk12-fifteen-midpoint-native-real-exact/README.md)
give vanishing on the other old stages. Adding chronological rows does
not change the old stage clocks or this vector. Let t,u be the two
new clocks. In any putative order-13 extension the actual rooted
conditions imply `sum b_i h_i c_i^j=0` through j=9: expand the cubic
primitive minus one third of the scalar cube, attach j scalar leaves.
The two rooted terms have the same exact integral. We only need j≤5.

For each of the four ghosts with clock g, use as a test polynomial the
product of the three `(X−g')` for the other ghosts and `(X−t)(X−u)`.
Whatever happens at the two new stages, the result is
`b_g h_g prod(g−g') (g−t)(g−u)=0`. The fixed prefactor is nonzero.
No assumption that any new or old output weight is nonzero was used.
Any old ghost outside the two new labels must therefore retain zero
weight. The argument remains valid if a ghost and an old live stage
have the same clock: h on that live stage is zero.

## The ten-site hull rules out both appended clocks at once

Let S be the monic degree-ten polynomial of the old live clocks in
ordinary x coordinates. The old scalar quadrature is exact through
degree eleven, so `I(S)=I(XS)=0`, and its degree-twelve bush defect
equals `−13 I(X²S)`: subtract the monic product X²S from X¹².
The [directed real star receipt](../dirk12-fifteen-midpoint-real-star/README.md)
puts this positive defect in
`(85680969483153,85680969483154)/10^20` for both orientations.
That source uses Y=1−X; changing coordinates preserves the monicity
since deg S is even, and `I((1−Y)² S_Y)=I(Y² S_Y)` by the two zero
moments. Therefore `I(X²S)≠0`.

Every new quadrature term for `S(X)(X−t)(X−u)` vanishes. On old live
rows the factor S does it, on the old ghosts use the previous isolation
identity, and on new rows use the last two factors. Yet this polynomial
has degree twelve and integral `I(X²S)−(t+u)I(XS)+tuI(S)=I(X²S)≠0`.
Order thirteen requires its exact integration. This proves the claim.

The rowwise proof actually only keeps the ten old ordinary live labels
and the displayed pattern of the cubic defect, not any higher old
coefficient. It does not require the new stages to remain an isolated
terminal block if those same facts are independently preserved.

## Sharp scalar escape after releasing one old site

Retain nine of the ten original live labels and release the last, a.
Let U=S/(X−a) and m₀=I(U)=w_a S'(a), where w_a is the old *aggregate*
weight at a. It is nonzero. Let r,t,u now be the three new labels.
Exactness of the twelve-node cardinal quadrature through degree twelve
is equivalent, assuming all twelve resulting labels distinct, to
[
           (r-a)(t-a)(u-a)=I(X^2 S)/m_0.
]
Indeed the first three moments of U are m₀,am₀,a²m₀, and the fourth is
a³m₀+I(X²S). Expanding I(U(X−r)(X−t)(X−u)) gives the displayed
equation. Thus this scalar obstruction alone leaves a two-parameter
real family when one old site is released; it is not a full RK method.

## Moving every site still does not lift the *same* bridge

Here no published clock value is fixed. Let b give a signed quadrature
exact through degree twelve. Assume there is a true ordinary live origin
with zero row and a distinguished live terminal at clock **1**. Suppose
a genuine grade-six forward defect v, scalar-orthogonal to every degree
≤6 polynomial as required at order thirteen, agrees with a polynomial
P(c) of degree ≤6 on every other nonzero-weight row. The origin gives
P(0)=0, so P=XR, deg R≤5. Test v with `(1−X)R`: the terminal disappears;
zero-weight rows contribute nothing; on every other live row the sum
is the quadrature of `X(1−X)R²`. This has degree at most twelve.
Its integral is positive for any nonzero real R, independently of all
weight signs. Thus P=0, and the terminal's possible exception is zero
by the constant test. The rational positive pivots in `check.py` give
the same conclusion over any ordered field.

This applies to the specific nonzero bridge A(C²h) of the old midpoint
recipe, not only to a schematic profile. Its true ghost-feed formula
is in `construct.py` of the cited tableau. Write a=1/2, c_g=a p_g
and h_g=a³ h⁰_g. The four sums `sum ℓ_g h⁰_g p_g^j` for j=0,1,2,3
are 0,0,0,−1/47520. Hence on the nonterminal live rows
[
 (A(C^2h))_i=-(a^6\nu/47520)c_i L'_6(c_i),
]
where ν is proved nonzero in the real construction. The polynomial
has degree six, vanishes at the origin and is not zero. The test
requires either a genuine new nonterminal exception, a higher degree
profile, or a redesign of the assumptions. See the [explicit physical
one-exception construction](../dirk13-seventeen-one-exception-bridge/README.md);
it is not an order-13 witness.

## Verification

`python3 -B check.py` from this directory inside the repository reuses
its closed real isolating intervals and independently extracts the
rational ghost values and Gram pivots. Or give the research directory
as its first argument. `lean FrozenExtension.lean` (stock `import Init`)
checks polynomial moment isolation including collisions, the two-site
contradiction once the three scalar integrals are supplied, and the
one-released-clock product identity. `lean-stock.txt` verifies all four
target Lean releases. The combination with the repository's actual
rooted vector/real facts is a written proof, not an end-to-end new
`HasOrder` Lean theorem. No numeric fitting or finite-field inference.
