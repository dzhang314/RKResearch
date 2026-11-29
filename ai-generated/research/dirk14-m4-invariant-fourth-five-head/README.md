# DIRK14 width-19 M₄: two compulsory masked donors and two surviving five-head patterns

This narrows only the surviving real terminal-one C(2) width-nineteen,
full E₁₁ M₄ chart with f₄=2, f₅=4. The earlier
[fifth-rank-four packet](../dirk14-m4-fifth-rank-four-no-escape/README.md)
proves here F₄=U_f, the two-dimensional maximal forward invariant core
in F₆. We do not exclude the two remaining prefix types or improve the
unrestricted integer stage interval.

## 1. The literal masks and their donor clocks

In this chart F₄=U_f is a coordinatewise algebra. Indeed every product
of two node-local U_f elements has genuine grade eight, both end
values zero and hence no scalar leakage in E₈. A localized nonzero head
polynomial of degree≤4 cannot vanish on all ≥6 other supported w labels
(the forward head has ≥7 labels by D₁₀). Thus that product is in U_f.
Products at two different clocks are zero. The resulting two disjoint
class indicators span U_f, at numerical clocks t₁,t₂ not a priori
distinct. They are genuine F₄ and their ordinary weight pools are zero.

The forward F₅,F₆,F₇ head caps off U_f are wP₁,wP₂,wP₃. If u is
a local U_f element, u w is terminal-zero F₉; the previous grade-nine
local refund against D₁₀ (nondivisibility of the adjacent Jacobi
polynomials) puts it in the head/core band. Again its localization and
the w-label count force u w∈U_f. Thus w is constant on each mask class,
and is zero there by its chosen orthogonality to U_f.

At any unmasked row the actual cubic h=Ac²−c³/3 and A h vanish
because h∈F₃⊂F₄ and A h∈F₄=U_f. At the first physical row with a
nonzero original clock (call that clock t₁), the true C(2) identity gives diagonal t₁/2
and h=t₁³/6≠0 (all earlier clocks zero). So that row is masked.
Let a be the clock of the first nonzero unmasked physical row.
It exists: each masked class has zero weight sum and if unmasked
proper labels were absent the scalar x² moment would be zero.

Both mask classes must already occur strictly before the row a.
If only one had occurred, it contains the first proper row, with
constant nonzero h there. The condition A h=0 at a kills the entire
tap sum to that class. Thus its scalar quadratic and cubic primitives
would see only its own nonzero clock: they require its diagonal to
be both a/2 and a/3, impossible. This remains true if some earlier
unmasked zero clocks or masked zero clocks occur. The same argument
shows both mask clocks are nonzero and distinct. Otherwise all
proper preceding clocks would be the single nonzero t₁; on every
such preceding row at t₁, C(2) gives h=t₁³/6, and on any preceding
zero row gives h=0. Because h is a combination of the literal class
indicators, A h=0 at a kills the total tap to t₁ exactly as before.

If h is nonzero on only one class, its weighted tap sum in this row is
zero, so the degree-three primitive uses only 0, the other class clock
s and the actual own a. If a=s the two lower moments conflict.
Otherwise J[x(x−s)(x−a)](a)=0 gives a=2s.
The pooled scalar row on 0,a/2,a is the Simpson row
(a/6,2a/3,a/6); individual masked taps need not be equal.
For h active on both classes no such ratio is asserted.

## 2. The exact reduced linear bank and allowed compression

For this section only use the literal complementary rows of the
two masks. Given P(c) with deg P≤m, subtract its indicated
numeric values on the mask classes, a true grade-four pure
correction. It realizes the same profile P at grade max(4,m).
Then applying the original A on these cleared inputs and taking
only complement rows gives the principal lower triangular
matrix N of the actual complement. At the second integration
one can clear the two masked outputs again by grade-four pure
indicators without changing their model or grade. Thus one has
the following **same matrix** linear relations on complement
rows (we abbreviate their clocks by x):

    N(x^j) = x^(j+1)/(j+1) + w P_j(x)       (1≤j≤6),
    deg P_j≤1 for j≤4, ≤2 for j=5, ≤3 for j=6,
    N(w x^j) = w Q_j(x)                    (j=0,1,2),
    deg Q_0,deg Q_1≤2, deg Q_2≤3.

Also its literal commutator K_N=XN−NX−N² on anchored
polynomial vectors of degree≤4 lands in wP₂, and on
anchored polynomial vectors through degree five plus
w times any affine lands in wP₃. The second integration
is legitimate by the clearing procedure just given and
xJ−Jx=J². These are necessary true linear/causal tests,
not a claim that the complement is a full RK method.
No unanchored scalar 1 input is needed in this section.

There are three safe simplifications for these tests.
A row at x=w=0 has zero input and output in the
entire tested bank and may be omitted; the true initial
physical origin is one such row. At nonzero clocks
merge each identical (x,w) state into its first
chronological representative; at a retained row
transfer every tap to a removed state to this
earlier representative. Every tested input and
output agrees on the class, so both primitive
and second-step commutator tests survive. Finally
at an active x=0 row (w≠0), use diagonal similarity
to divide its row value by its own w, and multiply
its input column by that same factor. Then all tested
x^j and w x^j inputs and their outputs at active
zero become identical, since the anchored inputs
are zero there and the errors scale with w.
Thus all active-zero coordinates can be merged
into their first representative too, now with w=1
at that retained zero. This normalization does not
touch the base/clock values on any nonzero row.
For all of these simplifications K_N retains its
tested values: N of each tested first-step input
has the same removed-coordinate rule as the input
and the clock still commutes with copying.
Chronology stays lower triangular. No removal is
claimed for the original full nonlinear tableau.

At least five distinct nonzero unmasked labels exist
by scalar quadrature: with at most four, the square
of x times their nodal product costs at most ten
and has zero true quadrature (mask weight sums
vanish) but strictly positive integral. Every such
label is still present in the compressed bank.

## 3. Early repeats, dormant rows, and the last allowed configurations

After compression no nonzero repeated label can occur
if at most three distinct nonzero labels have so far
appeared in the physical prefix. Indeed any repeat at
t among those labels has unequal w by definition of
compression. Let V be the product of the k≤3
distinct nonzero factors. Use the anchored inputs
P=x V R with arbitrary deg R≤k−1. They vanish
on the entire prefix (including all x=0), cost≤6,
and give zero numerical primitive at both the old
and new t rows. The common polynomial error at t
times two unequal w values gives J P(t)=0 for this
entire test space. Dividing V by x−t and scaling t
to 1 contradicts the nonsingular x(1−x) Gram on
degree≤k−1 of the nonzero remaining nodal product.

Consequently the first four retained rows have
distinct numerical labels. They all have w≠0:
a putative first w-zero proper row among them would
have at most three earlier active rows with distinct
labels. Its true N(w x^j)=0 for j=0,1,2 makes all taps
to them vanish by Vandermonde. The two exact scalar
primitives at its nonzero clock then conflict on its
diagonal. Zero rows here are already head-active
by the compression convention.

Write z for the fourth label. If z=0 the prefix
has the first remaining type: three distinct nonzero
active rows, then the unique active zero. Its fifth
row must be a new proper label, since a repeat with
≤3 previous proper labels is impossible. No condition
on that fifth amplitude is asserted in this case.

Suppose z≠0. The true fourth diagonal is zero:
the input x times the product over the first three
labels has its first nonzero entry there; its
commutator lies in wP₂ and has zero error at the
three previous w-active distinct clocks, so it
vanishes everywhere. At a new nonzero fifth label
the same argument uses x times the first four factors,
allowed grade five and cubic error. At an unequal
repeat of a nonzero label at fifth, or at an active
zero debut at fifth, use instead p−w, where p is
an anchored polynomial fitting the four old nonzero
proper w readings. These alternatives can only
occur after four nonzero proper labels (otherwise
the earlier repeated-label exclusion or merged
active-zero rule applies). The p exists by ordinary
Vandermonde, deg p≤4. The new value p(x₅)−w₅
is nonzero, including at a zero head-active debut,
so the same cubic commutator refunds its diagonal.
Thus every case now studied has fourth and fifth
diagonals zero in the tested compressed bank.

## 4. Nested four/five divided differences reject a fifth fresh active

For an all-w-active distinct m-site prefix let
δ_m be highest divided difference and divide the
matrix rows and columns consistently by the stage w
amplitudes, writing ρ_i=x_i/w_i. Its normalized
scalar polynomial input x^jρ corresponds to old
x^(j+1); the ideal normal output is x^(j+1)ρ/(j+2).
For m=4 and m=5 the explicit last diagonal
implies δ_m N_normal is supported on its first
m−1 rows. It kills ordinary powers through
m−3 by the head relations N(w x^j) above
(through j=1 or 2 respectively). Thus it is
κ_m δ_(m−1) for a scalar κ_m possibly zero.
If B_j^(m)=δ_m(x^jρ), the scalar error polynomials
are killed by δ_m for j=0..3 at m=4 and j=0..4
at m=5. This gives the genuine recurrences

    ((j+2)κ_m−1) B_(j+1)^(m)
       = (j+2)κ_m x_m B_j^(m).

The identity follows from
δ_(m−1)(x^jρ)=δ_m((x−x_m)x^jρ).

Now suppose the fifth label t is new and w-active.
Write M_j=B_j^(5), B_j=B_j^(4), k=κ₄.
If κ₅=0 then M₁,…,M₅ vanish, forcing all x_iρ_i=0
by Vandermonde, false at a proper active i.
Write S=1/κ₅. Then B_j=M_(j+1)−t M_j
satisfies B_j=S M_(j+1)/(j+2), j=0,…,4.
Eliminating consecutive moments from the two recurrences gives

    [((j+2)k−1)t−(j+3−S)kz] M_(j+2)=0,  j=0,…,3.

If t≠0, then M₅≠0 by backward recurrence
(otherwise all five first moments vanish), and k≠0
since otherwise B₄=0. The bracket vanishes at j=3
and has nonzero slope k(t−z). Thus M₂,M₃,M₄=0,
and backwards M₁=M₀=0 as well. The first five
moments on five distinct nodes are invertible,
contradiction. This allows a head-active zero among
the first three; only refund at fourth requires
z≠0.

If t=0, the four previous labels are nonzero. The
five-site recurrence forces exactly one of
M₁,…,M₅ to be nonzero. The same is true of
B₀,…,B₄ with index one less. Nonzero only at
B₀ or only at B₄ is impossible by invertible
four-node moments (use xρ or ρ, respectively).
For an interior index, the two adjacent four-site
recurrences force both k=0 and a nonzero multiple
of k equal to 1, since z≠0. This also contradicts.
Thus there is no fifth new head-active label.

## 5. Fifth dormant or repeated: the contact must be the fourth clock

If the fifth label t is new and w-zero, its row's
functional on the first four head-scaled inputs kills
1,x,x² by the three head advances. Hence it equals
κ δ₄. If instead t is an unequal proper repeat of
an earlier label, form the cross row contrast
w_old N_fifth−w_fifth N_old. It kills those same
three head inputs (their outputs at the same clock
are a common polynomial times the actual w), and
has no fifth diagonal tap by the refund. Again its
restriction after head scaling is κ δ₄. These formulas
also cover a repeated fifth with w_fifth=0. The
contrast is not normalized by that possibly zero w.

In both cases the scalar primitives through degree six
give, for j=0,…,5,

    B_j^(4) = λ t^(j+2)/(j+2),   λ≠0.

For a dormant new row the scalar factor before this fit
is 1, and for an unequal repeat it is w_old−w_fifth≠0.
The comparison functional is nonzero because t≠0
and the first such primitive is nonzero. Substituting
in the four-site recurrence at two successive j
gives ((j+2)κ₄−1)t=(j+3)κ₄z. Hence κ₄≠0,
t=z and κ₄=−1. Therefore the only other allowed
prefix type consists of four distinct nonzero
w-active rows followed by a repeat of **the fourth**
at unequal w amplitude; the repeated row may be
w-zero. The first four labels in this type are all
proper, since a repeat after only three proper labels
was already impossible.

The last displayed moments also fix the effective
four-site residues: up to a common scale, the
coefficients ρ_i/V₄'(x_i) form the actual degree-five
quadrature for x dx on [0,z]. This is a necessary
signed read for later analysis, not a claim of
positivity of individual original weights.

## Reproduce

    python3 -B replay.py
    lean -j1 FiveNestedScalar.lean
    sha256sum -c SHA256SUMS

Only the algebraic scalar identities are kernel
checked. The original physical clearing, compression
and chronological dispatch are mathematical.
