# DIRK14 width-19 M₄ excess: the two-dimensional local core needs an active cubic quotient loss

This is a necessary chronological restriction, not an exclusion of the
whole M₄ surplus or a stronger stage lower bound. Use the actual terminal
chart and the notation of the separate [cubic hiding theorem](../dirk14-m4-cubic-hiding/README.md).
Here k=dim U=2, so the real shared linear band is

    M₃=span(d) ⊂ U,   M₄=U⊕span(q),   M₅=U⊕q P₁,
    M₆=U⊕q P₂,       M₇⁰=U⊕q P₃.

Use the earliest-pivot causal quotient π by U, but need only its Y
locality in this note; splitting by h is not required (and the local
cubic-hiding result is not needed). E inserts zeros at deleted pivots,
T=I−Eπ projects into U, N'=πNE, v'=πv and w=πq. This quotient keeps the
original scalar precision because 1ᵗU=0 and T commutes with Y. The
projected clocks include at least four distinct nonzero labels with
nonzero v' on some physical row: otherwise x times the product of
the at most three nonzero label factors has square integral positive,
whereas its quadrature (degree ≤8) would be zero.

Let a,b,u,z be the first four distinct nonzero chronological v'-weighted
debut labels, with representative rows chosen at their true first
nonzero v' occurrence. Give every earlier row with v'=0 its literal zero
base, not an invented common ratio. Define the **single** cubic

    P₀(x)=x(x−a)(x−b).

Then

    T(v P₀) ∉ span(d).                                           (1)

In particular the slope map L:U→ℝ defined by
πNm=w(A(m)+L(m)y) is nonzero, has kernel span(d), and an actual
unary advance supplies the second new dimension:

    E₁₀ = E₉ + C E₉ + A E₉,   dim(E₉ + C E₉)=17.                  (2)

This does not assert that A by itself achieves the full increase.
For (2), the annihilator of E₉+C E₉ is exactly U, by the distinct
supported q labels and M₄=U+span(q). Since Nd∈M₄, L(d)=0.
If L=0, N U⊂M₄ and hence N²U⊂M₅, so all projected degree-three
primitive and commutator reads needed below have the smaller cap.
The very same argument as for (1) then gives a contradiction.
When L≠0, some Nm∉M₄ for m∈U, so U is not killed by the whole
A E₉ addition, proving (2) by dimension.

## 1. Exact quotient grade ledger

Use primitive errors N(vP)−vJP bounded by M_(m+1) for deg P≤m,
and K_N(vP) bounded by M_(m+2). Here K_N=YN−NY−N²; see the literal
derivation in the companion. Quotienting gives the known
commutator correction

    K_(N')π−πK_N = π(−YNT+NTY+NTN+N²T−NTNT).

With general T(vP) the correction is in πM₆=wP₂. In particular
the projected scalar commutator is in wP₂ for degree ≤4.
For m=4 or 5, deg P≤m and deg R≤m−4, there is the genuine read

    N'(v'P−wR)−v'JP ∈ w P_(m−3).

This follows from N qR at its true grades 5,6 and the general
primitive correction πNT supported in πM₅=wP₁. It does not use
a possibly false claim that the projected base still satisfies D₁,D₂.

If T(vP₀)∈span(d), the single degree-three scalar primitive
error for P₀ is in w times the constant polynomials. Indeed
Nd∈M₄, so its correction is constant. The commutator applied
to that one input is in wP₁: the two possibly higher terms
πYNT(vP₀) and πN²T(vP₀) respectively use πYNd∈wP₁ and
πN²d∈wP₁, while the other terms are already in πM₅.
When L=0 the same two conclusions hold for P₀ by NU⊂M₄.
These are the only two smaller-cap facts needed.

## 2. Reconstructing the four-debut contradiction with just those reads

First the first three weighted debuts have w≠0. Otherwise, at debut
t≤3 take P=x∏prev(x−x_j) on the preceding distinct nonzero weighted
labels. v'P vanishes strictly before that row, including zero-base
or zero-clock predecessors, and has a nonzero value there. Its
projected commutator at the current row must vanish because w=0;
it is also −(N'ᵢᵢ)² times that nonzero value, so the diagonal
vanishes. Then primitively test all x·∏prev(x−x_j)·T with
deg T≤t−1; their degrees are ≤5 and error fits a w polynomial
by §1 (use the m=5 scalar case), so all primitive values at the
current nonzero clock vanish. Rescale to unit clock: the fixed
x dx Gram on degree ≤t−1 contradicts the nonzero nodal product.
No sign was required of a physical w or v'.

Now the negation of (1) gives the smaller commutator room wP₁
for v'P₀. Since this input is zero through the first two weighted
representatives, the output is zero there, so its affine
multiplier is identically zero. Thus the third weighted
debut has zero diagonal. The fourth has zero diagonal by the
degree-four input x(x−a)(x−b)(x−u), whose commutator in wP₂
vanishes at the first three weighted representatives. The
single constant primitive room for P₀ gives, at these first
three nodes, J[x(x−a)(x−b)](x_i) = W_i·H for one constant
H, where W_i=w_i/v'_i. Only the W at the four true weighted
representatives are divided by v'_i.

We show the other two needed constraints with a complete
literal-prefix dimension cut. At debut t=3,4 choose m=t+1,
d₀=t−3, and test v'P−wR, P∈xP_(m−1), R∈P_d₀.
Let D include every earlier label having two different
w_i/v'_i among nonzero-base rows, every earlier zero-label
with w_i≠0, and every earlier row with v'_i=0,w_i≠0 (including
a head-only numerical label). Imposing R=0 on D, and the
t−1 equations P(x_j)=W_j R(x_j), gives sufficient
conditions to clear every physical row strictly before the
current debut; repeated rows agreeing in ratio require no
extra condition. The allowed pairs have dimension at least
2+dim{R∈P_d₀:R|D=0}; projection to P is injective by the
t−1 nonzero head representatives. Their numerical advances
vanish through the current explicit debut. The true output
fit v' JP=wR_out on that whole prefix has deg R_out≤d₀+1
and R_out|D=0 by the same ratio and zero-base tests. Its
rank on the weighted representative values of JP is at most
1+dim{R∈P_d₀:R|D=0}. Hence a nonzero P in this bank has
JP zero at all t nonzero weighted representatives. It
already has a double zero at zero, so exactly
JP=λ x²∏_(j≤t)(x−x_j). Differentiating at earlier
representatives and taking the highest divided difference
of their R values gives

    Σ_(j<t) (x_j²/W_j)(x_j−x_t)=0,     t=3,4.

The two other genuine zero-prefix primitive reads through
the fourth explicit debut come from x(x−a)(x−b)(x−u) and
x²(x−a)(x−b)(x−u), using grades m=4,5. They say their
primitive values at all four representatives are respectively
W times one affine and one quadratic.

These are precisely the hypotheses of the checked scalar
four-debut theorem RKCert.FourDebut.fourth_impossible.
For a standalone outline, subtract the two divided
difference equations to obtain
Σ_(i≤3) x_i²/W_i=0, which together with the first equation
sets the first two moments to zero. Thus W_i is
proportional to x_i² times the derivative of the monic
three-point hull V₃(x)=(x−a)(x−b)(x−u). The constant fit of
J[x(x−a)(x−b)] gives a quadratic identity after cancellation
of x_i² and comparison at 3 distinct points. Its coefficients
force a+b=u, ab=u²/5. The two next primitives then are

    B₁(x)=x²(x−u)²(2x−u)/10,
    B₂(x)=x³(x−u)²(5x−2u)/30.

Their head multipliers are fixed at the first three nodes;
they equal E(x−u)/10 and E(x−u)(5x−u)/30 respectively,
where E is the common nonzero inverse scale of the W_i.
Eliminating W_4 at fourth label z forces
z²(z−u)³·5(z−a)(z−b)=0. All four labels were distinct and
nonzero, contradiction. This draws no conclusion about
W_4 itself, which may be zero, or about clocks after the cut.

## 3. Consequences for the literal deleted pivot placements

Each local vector m∈U with L(m)≠0 must start **strictly before
the second projected proper weighted debut**. Otherwise πNm
is zero at the first two projected weighted representatives by
triangularity of N and π. The two actual w values there are
nonzero, so its affine multiplier would be zero. This includes a
second echelon direction at a common clock. Its true leading
pivot is a removed row, not the second retained representative.

The first original nonzero proper weighted reverse row has clock t
and d_i=v_i t³/6≠0, because D₂=0 and all earlier vY^j,
j>0, are zero. Earlier d entries vanish by the same calculation.
Hence the first d pivot is exactly this physical row (and t≠0).

* If U has just one clock t, then t∉{0,a,b} and Tv is not
  proportional to d by (1). The first U pivot cannot precede the
  first d pivot: it would be at the same clock but base zero, and
  matching its zero in Tv would give Tv in the line span(d).
  Before the second pivot, if only the original nonzero weighted
  label t has appeared, D₂=0 gives d_i=v_i t³/6 at both pivot
  rows (N(vY²)=t N(vY) there), again making Tv proportional to
  d. Thus an original distinct proper weighted label must appear
  before the second U pivot. It is unchanged by the quotient
  because its clock differs from t, and the first two projected
  weighted labels are different from t. Therefore the old first
  proper d pivot, projected first proper label a, second U pivot,
  and projected second proper label b occur in precisely that
  strict order. The second projection coefficient is physically
  nonzero: at its literal pivot j,
  v_j−(6/t³)d_j≠0. This is a necessary placement, not an
  obstruction of that remaining placement.

* If U has two clocks and d has one clock t, denote the other
  U clock by s. Its first U pivot must actually have **nonzero
  ordinary v** and s∉{0,a,b}, since its only contribution to
  T(vP₀) modulo span(d) is through v at that pivot times
  P₀(s). It is strictly before the second projected proper
  debut by the nonzero slope. In particular a ghost pivot on
  this other clock or a pivot at zero is already excluded.

* If d occupies both U clocks t,s, split d=d_t+d_s and let
  γ_t,γ_s be v/d_j at the first literal d pivot of the
  corresponding block (denominators are actual nonzero d).
  Both local components have nonzero slope, opposite to each
  other, because L(d)=0 and ker L=span(d). Both pivots
  precede the second projected proper label. Equation (1)
  now says γ_t P₀(t)≠γ_s P₀(s); in particular it is not
  possible merely to reuse the first two projected labels
  for both actual deleted pivots. We have γ_t=6/t³ at
  the first original proper stage. No nonzero claim is made
  about γ_s without a further visibility premise.

No case above divides by a zero ordinary weight or conflates
a removed physical pivot with a numerical-clock label. A local
line may be supported on many repeated rows and the display
does not impose signs or sort clock values.

## Reproduce

    python3 -B scalar_replay.py
    sha256sum -c SHA256SUMS

The exact scalar replay is independent of a pinned Mathlib build.
The paid algebra source already in the repository is
ai-generated/lean/RKCert/FourDebutScalar.lean, with the sharper
physical input and quotient guards proved above.
