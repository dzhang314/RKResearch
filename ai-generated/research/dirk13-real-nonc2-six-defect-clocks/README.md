# Unrestricted 17-stage real DIRK order 13: a non-C(2) defect has at most six numerical clock labels

Let (A,b) be **any** ordinary real lower-triangular 17-stage RK tableau
of rooted order 13. Set c=A1 and g=Ac−c²/2 (coordinatewise powers).
If g≠0 then

    #{ c_i : g_i≠0 } ≤ 6.

There are no assumptions on signed, zero, equal or repeated physical
weights, clock signs/range/order, zero rows, chronology, or block form.
This does not yet exclude the case of six or fewer defect labels, or
the C(2) branch g=0. The unrestricted minimum remains 17–18.

## The saturated cut and the exact terminal cardinal

We use the [standard genuine-stage-space notation and saturated
staircase](../../lower-bounds/characteristic-zero/dirk_orders12_through15_short_native_lower_endpoints_from_grade_six_20261123.md).
A stage input of tree size m has grade m−1. E_j is the span of physical
stage inputs of grades ≤j, F_j its pure (zero ideal polynomial) profile
space, f_j=dim F_j. C is multiplication by the true physical clock.
A, C raise grade at most one; coordinatewise multiplication adds
grades. The scalar companion of A is Jp(x)=∫₀ˣ p; that of C is Xp.
At order 13, full signed pairing of any two stage combinations with
grades summing to ≤12 is the integral of their polynomial profiles'
product. This applies also to nonhomogeneous combinations.

For g≠0 the established grade-six surplus gives f₆≥f₃+4≥6.
The degree-six scalar space contributes seven additional dimensions by
the ordinary Gram cutoff 6+6=12. Four strict increases E₆→⋯→E₁₀
force equality throughout: f₆=6, E₁₀ is all 17, and dim E₆=13.
The last output is nonzero because otherwise trimming gives a
16-row order-13 method contrary to the known lower bound. The cited
saturated staircase therefore gives c_s=1, Ae_s=0, and e_s∈E₆
for the true last physical row. This is derived, not a prescribed
terminal geometry.

Write e_s=H(c)+f, deg H≤6, f∈F₆. For every Q∈P₆ the genuine
pairing gives ∫HQ=b_s Q(1). Let

    h(X)=1716X⁶−4752X⁵+4950X⁴−2400X³+540X²−48X+1.

Direct rational moments give ∫h X^j=1/7 for every j=0,…,6.
Thus uniqueness by ordinary Gram gives H=7 b_s h. Pair e_s with
the actual f (grade 6+6=12): b_s f_s=0, so H(1)=1. Since h(1)=7,

    b_s=1/49,    H=h/7,    H(0)=1/7,    K=e_s−H(c)∈F₆.

Every member of F₆ is zero at the terminal, by the same paired
e_s test. In particular g_s=0. No positivity of b_i was used.

Call S the physical rows with g_i≠0, and the complementary rows
clean. Write r for the number of distinct c_i on S. In this proof
a clean row merely has g_i=0; it is *not* presumed high stage order.

## The quadratic/one-extra-amplitude alternative for r≥7

On S divide the actual vectors g C^j, g² C^k, g³ in F₆ by g entrywise.
Hence P₄+gP₂+span(g²), restricted to S, has dimension at most six.
Here P₄ contributes five independent columns, since r≥7.

If dim(P₄+gP₂)=5 then g=p(c) on S for p∈P₄. Since X²p also matches
a quartic at ≥7 labels and has degree ≤6, deg p≤2. Otherwise the
dimension is six. Two linearly independent a₁,a₂∈P₂ then give
g a₁=p₁, g a₂=p₂ on S for p₁,p₂∈P₄. These two identities imply
a₂p₁=a₁p₂ as polynomials (degree ≤6). Write a₁=d u₁, a₂=d u₂
with gcd(u₁,u₂)=1. Their independence gives deg d≤1. Thus p₁=u₁t,
p₂=u₂t with deg t≤3. At every dirty site at least one u_k is
nonzero, giving d(c)g=t(c) WITHOUT division by d.

Since the six-dimensional space is filled, there are q₄∈P₄,q₂∈P₂
with g²=q₄+g q₂ there. Therefore t²=d² q₄+dt q₂ as polynomials,
again degree at most six. If d is linear it divides t², hence
divides t, even if its root z is a dirty clock. Set P=t/d (constant
units allowed); this has degree ≤2 for linear d. For constant d
one has g=P(c) everywhere on S, and P²=q₄+Pq₂ rules out degree
three. For linear d the last polynomial equality also follows by
cancelling d² in the polynomial ring, not by division at a clock
value. Thus, apart from at most the one label z, g=P(c) on S.
At z the equation

    (g−P(z))(g+P(z)−q₂(z))=0

gives a *single* possible extra nonzero amplitude u=q₂(z)−P(z).
The polynomial P is not identically zero, since S has ≥7 clock
labels. If the extra amplitude is really attained, u≠0 and
u≠P(z), so the grade-four ordinary pure vector

    μ = g(g−P(c)) / [u(u−P(z))]

is the indicator of the actual physical rows with that extra
amplitude. It vanishes on clean rows even if P(c) does not.
It is pure because g² and P(c)g both have grade ≤4 and zero scalar
profile. This avoids identifying distinct physical rows at z.

## The commutator refund and the degree budget

For any stage combination v of grade d and profile p, the actual
R v=(CA−AC−A²)v belongs to F_(d+2), since XJ−JX−J²=0.
At the first physical i with v_i≠0, triangularity gives
(Rv)_i=−a_ii² v_i. Thus if that pure space vanishes there, a_ii=0.
Consequently (A C^k v)_i=0 for every k. If the pure primitive error
A C^k v−J(X^k p)(c) vanishes there, its integral at c_i is zero.
This argument uses chronological first nonzero row, never the
ordered size of the real abscissae.

For reference, the complete grade ledger is:

| causal contrast | grade | pure refund | primitive tests | pure grades |
|---|---:|---:|---|---:|
| P−g, corrected by the one mask if present | ≤4 | ≤6 | k=0,1,2 | ≤5 |
| (c−z)(P−g), at first ordinary clean pivot | ≤3 | ≤5 | k=0,1,2 | ≤4,5,6 |
| (c−v)(c−z)(P−g), at second pivot | ≤4 | ≤6 | k=0,1 | ≤5,6 |
| P−g in the remaining grade-six-head branch | ≤2 | ≤4 | k=0,1,2 | ≤3,4,5 |
| c(P−g) in that branch | ≤3 | ≤5 | k=0,1,2 | ≤4,5,6 |

In the first line the possibly grade-four mask satisfies C^k μ=z^kμ,
so every C^k contrast with k≤2 still has grade ≤4. The last line
uses an actual additional zero-pivot check for the grade-six
primitive, below. No hypothetical structure at grade seven is used.

## If F₆ vanishes on the clean rows

In the exceptional-amplitude case gP₄ and μ already fill F₆ (their
independence follows by the ≥6 other dirty clock labels); thus this
case is included. Set θ=P(c)−g+(u−P(z))μ if that amplitude is
present, and θ=P(c)−g otherwise. It vanishes at every dirty row,
has nonzero polynomial profile P, and therefore is nonzero by the
ordinary Gram pairing. Its first nonzero row is clean and has
nonzero clock v: if it had c=0, then K would have to vanish there,
contradicting H(0)=1/7 (the true terminal clock is 1).
The first line of the table now gives J_v(X^k P)=0 for k=0,1,2.
After X=vt this makes P(vt) orthogonal to all P₂ on [0,1].
Taking its own square gives P=0, contradiction even for negative v.

## If the clean projection is nonzero already by grade five

From now on there is no exceptional amplitude, and g=P(c) on S.
Since gP₄ contributes five dimensions vanishing on all clean rows,
the clean projection of F₆ has rank at most one. If some f∈F₅ has
nonzero clean projection, Cf∈F₆ forces its support on clean rows
to have a single numerical label z. Every member of F₆ vanishes
on all clean rows whose clock is not z.

Use v₁=(c−z)(P(c)−g), whose scalar profile is T=(X−z)P. Its first
nonzero row is clean with clock u different from z,0, by K and
H(0)≠0. The second table line gives J_u(X^k T)=0 for k=0,1,2.
Thus T(ut) is a nonzero multiple of Z(t)=20t³−30t²+12t−1, the
only nonzero cubics orthogonal to P₂ (a lower degree is impossible).
The vector v₂=(c−u)v₁ is again nonzero by its scalar profile. Its
first nonzero row is clean with clock v outside {0,u,z}. The third
line gives J_v((X−u)T)=J_v(X(X−u)T)=0. On writing t=v/u, these
last two primitive polynomials for Z factor, up to the indicated
nonzero rescalings, as

    2 J[(X−1)Z](t)   = t(t−1)²(8t²−9t+2),
    6 J[X(X−1)Z](t)  = t²(t−1)²(20t²−20t+3).

The two quadratic factors have no common zero: five times the first
minus twice the second gives 4−5t, but the first at 4/5 is −2/25.
This closes the early clean head, including repeated clocks and z=0.

## The only remaining possible clean direction, and why it fails

Here F₅ vanishes on clean rows, whereas F₆ has nonzero rank-one clean
image. Again put θ=P(c)−g. At its first nonzero row, clean, the fourth
table line forces its clock to be zero, since otherwise the three
moments would make P=0. Denote this chronological pivot by i; it is
nonterminal and K_i=−1/7. In particular the rank-one clean image
of F₆ is now explicitly spanned by K|clean. In fact

    F₃=gP₁,   F₄=gP₂,   F₅=gP₃,   F₆=gP₄+span(K).

For the intermediate equalities, F₅ and CF₅ both vanish on clean
coordinates, hence are in gP₄. A quartic multiplier whose next clock
power is again quartic on ≥7 knots has degree ≤3. Descend similarly
from F₅ to F₄ and F₃; all the asserted lower inclusions are actual
clock multiples of g.

Use the specific genuine grade-six error

    d=A(c³θ)−J(X³P)(c) ∈ F₆.

At i the input c³θ vanishes on all predecessors *and* at i because
c_i=0; the primitive evaluated at 0 is also zero. Therefore d_i=0.
Since K_i≠0 and the clean projection is one-dimensional, this d
vanishes at **every** clean row. This is a derived condition on one
primitive, not an assumption that every grade-six error vanishes.

The genuine contrast cθ has nonzero scalar profile XP, so its first
nonzero row is clean at a clock u≠0. The final table line refunds
its diagonal. The primitive tests A(cθ), A(c²θ), A(c³θ) now give
J_u(XP·X^k)=0 for k=0,1,2: the first two errors belong to F₅ and
the third is the d just isolated. On setting X=ut these conditions
make ∫₀¹ t P(ut)² dt=0, inconsistent with real P≠0. This disposes of
the last case and proves the advertised six-clock necessary condition.

The attached rational script checks the exact cardinal moments, the
two primitive factorizations and the incompatible quadratics. These
identities are subordinate to the above filtration/chronology proof.
