# DIRK14 width-19 M₄: the entire reverse-core-free invariant F₄ branch is excluded

The setting is the precise real width-19 order-14 ordinary DIRK,
C(2), terminal-one full-E₁₁ M₄ chart with f₄=2, f₅=4 and
reverse invariant-core dimension **k=0**. The actual nonzero
reverse cubic mark d is proportional to q or to (c−ρ)q.
The [five-head result](../dirk14-m4-corefree-first-five-exclusion/README.md)
already excludes d∥q and the affine marker with ρ=0. This
packet excludes the **entire affine case ρ≠0**, including
true physical contacts at ρ. Thus no member of the stated
k=0, f₅=4 branch exists. It does not close f₅=3, k=1/2,
another surplus, or the unrestricted 19-stage question.

## 1. The solid five-head interface and real parameter guard

By the literal [prefix](../dirk14-m4-invariant-fourth-physical-prefix/README.md)
and [head fit](../dirk14-m4-invariant-fourth-corefree-active-zero/README.md),
stages 1,2,3 are the single dormant origin and two singleton true F₄
masks. Stages 4–8 are the five active complementary head reads
with clocks a,b,c,0,t. The four proper labels are distinct
and nonzero. The actual fifth head row has zero diagonal.
In the affine case, at every actual w-active entry,

    (c_i−ρ)w_i = P(c_i),     (x−ρ)G(x)+S(x)P(x)=0,

with P dividing G=xD, deg S≤3, deg P≤5. Degree forces
deg P=5. Since the fourth head is active at zero and ρ≠0,
P(0)≠0. After a nonzero common scaling of w and P, P is
monic and is D/429 divided by x−a_* for one of the six
interior roots a_* of D. This formula is **not** a division
by c_i−ρ and imposes no equality on a dormant row.

Use the first-five formula's scale by t (of either sign).
Write in this clock variable x:

    C₃=x³−U x²+V x−Z,  C₄=(x−1)C₃,
    J₀=L+1, K₀=3L+5, M₀=4L+5, H₀=2L+5,
    U=12L/(5J₀), V=36L²/(5J₀M₀), Z=24L³/(5J₀M₀K₀),
    l=(L+5)/6, k₀=−L/30, m=−L/15=2k₀,
    U_j=J[x^j C₃] (left integration), Q=U₁/x.

The four proper first-five labels are the four distinct
nonzero roots of C₄. The five-head anchors give
U₁(x)=α x ŵ(x) at those four, α≠0, where the normalized
head is ŵ=w/t⁴. They also give
U₂=(l x+m)U₁+k₀x² C₄ identically. The previous proof
establishes L J₀ K₀ M₀≠0, and reality pays more:

    Disc(C₃)=5184 L⁶(L+5)²/(125 J₀⁴ K₀² M₀³),
    C₃(1)=−(L−5)(L+5)/(J₀K₀M₀).

Distinct real cubic roots imply Disc(C₃)>0, hence L>−5/4.
In particular H₀>0 and L+5>0. Also L≠5 because the fifth
proper clock is not one of the first three. There is no
numerical chronology assumption on any of the labels.

## 2. Two common equations from the five proper matches

Put s=1/t and z=s/L. Normalize P_s(x)=P(t x)/t⁵ (monic).
With e=1/α, f=−eρ/t, the actual relation says
P_s(x)=(e x+f)Q(x) at the four proper labels. This is
true even if a label equals ρ/t, because there both
sides are zero. Thus

    P_s(x) = ((1−e/5)x+d₀) C₄(x)+(e x+f)Q(x).

The constant coefficient gives d₀=p₀s⁵/Z, with p_i
the ascending coefficients of P. To specify the
remaining comparisons independent of a CAS, let

    R=xQ−x C₄/5,
    (R₄,R₃,R₂,R₁)=((4−U)/20,(2V−3U)/15,(2V−3Z)/10,−Z/5),
    (Q₄,Q₃,Q₂,Q₁)=(1/5,−U/4,V/3,−Z/2),
    Y₄=p₄s+(U+1)−d₀,
    Y₃=p₃s²−(V+U)+d₀(U+1),
    Y₂=p₂s³+(Z+V)−d₀(V+U),
    Y₁=p₁s⁴−Z+d₀(Z+V).

They obey Y_j=e R_j+f Q_j. The first two determine
e,f by the nonzero determinant Δ=R₄Q₃−R₃Q₄=
−3 L H₀/(125 J₀²M₀). The next two, after elimination
and scaling s=L z, imply E(L,z)=F(L,z)=0:

    E = 360 + 240 J₀ p₄ z + 36 J₀ M₀ p₃ z²
        + 6 J₀ K₀ M₀ p₂ z³ + H₀ J₀ K₀ M₀ p₁ z⁴,
    F = 576 + 360 J₀ p₄ z + 48 J₀ M₀ p₃ z²
        + 6 J₀ K₀ M₀ p₂ z³ − (L+5)H₀ J₀ K₀ M₀ p₀ z⁵.

For exact auditing, Y₂−eR₂−fQ₂ is L³F/(6J₀K₀M₀),
and Y₁−eR₁−fQ₁ plus (6L/H₀) times that is
L⁴E/(H₀J₀K₀M₀). The replay proves these rational
identities for general p_i by linearity in p_i.
No finite-field assumption about the unknown L,z is used.

## 3. What must actually happen at the next physical head row

The two masks already appeared; k=0 prevents
any repeated identical physical unmasked (c,w)
state from the local E₉ trace. There is no new
zero label state: at c=0 the active value is
uniquely P(0)/(−ρ), and the unique dormant value
was row 1. Thus a sixth complementary row
exists and is proper (the earlier width and
head count put it before the actual terminal).
It may repeat one of the four earlier proper
head clocks with a **different** w, or be a
fresh proper clock (active or dormant).

Use anchors x C₄ and x² C₄ of degrees five and
six, respectively, in the true mask-cleared
principal linear bank. Both are zero through
the literal first five head stages. If the next
clock is a repeat, they are still zero there.
If the next clock is fresh, the degree-five
commutator has head cap wP₃ and vanishes at
the first five distinct active head labels,
so is zero. At the fresh pivot its value is
minus the diagonal square times the new
nonzero input. Over the reals this forces the
actual diagonal to be zero. Hence both anchors
have zero numerical advance through all six in
either kind of entrance. This step uses only the
paid degree-five commutator, not an unproved
degree-six cancellation.

We need explicit head fits on the first four proper
values. Put

    R₂(x)=−5(L+5)x²/[7(L−5)] + L(L+5)x/[7(L−5)]
              −2L²/[35(L−5)],
    d₁=2L/[7(L−5)],       d₂=−L²/[35(L−5)],
    A₁(x)=l x+m−1,        A₂(x)=R₂(x)−(l x+m).

Direct integration yields
U₃=R₂ U₁+(d₁x+d₂)x²C₄, an exact symbolic identity
verified in the replay. Consequently

    J[x C₄]=A₁ U₁+k₀x²C₄,
    J[x² C₄]=A₂ U₁+(d₁x+d₂−k₀)x²C₄.

The primitive errors for x C₄ and x² C₄ have
head caps degree two and three. Both error
polynomials have zero constant at the active zero,
because their profiles and outputs are zero there.
On division by x at proper labels, they are therefore
affine and quadratic, uniquely fixed by the four
preceding proper active labels as α A₁ and α A₂
with the appropriate common sign. The actual next
proper row, even if dormant, must satisfy

    J[x C₄](x)  = α x ŵ A₁(x),
    J[x² C₄](x) = α x ŵ A₂(x).

### The unequal-repeat and dormant-fresh alternatives

In the repeated case subtract the actual two readings
at the same clock with different w. This forces both
primitive profiles zero. At that older proper root
of C₄ we know U₁≠0, so A₁=A₂=0 there. The nonzero
slope A₁ gives its sole root 2(L+15)/(5(L+5)),
where A₂=−(3L−5)²/[35(L−5)(L+5)]. Thus necessarily
L=5/3. This argument requires no division by either
w at the repeat and includes a repeated dormant value.
The exact gate Res_z(E,F)(5/3)≠0 excludes it.

For a fresh label eliminate the shared factor αxŵ
from the two primitive reads. Since x²C₄(x)≠0, use

    k₀ A₂(x)−A₁(x)(d₁x+d₂−k₀)
        = −L(x−1)(5(L+5)x+L−35)/(210(L−5)).

The fresh normalized clock is therefore
X=(35−L)/(5(L+5)). In particular L≠35 and L≠5/3
because X is neither zero nor the previous proper 1.
If its w=0, the first primitive requires J[x C₄](X)/X=0.
The exact value is

    −(L−35)(L−5)(3L−5) D₅(L) /
       [93750 J₀(L+5)⁵K₀M₀],

where D₅=29578L⁵+68475L⁴−212200L³−617750L²+
183750L+1071875. All prefactors are nonzero in the
case. The exact coprimality of D₅ and Res_z(E,F)
rules it out.

### The active-fresh alternative

Let Q₁=J[x C₄]/x=A₁Q+k₀x C₄. Multiply its
actual active sixth primitive by x−ρ/t; no division
by that factor is used, including at a physical
collision. This gives P_s A₁=(e x+f)Q₁. Inserting
the exact first-five polynomial identity, cancel the
nonzero C₄(X). At x=X it requires

    A₁(x)((1−e/5)x+d₀) − k₀ x(e x+f)=0.

Clear Δ in the expressions for e,f above. The replay
checks that its left side times Δ is L²/(450000
J₀²(L+5)²M₀) times the following polynomial G:

    G = 864(L−35)(109L²+45L−100)
        + 1800 p₄ (L−35)(26L²+5L−25) J₀ z
        + 120 p₃ (L−35)(32L²−5L−25) J₀ M₀ z²
        + 5 p₀ H₀ K₀ (158L⁴−3515L³−2025L²+2375L+4375) J₀ M₀ z⁵.

Thus E=F=G=0 is necessary at a fresh active sixth.
There is still no restriction on the signs of the
four proper clocks, or whether ρ coincides with them.

## 4. Characteristic-zero resultant certificate

The coefficient of z^j has L-degree at most j in E,F,
and at most j+3 in G. In a fixed Sylvester matrix
of z-degrees m,n, every determinant term uses
total coefficient index mn (sum the column shifts).
So Res_z(E,F) has L-degree at most 4·5=20 and
Res_z(E,G) degree at most 4·5+4·3=32, even at
parameters where a leading coefficient in z vanishes.
A common finite z forces each fixed-size determinant
zero regardless of those specialized degrees.

For each of the two Sylvester matrices, the minimum
sum of entry valuations over perfect matchings at the
four rational pivots L=−1,−5/3,−5/4,−5/2 is
(4,2,3,1). Thus both determinants are divisible over
characteristic zero by J₀⁴ K₀² M₀³ H₀. These factors
are forbidden, by the pivot ledger and the real
discriminant. No further factors are removed.
The replay computes this valuation bound from
the exact coefficient factors and the Leibniz
determinant formula, independently of the split
prime or omitted root.

At each split place above p=1237 or p=1361,
the D roots are distinct and all arithmetic
denominators and pivot factor leading
coefficients are units. Every one of the six
omitted-root choices achieves degrees 20 and 32.
The quotients after the paid division have
degrees 10 and 22. Their resultant is nonzero
at every omitted-root choice at either p.
The original degree-20 determinant also has
nonzero evaluation at L=5/3 and nonzero
resultant with D₅ in every case. The products,
in order of the two quotient leading coefficients,
their coprimality resultant, the dormant resultant
and the repeat evaluation, are

    1237 : [1233, 187, 1039, 422, 498],
    1361 : [168, 1237, 496, 685, 269].

The exact characteristic-zero degrees are
therefore preserved. Reduction of known
polynomial quotients commutes with the operations
at these places; nonzero reduced resultants
prove nonzero in characteristic zero. Only the
fixed root a_* is sent into the split place.
We never reduce the two unknown tableau parameters.

This exhausts the sixth row alternatives and the
affine reverse mark. Together with the separately
frozen constant and rho-zero proof it closes exactly
the indicated f₅=4,k=0 chart.

## Reproduce

    python3 -B replay.py
    lean -j1 SixthScalar.lean
    sha256sum -c SHA256SUMS

The Python has no third-party dependencies and includes the
exact rational-function audit of the explicit scalar formulas.
Stock Lean checks the cleared real discriminant, sixth cross factor,
repeat contact, and active factor implication, not the full rooted
chronology or the arithmetic census.
