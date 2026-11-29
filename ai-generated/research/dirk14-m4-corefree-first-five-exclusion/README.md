# DIRK14 width-19 M₄ at invariant F₄: the core-free constant reverse mark is impossible

This is a real branch exclusion, not an unrestricted improvement of
the stage floor. Its precise setting is the width-19, C(2), terminal-one
full-E₁₁ M₄ chart of the
[physical prefix result](../dirk14-m4-invariant-fourth-physical-prefix/README.md),
with f₄=2, f₅=4 and reverse invariant-core dimension k=0.
The actual reverse mark d=D₃ is nonzero. Its degree-one head
description in the [core-free reduction](../dirk14-m4-invariant-fourth-corefree-active-zero/README.md)
has a constant or affine case. We exclude the entire **constant
case d∥q**. In the **nonconstant case d∥(c−ρ)q** we also exclude
ρ equal to a root of its fixed head divisor if none of the four
proper first-five head labels equals ρ. This includes ρ=0
unconditionally. The affine free-ρ and actual proper collision
branches are not settled here.

## 1. Two genuine anchored fits on the first five head rows

The previous results give literal physical rows 4–8 as the
chronological head entries a,b,c,0,t, with a,b,c,t distinct
and nonzero, all five head-active. Rows 2,3 are the two
singleton genuine F₄ masks; row 1 is the true dormant origin.
The physical diagonal at row 8 is zero. No assumption on
the signs or numeric ordering of a,b,c,t is made.

Let V₃=(x−a)(x−b)(x−c), and U₁=J[x V₃], U₂=J[x² V₃]
with the left primitive J. The principal complementary
bank after clearing the masks has the real primitive
errors w times affine for degree≤4, w times quadratic
for degree≤5. This is the exact already-paid linear
bank, not a new RK tableau claim. Both anchored inputs
are zero through the first four head reads (also at the
dormant origin) and have zero numerical advance at the
fifth by its zero diagonal. On the head-active zero
the primitives are both zero at x=0, so the two error
polynomials have zero constant term. Thus at each of
a,b,c,t:

    U₁(x) = α x w(x),
    U₂(x) = (l x+m) U₁(x).

Here α≠0, since otherwise the degree-five U₁ has four
distinct proper roots plus its double zero at the origin.
That also shows U₁ is nonzero at each of these four
labels. As U₂−(l x+m)U₁ is divisible by x² and vanishes
at all four proper labels, it satisfies the exact identity

    U₂ − (l x+m)U₁ = k₀ x²(x−t)V₃.

Use V₃=x³−u x²+v x−z. The coefficient comparisons give
(Lean checks the cleared expansion)

    k₀ = 1/6 − l/5,     m = 2 k₀ t,
    (3 l−2)u + 36 k₀ t = 0,
    (5−8 l)v − 30 k₀ t u = 0,
    (9 l−5)z + 10 k₀ t v = 0.

There are no divisions by an unverified pivot. We have
t≠0 and z=abc≠0. If k₀=0, the three coefficients then
force u=v=z=0 at l=5/6, impossible. Next 3l−2 cannot
vanish, and u≠0. Then 5−8l cannot vanish and v≠0;
finally 9l−5 cannot vanish. Write L=6l−5, J₀=L+1,
K₀=3L+5, M₀=4L+5. None of L,J₀,K₀,M₀ vanish. In
the variable scaled by t, put U=u/t, V=v/t², Z=z/t³.
The normalized cubic and its primitive quotient are

    C₃(x)=x³−U x²+V x−Z,
    U = 12 L/(5 J₀),
    V = 36 L²/(5 J₀ M₀),
    Z = 24 L³/(5 J₀ M₀ K₀),
    Q(x)=J[x C₃](x)/x=x⁴/5−U x³/4+V x²/3−Z x/2.

Set C₄=(x−1)C₃. It has the four normalized proper labels
as distinct roots. Positive or negative t is allowed.

## 2. The fixed quintic in the d∥q case

The previous core-free result gives w=P(c) on its
nonzero support with P dividing G=xD, deg P≤5, and
G+SP=0, deg S≤3. Since the literal active-zero has
w≠0, P(0)≠0. An everywhere quartic (deg≤4) fit is
already impossible by the same six-read argument
proved in Section 1 of that result: its mask-cleared
contrast has at least three nonzero clean active
labels by E₇ scalar separation, so the fixed
three-refund determinants apply. Consequently
deg P=5 and its monic normalization is exactly
D/429 divided by x−a_* for one of the six roots
a_* of D. Rescaling w to this monic normalization
does not change any head test.

Set s=1/t. By the first anchored fit the monic
polynomial P_s(x)=P(t x)/t⁵ agrees with a scalar
multiple of Q on the four proper labels. Therefore

    P_s(x) = (x+d₀) C₄(x) + θ Q(x).

For ascendant coefficients p_i of P, its constant
coefficient gives d₀=p₀s⁵/Z, and the x⁴ coefficient
gives θ=5(p₄s+U+1−d₀). Use the x³,x²,x coefficients
to give the three necessary rational equations:

    T₃ = p₃s² − (V+U) + (5/4)U(p₄s+U+1) + d₀(1−U/4) = 0,
    T₂ = p₂s³ + (Z+V) − (5/3)V(p₄s+U+1) + d₀((2/3)V−U) = 0,
    T₁ = p₁s⁴ − Z + (5/2)Z(p₄s+U+1) + d₀(V−(3/2)Z) = 0.

Take E=(T₃+(M₀/(12L))T₂) times 60 L J₀²K₀M₀,
F=(T₂+(K₀/(3L))T₁) times 15 L J₀²K₀M₀,
and H=T₁ times 10 L J₀²K₀M₀. The resulting
rows of coefficients in ascending powers of s are

    E = [12L²(200L³+617L²+490L+25), 120L² J₀K₀M₀ p₄,
         60L J₀²K₀M₀ p₃, 5J₀²K₀M₀² p₂],
    F = [−144L³(25L²+46L+5), −96L³ J₀K₀ p₄, 0,
         12LJ₀²K₀M₀ p₂, 4 J₀²K₀²M₀ p₁],
    H = [72L⁴(5L+1), 120L⁴J₀ p₄, 0, 0,
         10LJ₀²K₀M₀ p₁, 15(2L+5)J₀²K₀M₀ p₀].

We do not divide by 2L+5 or by a leading coefficient
in s at the unknown L. Use the fixed Sylvester matrix
sizes for Res_s(E,F) and Res_s(E,H); an actual common
finite root s forces their vanishing even if specialized
degrees fall. Their degrees in L are at most 35 and 40.

## 3. Why the split-prime test is a characteristic-zero obstruction

For each pivot L=0, −1, −5/3, −5/4, lower-bound
the order of vanishing of a determinant by the
minimum sum of entry orders over perfect matchings
of its fixed Sylvester matrix (Leibniz). Entries
are integer polynomials in L times a constant p_i.
The replay computes these structural bounds over
the rationals by the bitmask matching recurrence,
independent of a prime or a choice of a_*:

    matrix             0   -1   -5/3   -5/4
    first resultant    8    6      4      3
    second resultant  10    6      3      3

Thus both characteristic-zero resultants are divisible
by B₀=L⁸ J₀⁶ K₀³ M₀³. Only those already forbidden factors
are divided out. At p=1237 and 1361 all six possible
omitted roots reduce to distinct roots of D. All
coefficients are integral at the corresponding places
(the leading 429 of D and all checked integer
denominators are units). The two modular Sylvester
determinants attain degrees 35 and 40 at **every**
omitted-root specialization. Interpolation uses a
known degree bound and extra verification samples,
not guessed degrees. After known division by B₀,
both reduced residual degrees are 15 and 20,
and their resultant is nonzero at every placement.
The products of these last resultants are 47 mod
1237 and 143 mod 1361. Since B₀ has unit leading
coefficient, exact characteristic-zero division
commutes with this reduction.

Consequently the two characteristic-zero residual
resultants, of the same degrees, have nonzero
resultant. A putative L away from the forbidden
pivots cannot make both vanish, regardless of where
L or s is integral or of their signs. This is
not a finite-field search for tableau parameters
and does not reduce a candidate L or s modulo p.

## 4. The fixed quartic when the affine marker root is not a proper read

In the affine d∥(c−ρ)q case the preceding
core-free theorem gives (c−ρ)w=P(c) on head
support, P dividing G, with (x−ρ)G+SP=0,
deg S≤3 and deg P≤5. Degree forces deg P=5.
Assume ρ is a root of P, and none of a,b,c,t
equals ρ. Then w=P₀(c) on those four reads,
where P₀=P/(x−ρ) in a monic scaling.
The active zero implies P(0)=−ρ w(0).
If ρ=0, the x factor is canceled; if ρ≠0,
P does not contain x. In both situations P₀
is a monic quartic on four of the six roots
of D. This use does not require an equality
w(0)=P₀(0) at the active zero: the anchored
primitive equations there need only w(0)≠0.

Now for monic quartic P₀, with ascending
coefficients p_i, the first fit instead gives

    P₀(t x)/t⁴ = d₀ C₄(x) + θ Q(x),
    d₀=p₀s⁴/Z,        θ=5(1−d₀).

Its remaining three necessary rational equations are

    T₃ = p₃s+(5/4)U+d₀(1−U/4)=0,
    T₂ = p₂s²−(5/3)V+d₀((2/3)V−U)=0,
    T₁ = p₁s³+(5/2)Z+d₀(V−(3/2)Z)=0.

Use the same eliminations but smaller clearing factors
12 L J₀, 3 L J₀M₀, 2 L J₀K₀M₀, respectively.
Their ascending rows are

    E = [24 L², 12 L J₀ p₃, J₀ M₀ p₂],
    F = [−24 L³, 0, 3 L J₀M₀ p₂, J₀K₀M₀ p₁],
    H = [24 L⁴, 0, 0, 2 L J₀K₀M₀ p₁,
         3(2L+5)J₀K₀M₀ p₀].

The resultant degree bounds are 12 and 16, attained
at both primes for all 15 quartic divisors. The
structurally paid common pivot factor is L⁶ J₀² M₀
(the individual matching bounds are (6,2,0,1)
and (8,2,0,1), same pivot ordering). Both residual
degrees 3 and 7 survive and their resultant is
nonzero in all cases. The same characteristic-zero
argument excludes this separate affine subcase.

## Reproduce

    python3 -B replay.py
    lean -j1 FirstFiveScalar.lean
    sha256sum -c SHA256SUMS

The stock Lean file checks the scalar coefficient
expansion, the normalized slope relations before
division, and the monic remainder expansion. The
case-transfer from rooted grade bounds and the
characteristic-zero resultant argument are given
mathematically, with the finite arithmetic separate.
