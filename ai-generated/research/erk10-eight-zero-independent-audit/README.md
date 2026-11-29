# Independent ERK10 eight-zero audit: restored scalar and physical checks

This packet independently checks the scalar projection of the six-live
non-Lobatto leaf, the signed reverse calibration guards, and the implication
from a genuine later grade-four match at eight zero weights to the
seven-zero problem. It is not by itself a branch closure. The actual
z8 causal ingress, the existence of a usable match in the Lobatto leaves,
and the direct z7 classification are separate arguments.

The November 29 audit of the original three leaf packets was completed
before a cloud reset. The exact original b1235c3d tree and the original
independent balance script were lost; this is a reconstruction with its
own source and receipt, not a byte reproduction of the old manifest.
The current exact replay uses SymPy over integers/rationals and never
assumes an unknown algebraic clock has a reduction modulo a small prime.

## A. Exact non-Lobatto double resultant

Assume the non-Lobatto chronology gives six truly live physical sites,
including the actual terminal clock 1, and nonterminal live clocks
p, w, q. The arithmetic uses their membership in that live clock grid,
not their physical placements. The reconstructed causal proof takes
p and w at rows 5 and 7 and q in the later reverse window. Let I(f) be integration
from 0 to 1 and J(f) the primitive with zero constant term. Put

    L = 42X⁴ − 84X³ + 56X² − 14X + 1,   H = XL,
    U = X²(X−p)²,   W = (1−X)²(X−q)².

The two required chronological identities are

    p⁵ H(w) = w³(10p²−15pw+6w²) H(p),
    I((w U − XU + J(U)) W) = 0.

These are **premises** of this independent scalar leaf. The second still
uses the genuine quadrature grade nine; it does not follow just from the
first equality or univariate precision of the candidate's scalar nodes.

For the monic degree-five hull of the five live nonterminal nodes, test this
hull times (1−X) and the four monomials through degree 3. All evaluations
are zero and all four moments are paid. The fixed positive Gram for
(1−X) on degree at most 3 is nonsingular; hence the hull is proportional
to A + αB with

    A = 462X⁵ − 1050X⁴ + 840X³ − 280X² + 35X − 1,
    B = 126X⁴ − 224X³ + 126X² − 24X + 1.

The replay verifies both orthogonality lists and Res(A,B)=964197696.
A live nonterminal zero would force α=1, hence A+B=11H and the Lobatto
node set. Thus p and w are nonzero in this leaf. The arithmetic below
needs only p,w nonzero, w≠p, and the stated three hull memberships; there
is even a separate q=p fallback. No comparison or ordering of p,w,q
is used in the scalar exclusion.

Let D(z) = [A(z) B(p) − A(p) B(z)]/(z−p), an exact polynomial
quotient before any specialization. Let F be the difference of the
first chronological identity, divided by p w (w−p); also an exact
polynomial quotient. Let G = 12600 I((w U−XU+J(U))W). Then

    E = Res_w(D(w),F) = 23958 L(p)^3 T20(p)

for an exact degree-20 integer polynomial. A true candidate makes E zero.
If q≠p, set R=Res_q(D(q),G). Then both
S1=Res_w(D(w),R) and S2=Res_w(F,R) vanish at p. Their degrees in p are
80 and 68, and the exact integer polynomial gcds gcd(E,S1), gcd(E,S2)
are both 23958. This uses no exclusion of q=w. If q=p instead, replace
D(q) in R by q−p; the degrees are 20 and 17, the gcds 22 and 2. Thus
every case is impossible in characteristic zero. All specialization
arguments are one way (shared finite root makes the fixed Sylvester
matrix singular); no monicity or non-drop assumption at the true p is
needed. The optional historical divided q−w replay is redundant but also
checked: remainder D(w), resulting degrees 92/87, gcds 23958/23958.
One must not cancel q−w on a physical repeated node without a distinctness
proof; the undivided calculation avoids that issue entirely.

## B. Signed, zero-weight-safe leading reverse calibration

Use true reflected clock y=1−c, strict reverse N (actual A transpose and
row reversal), ordinary weight column v and true leading error
u=N(y v)−y²v/2, half the historical h. Original order ten pays Nv=yv
and the three primitive errors D2,D3,D4 in the respective annihilators
of E7,E6,E5 by scalar integration by parts. Multiclock h puts those three
rooms at u P0, u P1(y), u P2(y); N maps the first two into the next
rooms. Thus the five low reads after Nv=yv are, with shared N:

    N(yv)  = y²v/2 + u,
    N(y²v) = y³v/3 + u P₁(y),
    N(y³v) = y⁴v/4 + u P₂(y),
    N(u)   = u Q₁(y),
    N(yu)  = u Q₂(y),

where subscript denotes maximum degree, not identical coefficients.
No full reverse order or division by v is used. A reverse
coordinate may be skipped for these five reads exactly when all the
tested sources and outputs can be preserved. In particular v=u=0
suffices for any clock y: all sources and model/error outputs are zero
there, so deleting that coordinate from the linear bank retains every
other equation. A row with v=0,u≠0 cannot be removed by this argument.
A row with u=0 and v≠0 may not simply be removed either. The true
reverse origin is separately skipped for these five reads because
y=u=0; it cannot be skipped in Nv=yv when v≠0. Literal original 13 has
v≠0 and y≠0 by the shift-one floor, and by strictness u=−v y²/2≠0.
No ghost can come before this literal first nonorigin reverse row.

Here is a useful calibration cross-check independent of any weighted
clock pools. If the first four retained nonorigin rows are u-active and
at distinct clocks x₁,…,x₄, divide rows and columns only by their nonzero
u amplitudes. The five input vectors become
ρ, xρ, x²ρ, 1, x, with ρᵢ=xᵢvᵢ/uᵢ. A ghost on one of these
clocks has ρᵢ=0 but is **still an active coordinate**. On the true first
retained nonorigin row x₁ρ₁=−2≠0.

For m=3,4 take the highest divided difference δₘ on the first m distinct
active clocks and put Mⱼ⁽ᵐ⁾=δₘ(xʲρ). The linear functional δₘN,
for the scaled strict matrix, is supported on the first m−1 rows and
annihilates powers through m−3 by the actual N1 and Nx laws. It equals
kₘδₘ₋₁. Indeed that is the one-dimensional Vandermonde annihilator
on m−1 distinct clocks, allowing kₘ=0. The other three laws give
for 0≤j≤m−2:

    ((j+2)kₘ−1) Mⱼ₊₁⁽ᵐ⁾ = (j+2) kₘ xₘ Mⱼ⁽ᵐ⁾.

This follows from δₘ₋₁(xʲρ)=δₘ((x−xₘ)xʲρ).
If k₄=0, the three moments of xρ imply xρ is constant on
four sites by Vandermonde, and the constant is nonzero by row 1.
For k₄≠0, write S=1/k₄, k=k₃, t=x₄, z=x₃ and Mⱼ=Mⱼ⁽⁴⁾.
The first-three moments Bⱼ=Mⱼ₊₁−tMⱼ equal S Mⱼ₊₁/(j+2).
Combine the two three-site recurrences with the four-site ones:

    [((j+2)k−1)t − (j+3−S)kz] Mⱼ₊₂ = 0,  j=0,1.

If t≠0, M₃≠0 (otherwise backward recurrence and invertible
four-site Vandermonde give ρ=0), and k≠0 (otherwise B₂=0).
The two brackets differ by k(t−z)≠0, so the second vanishes and
the first does not. Hence M₂=M₁=M₀=0 and ρ is constant on the
four sites, nonzero by row 1. If t=0, distinctness makes the first
three clocks nonzero, and the three moments M₁,M₂,M₃ cannot all be
zero because they are the consecutive moments of the three-value xρ
ending with a zero fourth coordinate. The four-site recurrence
forces exactly one Mᵢ nonzero at S=i+1. The i=2 case forces both
(2k−1)B₁=0 and 3 k z B₁=0, impossible. In i=1 or i=3,
respectively xρ or ρ is constant on the first three sites, nonzero
at row 1 and hence everywhere in those three.

Thus the first three readings satisfy uᵢ=λ vᵢ xᵢʲ with j=1 or 2,
λ≠0, and both sides nonzero. Subtract this profile on the **whole
original physical bank**: a=y(u−λ v yʲ). By the tested primitive
error for yʲ⁺¹v and N(yu), one has
Na = u R(y) − λ v yʲ⁺²/(j+2) with deg R≤2.
It is zero through the first three retained rows since a is zero
there and on any skipped earlier rows. The three distinct nodes
calibrate R(y)=y²/(j+2), whence Na=ya/(j+2) everywhere. Any first
nonzero component of a must have nonzero y, so strictness
contradicts this identity there. Then a=0 and the original u
moment against y reads 0=λ I(yʲ⁺¹)=λ/(j+2), contradiction.
This rules out that four-active distinct head, including a
base-zero fourth with active u at clock zero. It does not by itself rule
out a base-only row or repeated label between these active coordinates.

## C. Whole-tableau z8→z7 handoff and why it is not circular

Assume the literal normalized forward defect is a nonzero multiple
of e₂, the original f₄=3, BF₄=0, and a zero-weight earlier row g has
an actually later live row j with the same evaluation on every
actual E₄ vector. Because the clock is in E₁, the two clocks agree.
Let T act identically except (Tz)ⱼ=(zⱼ+z_g)/2. Its inverse
uses 2zⱼ−z_g. T1=1, T commutes with C and Y, A'=TAT⁻¹ is
strict and b'=bT⁻¹. The new weights at g and j are −bⱼ and
2bⱼ, respectively; both nonzero, and no other weight changes.

A product defect of T vanishes off j; at j it is
(xⱼ−x_g)(yⱼ−y_g)/4. Every product in an original rooted expression
through grade nine has at least one operand of grade at most four
(grade is tree size minus one), and that factor has equal readings.
Induct through every rooted expression using T1=1 and A'T=TA.
The actual new numerical/model pairs through grade nine are exactly
the old pairs transported by T on numerical coordinates and the identity
on scalar models. There is no truncation of the model map at grade five
and no assertion that a full reverse tableau preserves products.
In particular b' pairs all rooted tests as before and all actual
rank data through grade nine are unchanged.

The live row is clean for all F₄ by BF₄=0. Its matched ghost is
clean too; hence g≠2, and j≠2 since stage 2 has zero weight.
So Te₂=e₂ and the literal quadratic defect d'=Td=d survives.
The cubic r=Ae₂ belongs to F₃ and agrees across the pair, so
r'=A'e₂=Tr=r. Every member of F₄ is unchanged by T and vanishes
on both revived rows, so B'F'₄=0. The leading row transforms as
h'=hT^-1 by commutation with Y, and the invertible transformation is
within a single clock fibre. Thus the count of its supported labels
and the pooled h masses, as well as the ordinary clock pools, are
unchanged. This works if the shared clock is 0 or 1, including revival
of true forward 1 or splitting of true terminal weight at 14; it does
not assume distinct ordinary physical clocks after revival.

This establishes the input of a **direct** seven-zero theorem once the
eight-zero classification proves a suitable j. It is not legitimate
to use an exclusion of z7 that itself depends on the same z8 result.
In the historical audit the seven-zero terminal classification used
its actual seven physical ordinary stages (including signed repeated
pools), with a direct reduced-prefix/tail contradiction; the reverse
transfer z7→z8 in the *different f₃=3* cubic-rank proof is not a
dependency at f₃=2. The chronology and finite z7 census must still be
audited at their own source. In particular the retained size bound is
min(floor(m/2),m−3)+(6−m)≤3 for 3≤m≤6; merely using
floor(m/2)+(6−m)≤3 would be false at m=4.

## D. Historical finite balanced observations, not a replay claim

The independent pre-reset tables gave 360 fifth ordinary failures, 120
marked calibrations, 288 sixth ordinary failures and 96 free-K sixth
failures at each of primes 373 and 419. They used literal Cramer minors;
the six ordinary weights were unshifted six-node cardinal integrals,
including the true reflected origin, not a weighted five-node rule.
An off-grid marked ghost can only be tested with the guard supplied by
the proved support; at a pure off-grid first ghost, all original
retained-row tests have zero base there, and deletion is justified
only when the needed inputs and outputs are zero. The extra hr basis
and K must use their genuine normalized pooled value, in either
chronological pair order, not a proxy weight. No retained script for
those finite tables survived the reset; the current replay regenerates
the correct Lobatto nodes and weights but not those four counts.
Do not cite this reconstructed packet as replaying the full balanced
or unbalanced no-go.

## Reproduce

    python3 -B replay.py
    sha256sum -c SHA256SUMS

SymPy 1.14.0 was used. The scalar algebra is exact; no Lean proof
of the end-to-end z8 tableau argument is claimed.
