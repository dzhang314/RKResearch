# Both prospective fifth Legendre pivots survive on the free arithmetic opening

Take the same [remaining real/characteristic-zero quiet-eighth arithmetic chart](../sdirk-eight-mixed-quintic-regular-arithmetic-free-head-weight-independent-eighth/README.md) of strict ten-stage SDIRK order eight. The first is the sole nonzero quadratic defect, silent for both readings; the nine other clocks are distinct, physical eighth is ordinary-silent and reverse-live, T genuinely quadratic, S genuinely mixed quintic, and the fourth/fifth amplitudes are nonzero. The sixth or seventh need not be a nonhole. Fix a physical fourth pair (γ,s). Both prospective roots y of the actual fifth quadratic Q have J≠0 by the [three-head isomorphism packet](../sdirk-eight-mixed-quintic-arithmetic-three-head-isomorphism-weight-independent-eighth/README.md).

Let hᵧ=H(y)−E₃(y)rs/J be that root’s finite calibrated amplitude, L(X)=L₄(γX), and l the affine fit to L/h on stages 2 and 3. **For either prospective root, L(y)−l(y)hᵧ is nonzero.** In particular the actual fifth Legendre calibration can be inverted without introducing a lost-slope branch. This does not make the alternative fifth a tableau or assert hᵧ≠0 there. A separate, irreducible rational degree-54 terminal diagonal is excluded for all orientations; it has **38 positive real roots and none negative**. Neither this branch exclusion nor the rank checks below change the unrestricted real **10–11** interval.

## Genuine fixed resultants and the terminal factor

Use v²=1/2, u³−4u²−u+2=0, A=2+2v, B=3+4v, s=c₄/γ, y=c₅/γ, E(X)=(X−A)(X−B), E₃(X)=E(X)(X−s). In the [actual free head readings](../sdirk-eight-mixed-quintic-regular-arithmetic-free-head-weight-independent-eighth/README.md#two-original-derivative-free-clock-curves), D(X)=[L(X)−l(X)H(X)]/E(X), d=D(s)≠0, H₅=JH(y)−E₃(y)rs and J hᵧ=H₅. The original polynomial

    V(s,y) = J D(y)+(y−s)l(y)rs = [J L(y)−l(y)H₅]/E(y)

has (γ,s,y)-grades (4,3,3). A finite actual root with the indicated loss therefore makes the fixed (2,3) resultant of Q,V vanish. For a nonphysical prospective root, the identity J L−lH₅=E(y)V alone would be trivial at an early-clock collision. This guard is paid separately below.

Put C(s)=(s−2+2v)[s²−(6+8v)s+237/17+380v/17] and

    P(s)=Resᵧ(Q,V)/(d² C(s)).

The original division is exact and multiplied back, yielding (γ,s)-grade (12,3). Both d and C(s) are nonzero for the physical fourths, from the [literal fourth pivot](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md) and [exceptional-fourth closure](../sdirk-eight-mixed-quintic-regular-arithmetic-exceptional-fourth-weight-independent-eighth/README.md). The [weight-correct terminal pair](../sdirk-eight-silent-eighth-entire-arithmetic-closed/TERMINAL-WEIGHT-ERRATUM.md#what-the-actual-reads-give) has physical clocks x=1−γ, c=x−uγ, k=1+2u−u². Write l₉=γl(c/γ), l₁₀=γl(x/γ), both original polynomials. Their terminal comparison is

    M₉(γ)=k l₉ L₄(x)−2 l₁₀ L₄(c).

Its degree over K=Q(v,u) is nine. The norm over u is the determinant of multiplication on 1,u,u², degree 27 in γ over Q(v); the further norm over v has primitive irreducible factor H₅₄ to exponent one and no other factor. Sturm variations 46,46,8 at −∞,0,+∞ give 38 positive, zero negative roots. The fixed fourth-height gcd argument below proves V(s,y)≠0 at either prospective root. If y=A or B, calibration H₅=JH(y) and hence L(y)−l(y)hᵧ=0 automatically. The actual fifth already has four distinct heads. For the unpadded assertion, both prospective roots are proved different from **each** of A,B,s as follows. For each fixed evaluation Q(s,A), Q(s,B), Q(s,s), the original (γ,s) grades are (4,2); the two s-resultants with the two true clock planes keep their two nominal U-grades 4·41+2·140=444 and 4·68+2·176=624, and are coprime at both generic coefficient places below. By the leading-unit argument in the last section, none of the three original collision conditions can hold. This pays E(y) separately for both candidates and proves the announced unpadded assertion.

## Exact cancellation on the original degree-54 field

Let D₅₄=Q[γ]/H₅₄. The matching pair (v,u) is explicitly reconstructed **in this field**, not by identifying a factor seen only modulo a prime. Write the intermediate norm a(γ)+b(γ)v; v*=−a/b is checked to satisfy 2v*²=1. Substitute in M₉=c₀+c₁u+c₂u². Reducing c₂² times the suffix cubic modulo that quadratic gives

    X = c₁²−c₂ c₀+4c₂ c₁−c₂²,
    Y = c₁ c₀+4c₂ c₀+2c₂²,       u*=−Y/X.

All inverses are certified by extended Euclid modulo H₅₄. The cubic and M₉ both vanish at u*, and the denominators are nonzero. The norm-degree equality with exponent one means there are no other matching signs/suffixes. This also follows from uniqueness at the selected split places, checked in all six orientations. With this matching embedding, reduce every coefficient of the two paid, genuine clock curves f₀,f₁ in D₅₄[s]. Their degrees remain 41 and 68. Both contain **d(s)²·P(s)**, with successive quotient degrees 37,34 and 64,61. All four equality checks explicitly multiply the corresponding factors and quotients in this original number field. The squared d factor is not canceled from any unrestricted curve: the cancellation is licensed only on this original diagonal where the exact divisions have just been verified, and only on a physical fourth where d≠0. P(s) is *not* discarded; it is the remaining locus to be checked.

The finite calculation uses (p,v,u,γ)=(631,584,345,629),(953,707,85,888). The rational H₅₄ reduction is full, squarefree and has the stated simple root there. At each of all five other pairs (v,u) the two full clock curves retain degrees 41,68 and are coprime in s. At the matching pair, the reduced gcd of the original sections is the monic associate of d²P: after the two exact original divisions the cofactors are coprime. The quadratic d and cubic P have unit leading coefficients and are coprime to each other. Therefore any attempted true s is integral over that place and reduces to one of these three simple P roots, not to another branch of d. One could alternatively deduce that s itself is a root of the original cubic P, since the divided cofactors admit no common original root. No field generated by s is assumed linearly disjoint from the known fields.

## A real shape or a false affine-times-L direction?

At the three remaining fourths per place, Q has full degree two, distinct finite roots and unit leading coefficient. Both have J≠0 in these fibers. Compute the ten three-row minors of the undifferentiated W₀,W₁,W₂,W₄,W₅ pencil in the *actual* terminal ratio z. The first minor is a full cubic and forces z integral. At one fifth the reduced minors are coprime. At the other, where reduced V vanishes, their reduced gcd is exactly a monic linear polynomial. This does not justify dividing any characteristic-zero physical constraint by a candidate z: we only use it to determine the **reduction** of z. At that reduction the 5×3 physical shape matrix has rank two and an explicit kernel vector, checked via a nonzero 2×2 minor and all five dot products. Normalize the would-be three shape coefficients projectively before reducing; the reduced shape is this vector up to a nonzero scalar, even if the true mixed coefficient reduces to zero.

The remaining direction looks like a legitimate affine-times-L shape to these ratio minors, but it fails ordinary quadrature. For the six known ordinary pegs e=(γA,γB,γs,γy,c,x), put N₆(X)=∏(X−e). The genuine monic eight-node polynomial is N₆(X)(X²+mX+n). Define W(F)(x)=∫₀¹[F(x)−F(Y)]/(x−Y)dY. The [actual ordinary cardinal law](../sdirk-eight-mixed-quintic-regular-arithmetic-exceptional-fourth-weight-independent-eighth/README.md#the-two-original-equations) at the four heads is

    hᵢ [W(N₆)(eᵢ)n + W(XN₆)(eᵢ)m + W(X²N₆)(eᵢ)] = μ T(eᵢ).

This is in physical-clock coordinates on [0,1]; the normalized-clock version uses moments Uʲ/(j+1). T is fit using the actual S/h at the first three heads; the surviving fourth/fifth sections have nonzero amplitudes. Changing the common scale of the shape only changes μ. The four-by-four homogeneous matrix in (n,m,1,μ) must therefore be singular over the true field, irrespective of the missing sixth/seventh clocks or any common root there. Its determinant depends linearly on T, so normalize the shape independently before reducing. At all selected fibers T is reconstructed by interpolation through distinct unit pegs with nonzero amplitudes, and this same determinant reduces to a nonzero value. Equivalently the matrix has full rank, which cannot be fixed by allowing μ, m or n to be nonintegral.

| p | fourth s | fifth y whose ratio survives | unique reduced z | physical-clock cardinal determinant |
|---:|---:|---:|---:|---:|
| 631 | 379 | 315 | 149 | 202 |
| 631 | 474 | 584 | 67 | 296 |
| 631 | 506 | 175 | 249 | 385 |
| 953 | 143 | 936 | 311 | 770 |
| 953 | 306 | 465 | 874 | 806 |
| 953 | 519 | 280 | 321 | 886 |

This proves that the full irreducible H₅₄ is excluded in characteristic zero, not merely that six guesses for an equality miss over finite fields.

## The full fifth-pivot projection

Reverse each original γ polynomial at its grade to U=1/γ. Any s with f₀=f₁=P=0 gives both fixed s-resultants zero at its U. The two heights have full U-degrees 12·41+3·140=912 and 12·68+3·176=1344 at (1783,79,191) and (1129,203,238); the full original leading coefficients are units. Their reduced common divisor is the monic associate of the reciprocal M₉³, of degree **27**. An exact common divisor of this full primary cannot lose degree on reduction: after making it monic its coefficients are integral, since all roots of the full leading-unit primary are integral, and monic division commutes with reduction.

For the necessary original lower multiplicity, localize K[U] at the irreducible reciprocal M₉. Its residue field is the matching D₅₄ just constructed; the degree is nine since D₅₄ contains both v* and u*, and [K:Q]=6. Here the leading coefficient of P as a cubic in s is a unit, so make it monic over the valuation ring. Modulo M₉ both f₀ and f₁ are divisible by P. In the free rank-three algebra modulo this monic cubic, multiplication by either fⱼ therefore has **all entries divisible by M₉**. Its determinant, the s-resultant up to a leading unit, is divisible by M₉³. Reciprocating did not change those original divisions on M₉, where U is a unit. This is the original multiplicity needed to exhaust the entire finite gcd of degree 27; merely counting nine distinct γ or observing a triple factor in one reduction would not suffice. Since the whole rational diagonal H₅₄ is physically excluded, P cannot vanish at a physical clock pair. In particular both prospective fifths have V≠0.

## Replays

Run `python -Bu certify.py` and `python -Bu direct.py` with python-flint 0.9.0. The first constructs both entire characteristic-zero clock curves, the original norm field and full exact divisions, then the degree-preserving global heights, all local clock/ratio polynomials and the four-head mass matrices. Direct replay at 1783 reconstructs both full clock planes by actual tap interpolation, then the new cut on a 7×16 genuine clock grid with six trial fifths and holdouts, the three independent early-clock collision cuts from each interpolated Q, and the terminal profile on an independent 13-height grid. At both fiber places it recreates all twelve true fourth sections from scalar samples, and independently integrates XʲN₆/(X−eᵢ) coefficientwise rather than using the divided-difference formula. Run `python stock.py LEAN EMPTY_DIRECTORY` for the [module-first portable source](../../lean/RKCert/ReviewedNative/SDIRK8GenuineMixedQuinticArithmeticFifthLegendrePivot.lean) and importing consumer. Its 38 gates certify full finite Bézout arrays, shape-kernel directions/minors and four-by-four actual cardinal determinants; the physical and original-field implications are source mathematics.
