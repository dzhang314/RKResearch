# Zero-β, signed cubic rank three: the second/third-slack head has at most sixteen real values

Use a characteristic-zero ordinary order-nine strict SDIRK tableau at width ≤13, exact active depth seven, ordinary cubic pure rank two, signed cubic pure rank **three**, ℓ=2, k≥4 and ordinary first-pair parameter β=0. Then the actual off-second shift z is a root of one cubic over K=Q(q), with **irreducible absolute norm degree 24**, and the off-third shift is x=q+2z−2. There are **at most 16 real heads (g,z,x)**, with multiplicities by increasing q of 1,1,3,3,3,3,1,1. The two orders of the first shifts are not counted. Existence is not asserted at any of these values. This covers arbitrary original b, including silent stages. It excludes neither the remaining signed-rank-two branch nor width thirteen.

## Original rank and three-hop payments

Use N=A/g−I, h=N1, H=diag(h), T=1/g=7q+2 and Lⱼ(h)=(J−I)ʲ1 at scalar y=1+h, where J integrates from zero in y. The [clean second-slack head](../sdirk-nine-seven-edge-zero-beta-clean-support-and-head/README.md) gives first shifts u,v=1±√2, second t=2q and z, on-third c=3q, on-fourth a=4q, with u,v,t,z,c distinct. On the entire subset through height four only the source is dirty, with d=1/2. This is true even for k=4 with another possible dirty fifth row. All true on and off extremal incoming feeds Fⱼ=(Nʲ1)ᵢ used below are nonzero by the seven-hop sum or the [off-block path theorem](../sdirk-nine-seven-edge-slack-and-support/README.md). In particular the true x differs from both c and a (its forward and reverse partners), not necessarily other clocks.

At signed rank three, K₅=R E₃ has dimension six. The argument is in the [signed-rank-three third-singleton proof](../sdirk-nine-seven-edge-second-slack-third-singleton-excluded/README.md): E′₃ has dimension seven, R is invertible and E₃ has dimension six. We use its **local** prefix computation, not the k=3 conclusion: the same predecessor-closed subset source,u,v,t,z,c exists here, because the off-second may not feed the on-third. Its six E₃ readings are injective, and the first five have rank five (any subset of five rows of that six-by-six inverse is independent). The triangular R on each predecessor-closed subset preserves this rank. Thus each grade-five pure column vanishing on the source and first four others belongs to one fixed line.

Write words from the seed to the output (e.g. NNHHN means N H² N²1). These actual grade-five combinations have exactly zero polynomial profile:
```
A = −4 NNN −8 NNNN −5 NNNNN + NNNNH,
B = −14 NNN −26 NNNN −2 NNNH −16 NNNNN −NNNHH +3 NNHHN.
```
Both vanish below height three. At a true third row of shift h normalize only for this calculation by its nonzero actual F=(N³1)ᵢ. Along the three-hop prefixes through second heights t,z, their respective path masses have sum 1 and mean second clock 2h/3. Indeed the global grade-four pure [N,[N,H]]N1 vanishes: it vanishes through height two, where E₂ (and hence K₄=R E₂) is detected already at the source, two distinct first donors and the on-second with nonzero true feed. At a second height the actual cubic identity 2Nh²=N²h+HNh gives the mean first clock equal to half the second clock. Substitution into this grade-four commutator at height three gives the stated mean. The mean squared second clock is therefore (t+z)2h/3−tz, valid also when only t appears. Consequently A/F=−4 and B/F=2h(t+z)−3tz−2h−h²−14. The on-third has h=c=3t/2 and nonzero F. Since both columns lie on the same line, equality of the two B/F values forces
```
(3t−2x)(2x−t−4z+4)=0.
```
The first factor is forbidden by the actual distinct pair x≠c, giving x=q+2z−2, with no weight division.

## A rank test and an output test sharing the true off-third feed

Put U=(h²−2h−1)(h−t)(h−z). Build polynomials J₂(h),J₁(h),Q(h) of degrees at most 2,1,1 with the literal polynomial identity
```
L₃ J₂+L₄ J₁=U Q.
```
The five signed minors are taken from the four *conditions*: zero at t and z and both remainder coefficients zero modulo h²−2h−1 (there are five column cofactors). The common polynomial factor (z−t)(t²−2t−1)(z²−2z−1) is removed symbolically; it is nonzero by the actual first two rows. The printed identity itself remains polynomial. No Q(h) or leading fit coefficient is assumed invertible.

Use J₂(h)(L₃(h)−N³1)+J₁(h)(L₄(h)−N⁴1), then subtract its source read times 2d. This is a genuine pure column through grade five. It vanishes through height two, and its two third-row readings are U(h)Q(h)−J₂(h)F. Comparing again with A/F=−4 yields
```
[μ₄(U)Q(c)/λ+J₂(x)−J₂(c)] Fₓ = U(x)Q(x).
```
Here μⱼ(P)=T⁻¹∫₀ᵀ (J−I)ʲ P(y−1)dy and λ=μ₇(1)≠0. The on-third true feed F_c satisfies 1/F_c=μ₄(U)/(λ U(c)): in R₄=bᵀN⁴ the only support not killed by the weight test U is the on-third and possibly the source, whose reading vanishes by the true d test. The true R₄,c F_c=λ.

For R₃=bᵀN³, its actual source read also vanishes by testing d; a possibly dirty height-five site in k=4 cannot enter this row. Only three sites with nonzero N³1 can enter R₃: c,x,a. Their distinctness is already paid. Both late products R₃,c F_c and R₃,x Fₓ are obtained by the true grade-eight moments R₃ Hʲ N³1 for j=0,1,2. Write ν(y,w)=μ₃((h−y)(h−w)L₃), and M=μ₃((h−a)U). The separate scalar test R₃(H−a)U and those two products give, *without dividing by* U(x), U(a) or any unknown R₃ entry,
```
[(c−x)λ M − μ₄(U)ν(x,a)]Fₓ = −λ U(x)ν(c,a).
```
Indeed R₃,c F_c=ν(x,a)/((c−x)(c−a)) and R₃,x Fₓ=ν(c,a)/((x−c)(x−a)). Combining the original equations and cancelling only the proved nonzero Fₓ gives
```
Q(x)[(c−x)λ M−μ₄(U)ν(x,a)]
 + ν(c,a)[μ₄(U)Q(c)+λ(J₂(x)−J₂(c))]=0 .
```
The finite calculation takes place over the *original* K with its [irreducible degree-eight polynomial D](../sdirk-nine-seven-edge-ordinary-rank-two-first-slack-excluded/README.md). The expression has exactly degree four in z after substituting x. The factor z−q−1 divides modulo D, and is exactly the forbidden x=c branch. The remaining cubic has a unit leading coefficient in K. Its degree-24 primitive rational norm is irreducible. Thus the cubic is irreducible in K, each true head field is one copy of this degree-24 field, and its generated z already has that degree. Exact rational Sturm gives 16 real roots; all eight possible q are real. Independent rational interval evaluation identifies one q for each real norm root, and the independent signed-integer Sturm run checks the per-diagonal counts. An additional condition may still exclude a counted head; these are necessary candidates.

## Checks and interface for subsequent tests

`python3 -Bu certify.py` (SymPy 1.14) builds both exact pure word identities, minors, symbolic UQ identity, original quartic, genuine cubic quotient and irreducible norm. It checks [the exact cubic, norm and boxes](candidate-data.json) byte-for-byte (`--emit` regenerates them). `python3 -Bu real.py` independently uses stdlib signed primitive remainders and 72-bit dyadic boxes. `python3 -Bu direct.py` (stdlib) reconstructs the true eight-row prefix in both first-donor orders at 263:q=108,z=209 and 457:q=314,z=102. At each, both leading coefficients and derivatives are units, so Hensel constructs a place of the whole degree-24 field. The direct path solves R₃ by literal cardinal polynomials, recovers both second tap contributions into x from the actual three-hop mean, and reconstructs the on-fourth row as R₃ N=R₄ with a checked unit R₃,a. It verifies the rank of all 62 literal compensated words. The selected computations control reconstruction, not the admissibility of every actual unmarked weight, nor a proof of a full tableau. `python3 -Bu kernel.py` checks the [finite arithmetic source](../../lean/RKCert/ReviewedNative/SDIRK9ZeroBetaCubicHeads.lean); `python3 -Bu stock.py LEAN EMPTY_DIR` tests its public importer.
