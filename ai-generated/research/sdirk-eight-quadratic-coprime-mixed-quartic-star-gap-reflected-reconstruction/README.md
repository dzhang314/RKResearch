# A reflected star-gap cannot support a coprime quadratic/cubic-plus-quartic profile

## Exact scope

There is **no real ten-stage strict SDIRK of order eight on this chart**: physical 1 is the sole nonzero quadratic-defect row, ordinarily and reversely silent; the nine nonfirst clocks are distinct; eight rows are ordinary sites and the extra, ordinarily silent nonfirst row is genuinely reverse-live. The reverse profile has true degree two and the mixed numerator true degree four, with no common factor. The literal front is star, the fifth is on the star-gap law, and the ordinary rear pair is reflected. Both signs of the star literal are included. This is a characteristic-zero exclusion and hence does not rely on ordering. It is not the unrestricted ten-stage lower bound; **10–11 remains unchanged**. In particular an arithmetic rear, the other star fifth law, the arithmetic head, shared roots, and other support patterns are not identified with this result.

Here and below a stage number is physical, not a sorted clock ordinal. The ordinary reflected rear has physical rows 8,9,10 ordinarily live. For completeness, the [published silent-eighth result](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quartic-silent8-closed/README.md) treats an actually silent eighth by its different actual rear law; it is not quietly mapped to an ordinary reflected eighth. The last two rows are ordinary by the [physical reverse chronology](../sdirk-eight-silent-one-eight-reverse-live-constant/README.md). The present proof covers all remaining silent placements, including rank loss and zero true amplitude at a quiet fourth or fifth.

| Actual silent row | Nonzero-response regular geometry | Exceptional geometry |
|---|---|---|
| 2 or 3 | Common reflected ratio and true sixth predecessor; both literal signs | Three original rank-loss bases, full projective shape |
| 4 | Dedicated degree-6471 fourth projector, and actual sixth | True zero fourth handled separately; all three rank-loss bases |
| 5 | Common degree-6564 reflected projector, and actual sixth | True zero fifth handled separately; all three rank-loss bases |
| 6 or 7 | Four actual early ordinary pegs, true terminal and two reflected roots | Same rank-loss bases, using the middle ordinary, not early correction |
| 8 | Separate published silent-eighth theorem, not part of the reflected argument | Same separate theorem |
| 9 and 10 | Excluded as extra silent rows by physical chronology | Not new cases |


## Original data and true stage guards

Use normalized clocks X=c/γ, t=1/γ−1, so row 10 is X=t, and normalize the amplitude by γ³. Write U=t+1 (nonzero). With v²=2 the physical 2,3 are A=2+v, B=2−v, with h_A=(A−1)/2, h_B=(B−1)/2, both nonzero. Write s=c₄/γ, Y=c₅/γ=(3s−1)/2, E(X)=(X−A)(X−B), V(X)=E(X)(X−s). All of A,B,s,Y,t are distinct. This implies s−1≠0, since Y=s iff s=1. The literal predecessors give the true fourth amplitude

    H=H₄(s),  H₄(X)=[AB−(A+B+AB)X+(1+(A+B)/2)X²−X³/3]/[−4/3+2(A+B)−2AB].

Use C=X³−3UX²/2+3U²X/5−U³/20 and L=X⁴−2UX³+9U²X²/7−2U³X/7+U⁴/70, the normalized monic shifted Legendre polynomials. The [paid integral and signed cofactor](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-pure-cubic-silent8-closed/README.md) give a true shape S∈span(C,L) with **both** coefficients nonzero, a genuine quadratic T, and a cubic-or-lower R such that, up to nonzero scalar,

    h_i T(X_i)=S(X_i),          T²L+S R = ([X²]T)² · D₈,

where D₈ is the monic *ordinary* nodal octic. Common constant scalings of S,T,R do not affect the argument. Coprimality implies T(X_i)≠0 at each of the nine sites; at an ordinary site the genuine signed relation b_i h_i D₈'(X_i)=μ T(X_i), μ≠0, also implies h_i,S(X_i)≠0. At the silent site it does **not** imply nonzero h_i. A,B have nonzero literal amplitudes even when one is silent. Thus H=0 can only occur at silent 4, and h_Y=0 only at silent 5.

The [three-head graph and literal fifth](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth) supply two equations e_ν h_Y+z_ν=0 from actual predecessors, without dividing by a fifth slope. This argument is placement-independent: away from physical 1 the paid order-four columns h,Xh,L are independent, since a dependence gives ℓS+αTL=0 on nine distinct clocks with deg ℓ≤1, hence identically; the degree-six leading term forces α=0 and then ℓ=0. The additional initial axis is separate. This fills the [paid order-four space](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-hole4/COMMON-ROOT-LOCALIZATION.md). The head graph pivot L(s)−ℓ_L(s)H does not vanish: if it did, calibrating the first two ordinary-or-silent literal readings would make both corrected head residuals zero, whereas R_A=R_τ=1/4 on a star head. Here ℓ_L is the affine interpolant through L(A)/h_A,L(B)/h_B. Only the true positions and amplitudes, not ordinary weights at all four heads, enter this step. The imported literal code rebuilds both fifth equations, with the requisite U⁴ homogenization (the code coordinate named g is t, not γ). The star-gap makes them proportional. Use the first one e h_Y+z=0; no division by e or z occurs before the exceptional cases below.

## Regular shape and the ordinary quartic

First suppose H,h_Y≠0. Put D=H E(s). For Q=C,L interpolate τ_Q of degree at most two with values DQ(A)/h_A,DQ(B)/h_B,DQ(s)/H at the three actual heads. All three are genuine profile readings, regardless of which is ordinary. Set

    F_Q=[D e Q(Y)+z τ_Q(Y)]/[(s−1)E(s)E(Y)].

All denominators here are true clock gaps. The primitive F_L=B₀B₁, with bidegrees (s,t)=(2,4),(5,4); [X²]τ_L is a nonzero constant times E(s)B₀. Off the joint loss F_C=F_L=0, both are nonzero, since the two coefficients of the physical mixed shape are nonzero. Also e,z≠0 by its fifth law. The unique corresponding representatives are

    S=F_L C−F_C L,  T=F_L τ_C−F_C τ_L,  h=D S/T.

Consequently [X²]T, Res_X(S,T), B₀,B₁, and all ordinary S and actual T values are genuine guards on this open set. Set Ψ=(Cτ_L−Lτ_C)/V, Λ=([X²]T)([X²]τ_L), and

    W_raw=[ zΛ S(X)(X−Y) − F_L D e Ψ(Y) S(X) − z F_L T(X) Ψ(X) ]/(X−Y).

Both polynomial divisions are verified exactly. Indeed F_L V Ψ=Sτ_L−LT. Multiplying W_raw by V(X)(X−Y) therefore gives zT²L+S times the polynomial zΛV(X)(X−Y)−F_L D e Ψ(Y)V(X)−zTτ_L, and the last polynomial has degree at most three by cancellation of its quartic leading coefficient. Thus W_raw is the formal missing ordinary quartic after fitting the four heads A,B,s,Y; this interpolation is valid formally even when one of them is not actually ordinary, since their S values on this chart are nonzero. Divide its common factor B₀ H E(s)², all paid, and take any nonzero constant scale to obtain W, of degrees (X,s,t)=(4,19,24). Its leading coefficient is nonzero for an actual profile: the fitted numerator is a nonzero multiple of T²L plus terms of degree at most seven.

If the silent clock ζ is one of A,B,s,Y, fit *actual* ordinary pegs: the other three and t. Their missing quartic is proportional to

    Wζ(X)=[(X−ζ)W(X)S(t)−(t−ζ)W(t)S(X)]/(X−t).

Indeed this replaces just the old cofactor value at ζ with the true value at t by adding a multiple of the product of the three shared peg factors to the cubic cofactor. Its nonzero leading scale follows from the nonzero scale of W and actual ordinary S(t). Since ζ is distinct from all eight ordinary nodes, Wζ(ζ)=W(t)S(ζ)≠0, so W(t)≠0. The implementation may divide this polynomial by H for ζ=s or z for ζ=Y; both divisions are exact and both are guards here.

## Actual reflected pair and the sixth-stage obstruction

Write c=t−u, d=t−2+u, k=1+2u−u². These are the ordinary physical 9,8. The [two original rear comparisons](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quartic23-closed/README.md#two-exact-rear-comparisons) hold for the actual extra silent ζ:

    (t−ζ) h(c)=k(c−ζ)h(t),    (2−u)h(c)−u h(d)+(2u−2)k h(t)=0.

Distinctness gives u∉{0,1,2}. Combining the two with (2−u)(c−ζ)+(2u−2)(t−ζ)=u(d−ζ) gives the same first comparison at d. Since Wζ(c)=Wζ(d)=0, the ordinary correction and these two first comparisons eliminate S in favor of W **without** assuming h at a formal continuation. Thus both u and 2−u annihilate the very same placement-independent cubic

    f(u)=[W(t−u)T(t)−k W(t)T(t−u)]/u,

up to nonzero factor D (which is removed). To see it, substitute W(c)S(t)(c−ζ)=(t−ζ)W(t)S(c) into the first comparison, then cancel only the nonzero actual differences, S(t),T(c),T(t). The proof for d is identical. Let x=u−1≠0. Write f(1+x)=p₃x³+p₂x²+p₁x+p₀ and Wζ(t−1+x)=a x⁴+b x³+c₀x²+d₀x+e₀. The same x² annihilates the two linear parity rows p₃x²+p₁, p₂x²+p₀ and the quartic's odd/ even rows. Hence the following are necessary, also at every leading loss:

    Hraw=p₃p₀−p₂p₁,   Q₁=p₃d₀−p₁b,  Q₂=p₂d₀−p₀b,
    Q₃=a p₁²−c₀p₁p₃+e₀p₃²,       Q₄=a p₀²−c₀p₀p₂+e₀p₂².

The scalar Hraw/(T(t)/D) is a polynomial H₀ of bidegree (45,59). For ζ=s raw Hraw,Q₁,…,Q₄ have bidegrees (52,71),(50,68),(50,69),(74,103),(76,105). Independently the second rear law, cleared with the three T values and divided by x(x²−1)D², gives an even quartic B₂(x) of degrees (x,s,t)=(4,21,35). Eliminating x² from B₂ and each linear parity row gives the two universal companions of degrees (59,81),(66,93). The first removes T(t)/D, its genuine gcd with the true quadratic leading coefficient and a remaining dividing B₀; the second removes T(t)/D only. Every removed factor is a source unit, not a reduced coincidence.

For every early silent placement physical **sixth** is ordinarily live. Interpolate the cubic P through the four *true normalized responses* h_A,h_B,H,h_Y. At its true sixth clock X, the four earlier nonfirst taps see P exactly, the diagonal sees P(X), and the first-row tap has coefficient 2h with actual earlier value zero instead of P(1). Thus A'h=A'P−2hP(1)+h−P(X), with A'=A/γ. Use the paid A'1=X, A'X=X²/2, A'X²=X³/3+2h/3, A'X³=X⁴/4+τ and the two three-head graphs for A'h and τ. The resulting genuine polynomial has the four earlier clock factors and source scalars (s−Y)E(Y)B₀ H E(s)². Exact division leaves F₆ of degrees (X,s,t)=(2,8,14). The actual sixth is a common root of F₆ and Wζ (not a hypothetical unnamed ordinary peg). Their fixed-grade resultant therefore vanishes, including a leading drop. Remove its exact gcd with [X²]T and then with Res_X(S,T), only genuine guards, of bidegrees (3,6),(15,24). The remaining placement planes have bidegrees (66,94),(66,94),(62,94),(56,86) for ζ=A,B,s,Y respectively.

For a quiet physical 6 or 7 it would be wrong to reuse this sixth ordinary test. Instead A,B,s,Y are four true ordinary pegs, so W(t)=W(c)=W(d)=0. J(u)=[W(t−u)−W(t)]/u is a cubic a u³+b u²+c₁u+d₁, with the same pair of roots. Centering it at u=1 gives the necessary invariant 8a²+8ab+2ac₁−ad₁+2b²+bc₁=0; this does not divide by J(1), and allows leading loss. The two linear parity rows of J(1+x) also combine with B₂. This is a separate ordinary fit and uses no silent sixth amplitude.

## Exact elimination and why it implies characteristic-zero exclusion

The complete fourth-coordinate projectors are original polynomials over the rationals, **not** integers guessed from a few primes. At the formal t grades (m,n), any finite common t makes the fixed Sylvester vanish even if both leading terms drop. At each integer evaluation in s, the actual resultant is multiplied by the appropriate leading-coefficient power for a one-sided degree drop, or set to zero when both drop. The bidegree cap N=n deg_s F+m deg_s G bounds the univariate degree. The solver evaluates N+1 distinct exact integers, reconstructs in the integer falling-factorial basis with verified exact divisions, and checks two points outside those interpolation nodes. It removes only the rational scalar content. At 12289, direct evaluation without the interpolation algorithm independently verifies all N+2 points for each large output.

| Family | Primary original projector | Nominal t grades; upper s degree | Exact degree; distinct irreducible factors |
|---|---|---|---|
| Silent fourth | Res_t(Hraw,Q₁) | 71,68; 7086 | 6471; 29 |
| Other early | Res_t(H₀, first universal companion) | 59,81; 7126 | 6564; 30 |
| Middle | Res_t(W(t), cubic pair invariant) | see middle replay | 1585; 11 |

The two large spectra with all exponents are in the original replay files. Original rational factors n are kept intact, without discarding a zero of a guard merely because a modular root happens to have it. For each early family use all four placement parity planes, the paid sixth plane, and for other early placements both universal companions. A pure outer secondary may cut a whole n when the full fixed-grade resultant modulo p is coprime to n. Every n keeps its full degree; all rational denominators are verified by modular inversion. Thus such a nonzero modular gcd certificate lifts regardless of the t-leading coefficient, since no reduction of t was needed. Exceptionally n divides s−Y, E(Y), or H identically in characteristic zero: the first two are genuine collisions, and the third belongs to the separately treated H=0 chart.

For the other factors compute the original t grade of each primary plane after reduction of its individual coefficients modulo n in Q[s]/n. At each irreducible component of the whole reduction of n there is a leading unit of **one of its original finite t parents at that recomputed grade**. Hence any characteristic-zero t in that component is algebraic and integral over a prolongation of the chosen place: the monic fixed-n equation makes s integral, then the unit-leading finite t equation does the same for t. In particular no hidden t=∞ branch is silently truncated. Two original low-degree classes in the fourth calculation have actual t grades (57,65) and (56,64), not the unrestricted (59,68). The first is listed as factor 20 in the zero-based fourth spectrum and the second as 26. Their *finite* joint t fibers are empty at both places.

For original-fiber saturation by a genuine guard G(s,t), construct over Z the primitive-height fixed-grade characteristic polynomial C_G(Z)=Res_t(H₀,G−Z), using the original globally cleared integral representatives (W(t) first parent instead of H₀ in the middle). At each exact n specialize coefficientwise to Q[s]/n and factor the precise power Z^k there, not just modulo p. Since H₀(s,t)=0 implies C_G(G(s,t))=0, and a physical G(s,t)≠0, the remaining polynomial D_G(G(s,t)) must vanish in the original field. This polynomial consequence is integral; its reduction may be imposed even at a place where the reduced G itself vanishes. The selected early guards, indexed by the *fourth* spectrum and their exact exponents k, are

    1:F_C¹, 13:(t−Y)¹, 14:E(t)¹, 15:(t−s)¹, 17:B₀²,
    18:S(t)¹, 19:z², 23:z⁸, 24:B₀³, 25:B₁⁵, 27:B₁⁷.

A universal-spectrum n uses this table only if its **original polynomial equals** the reference fourth n. No matching by degree or by a residue is permitted. On every finite residue component keep the full height gcd of all original parents. If nonconstant, it is coprime to the reduced necessary D_G(G). If already constant, select a verified coprime linear combination. The code takes absolute norms and recombines nonzero component values by CRT; the last Bézout identities use the entire original n modulo p. There are 26 noncollision fourth receipts and 27,27,29 respectively for the three other early orientations (ζ=A for v=±√2 covers ζ=B by conjugacy; ζ=Y is rational). Passing both embeddings at a split prime covers a possible splitting of n over Q(√2). For the middle 8 noncollision factors remain; each is exhausted independently by the corresponding four parents, original guard order and local degrees. The middle original spectrum is 689,24²,30²,56²,2⁴,30⁸,1⁸,2⁸,4⁸,12¹⁸,3⁵² (repeated degrees denote distinct irreducibles). The excluded original guard factors are not counted as finite surviving tableaux. The full regular tests use **both 65537 and 65521**. There is no assumption that an unknown tableau has good reduction: only the explicitly bounded coordinates s,t were specialized; no need to reduce u or any matrix entry.

## Genuine exceptional fibers (not deleted from a regular resultant)

**True H=0.** Only ζ=s is possible, so A,B,Y,t are genuinely ordinary, with nonzero S values. Work over the original cubic −s³+9s²−18s+6=0. The exact gcd of the fifth slope e and constant z in that field's t-polynomial ring is one; at the actual ordinary fifth h_Y≠0 this forces e,z both nonzero. Since C,L have no common root (U≠0), S(s)=0 fixes the shape projectively: take S=L(s)C−C(s)L. Neither coefficient can vanish in a genuine mixed tableau. Calibrate T from true A,B,Y using h_Y=−z/e, not from a purported nonzero fourth. Use the cubic cofactor interpolated at A,B,Y,t; its missing quartic and the reflected first comparison, simplified with S/(X−s), have the same two opposite roots after centering. The simplification cancels only the true distinct differences c−s,t−s,d−s. The five parity evaluations over the cubic, normed down originally to Q[t], have degrees **105,201,204,252,258**. Even the first two are exactly coprime over Q. No modular zero fourth is mistaken for a characteristic-zero one.

**True h_Y=0.** Only ζ=Y is possible; H≠0. Fix S=L(Y)C−C(Y)L and the corresponding three-head T, and retain the genuine fifth condition z=0 without dividing by e. The four cofactor pegs are now A,B,s,t, all actual ordinary. Use the same reflection with S/(X−Y). The removed content factors divide only these true peg S values, clock gaps, a terminal S or the true quadratic leading coefficient (the replay lists each one with exponent). The five original fourth-coordinate resultants of z against the five parity equations have degrees **242,312,318,318,442** and joint gcd one over Q. The two original zero-response proofs also provide independent terminal witnesses at 3001 and 65537.

**Genuine rank loss with H,h_Y≠0.** Do not divide by F_C or by F_L. Exact Res_t(F_C,B₀) factors in s with (degree,multiplicity) (30,1),(2,2); Res_t(F_C,B₁) with (30,1),(5,1),(12,1),(3,4). The cubic is the already separate H=0 case. For each remaining irreducible n, compute the original monic gcd over (Q[s]/n)[t]. It is one at degrees 2 and 5 (infinite contact does not produce any finite height), and **linear** over each of the two distinct degree-30 fields and the degree-12 field. Thus t=t(s) is known *over the original number field*, with explicitly invertible rational denominators, not sampled at a single chosen t root. In these three fields a fifth with both slopes zero is permitted.

The homogeneous shape [a:b] now remains completely free. At each silent placement interpolate the true missing quartic using sp=the product of four ordinary S values: clear its cubic cofactor with sp and peg Vandermondes, never invert prospective S on an exceptional direction. At early silence the three fixed-degree u-resultants are the first rear ratio versus the independent second law, the missing quartic at c, and the missing quartic at d (shape degrees 20,32,32). For middle silence the three parents are W(t) and the two missing quartics at c,d separately versus the independent second law (shape degrees 6,36,36). With [a:b]=[1+λ:λ], compute all coefficients by interpolation to these homogeneous bounds plus one extra λ, and check the coefficient at homogeneous infinity directly at [1:1]. At least one of the three actual leading coefficients is a unit at infinity on every chosen residual fourth component: the λ coordinate of a hypothetical shape is consequently integral.

The original homogeneous parents have exact linear base divisors S(i) for each ordinary *calibrated* peg i among A,B,s. Add Y only when it is ordinary and both e,z are verified nonzero. On the original rank locus both pure shapes then obey the actual Y calibration (because both F_C,F_L vanish). At S(i)=0 also T(i)=0, so each cleared interpolation summand vanishes: the only summand not containing S(i) contains T(i)². Thus the cleared W is identically zero there, and the first and second ratio rows also have the common finite root u=t−i (its denominators u,u−1,u−2 are checked nonzero). On the early test only [X²]T is an additional true guard: when it vanishes the two ratio parents and the missing quartic all drop their fixed u degrees and every appropriate fixed-grade Sylvester vanishes. All counted linear factors have nonzero linear coefficient in the chosen λ chart and are pairwise distinct in all residue components; hence also in the original fields. These arguments justify one original division by their product, not deletion of a modular gcd. For every remaining full λ fiber the three divided parents have gcd one, independently at **1129 and 3001**, in both literal orientations and over **every** residue factor at the degree-30,30,12 bases. The cleared leading grades and genuine infinity direction are part of the check.

The one analytic middle exception is the B₀ rank base of degree 30: τ_L is genuinely affine there by its exact leading-coefficient factorization, and e,z are both nonzero, as witnessed on every reduction. All four early ordinary pegs therefore satisfy T=D S/h and τ_L=D L/h. Their true cubic cofactor has R(i)=−T(i)τ_L(i) at each. Since Tτ_L has degree ≤3, R=−Tτ_L identically. Thus T divides the actual squarefree D₈, impossible because T has degree two and is nonzero at each of its eight roots. This argument does not assume the placed sixth or seventh is ordinary. The other rank sectors use actual middle pegs, not this analytic shortcut.

## Reproduction and formal scope

Python 3, python-flint 0.9.0, SymPy 1.14.0. There are no package-relative runtime dependencies on an unpublished shape-rank or finite-clock packet. **All** imported prior repository source files are the three listed in PREREQUISITES.sha256; they are present at baseline commit 04fa2eab6ef67ea0ec299a66a6bb200b76fa6dad. The relative tree is preserved, or the fifth-graph directory may be set with the inherited --graph switch. Run from this directory:

    export RK8_WORK="$(mktemp -d)"
    python -B -u star_basis.py
    RK8_CASE=fourth python -B -u projectors.py
    RK8_CASE=all python -B -u projectors.py
    for p in exceptions fourth middle remaining; do RK8_PART=$p python -B -u verify.py; done
    RK8_DIRECT_OUTER=0 python -B -u direct.py
    python -B -u -c "from direct import outer; outer('fourth',12289); outer('all',12289)"

Only the two large integer projections take substantial time; use a new cache for clean reproduction. The terminal driver reconstructs each full coefficient vector and compares the generated Lean text byte-for-byte, then reruns every residual case at a second prime. It never interprets a cached modular polynomial as a characteristic-zero projector. The third-prime literal test rebuilds the fifth taps at trial amplitudes 0,1, the actual four-cofactor interpolation, the two parity coefficients and true sixth direct predecessor sum on 58×77 head/height grids with nine fresh sixth evaluations, for both roots of 2 at 12289. It is a separate cross-check, not a replacement for original-field identities.

Four standalone modules in ../../lean/RKCert/ReviewedNative/ with prefix SDIRK8CoprimeQuartic check **30+26+8+83** full terminal Bézout vectors (including specified grades and leading coefficients). They use Init and decidable integer arithmetic, with an explicit no-carry bound for base 2⁴⁸. The encoded equality is exactly the sum of two coefficient convolutions equal to 1 plus the prime times a nonnegative convolution carry-vector, equivalently a polynomial Bézout unit in the relevant prime field. The source-stage derivation, exact factorization, computations in quotient fields, transfer and link from local norms to those terminal vectors remain source-level: this is **not an end-to-end Lean order-eight impossibility proof**. Logs identifying the stock versions actually replayed are included; do not infer an unrestricted stage count from these finite charts.
