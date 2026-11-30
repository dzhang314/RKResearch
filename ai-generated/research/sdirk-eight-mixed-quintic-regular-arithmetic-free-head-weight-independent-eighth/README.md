# The free arithmetic head has finitely many clocks and a noncubic physical sixth

Consider a characteristic-zero strict ten-stage SDIRK tableau of order at least eight with a single nonzero quadratic defect at the ordinarily and reversely silent first stage, nine distinct later clocks, eight ordinary nonzero weights, and an additionally ordinary-silent but actually reverse-live **physical eighth**. Let the nine-site reverse denominator be genuinely quadratic and the numerator genuinely quintic of mixed form `(X−ρ)L₄+ηL₃` up to scale, `η≠0`. On the **literal arithmetic opening**, the following are necessary for every case left after the [cubic-fifth exclusion](../sdirk-eight-mixed-quintic-arithmetic-cubic-rectified-weight-independent-eighth/README.md), the [actual zero-cross exclusion](../sdirk-eight-mixed-quintic-arithmetic-cross-zero-weight-independent-eighth/README.md), and the [exceptional-fourth exclusion](../sdirk-eight-mixed-quintic-regular-arithmetic-exceptional-fourth-weight-independent-eighth/README.md):

* For each labelled head orientation and terminal gap there are at most **16,736** pairs `(γ,c₄/γ)` and **33,472** triples `(γ,c₄/γ,c₅/γ)`. The bound is on clocks, **not** tableaux. Over the reals both roots of the prospective fifth-clock quadratic are real, distinct, and nonzero, but neither is asserted to yield a tableau.
* Both actual fifth amplitude slopes survive individually; both fourth-stage calibration residuals survive. The unique cubic interpolant through the actual amplitudes at physical stages 2–5 has nonzero cubic coefficient.
* The actual sixth amplitude **cannot lie on that interpolant**, including at an actual sixth hole shared by the two shape polynomials. Equivalently, the five-predecessor coefficient matrix used at physical seventh is invertible. This gives uniqueness of those five taps given the requisite clocks and amplitudes, not existence or full tableau uniqueness.

No equal original terminal weights, coprimality of the two shape polynomials, or positivity of the weights is assumed. This is not an exclusion of the full remaining real arithmetic opening. The unrestricted strict SDIRK8 interval remains **10–11**.

## Two original, derivative-free clock curves

Normalize by the nonzero diagonal γ and put `A=2+2v, B=3+4v, 2v²=1`, `s=c₄/γ, y=c₅/γ`. Set E(X)=(X−A)(X−B), E₃(X)=E(X)(X−s), and let H be the [actual cubic through the first three heads](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth). The nonzero [fourth](../sdirk-eight-quadratic-mixed-quintic-marked-fourth-weight-independent-eighth/README.md) and [fifth](../sdirk-eight-mixed-quintic-fifth-hole-weight-independent-eighth/README.md) are physical; the sixth and seventh need not be nonholes. Write L(X)=L₄(γX), l for the affine interpolant of L/h at A,B, and let `d=[(L−Hl)/E](s)≠0`. The same graph supplies the two true fourth calibration residuals Rₐ,Rₜ, affine readings lₐ,lₜ, and the five true fifth polynomials

    Eₐ τ+Pₐ = Eₜ τ+Pₜ = 0,    Q₅(s,y)=0,    J τ+rs=0,
    τ=(h₅−H(y))/E₃(y),       rs=κ(s+y−6−4v),
    κ=729/56−129v/7.

Here `J≠0`, `τ≠0` on the remaining branch. For the two real labels of `v`, the irreducible terminal cubic `u³−4u²−u+2` has three real roots. The coefficient field K=Q(v,u) is of degree six: each minimal polynomial is irreducible and degrees two and three are coprime. The [weight-correct rear law](../sdirk-eight-silent-eighth-entire-arithmetic-closed/TERMINAL-WEIGHT-ERRATUM.md#what-the-actual-reads-give) is `x=1−γ, c=x−γu, k=1+2u−u², 2h(c)=kh(x)`; both terminal amplitudes, and both shape polynomials there, are nonzero.

Use the three shape columns XL₄,−L₄,L₃ at the physical clocks (in this paragraph X is not normalized). For each column S, interpolate F quadratically on the first three physical pegs `a=γA,b=γB,q=γs` with F(i)=ΔS(i)/hᵢ, `Δ=γ²(B−A)(s−A)(s−B)H(s)≠0`. At the actual shape F=ΔT. For the true finite `z=F(x)/S(x)` the first two rows W₀,W₁ are F(x)−zS(x) and kF(c)−2zS(c). The [undifferentiated monic ordinary cofactor](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-tail-loss/README.md#actual-rank-two-tail-loss-and-signed-cofactor) has form `D₈=λT²L₄+S R₃`, λ≠0, deg R₃≤3. W₂ is its five-peg cubic interpolation condition at a,b,q,c,x. As at the [original fifth](../sdirk-eight-silent-eighth-arithmetic-original-fifth-bound/README.md), W₄ at physical fifth `γy` is `(JH(y)−E₃(y)rs)F(γy)−JΔS(γy)`. At a,b,q,x let ℛ interpolate −V F²L₄/S with V their Vandermonde, using the three actual F/S=Δ/hᵢ readings and `z F(x)` in the terminal column to keep ℛ linear in shape. The genuine fifth cofactor row W₅ is

    V Δ J F(γy)L₄(γy) + (JH(y)−E₃(y)rs) ℛ(γy).

It vanishes for the physical shape by the ordinary cofactor, the actual fifth amplitude, and the nonzero shape values at the fifth. **No differentiated W₃ is formed.** These five rows annihilate the same nonzero homogeneous shape, including on row-rank drops. Every three-row minor used below necessarily vanishes.

Start with h=det(W₀,W₁,W₂) after dividing the nonzero clock factors explicitly in `parents.py`. For minors i=`014,045`, take the fixed `Res_z(h,mᵢ)` and then `Res_y(Q₅,…)`. Common finite z or y forces the appropriate Sylvester determinant to vanish even when its specialized leading coefficient drops. The original quotient/dividend multiplications check all pad exponents; the pad list consists only of powers of γ, true distinct physical clock gaps, H(s), and d. Up to this point the curves have `(γ,s)` degrees **(140,50), (176,80)**. They contain respectively the third and fourth powers of the original monic

    C(s)=(s−2+2v)[s²−(6+8v)s+237/17+380v/17].

These are exact divisions in K[γ,s] with the product verified. Their physical use is licensed by the [separate exact exclusion of C(s)=0](../sdirk-eight-mixed-quintic-regular-arithmetic-exceptional-fourth-weight-independent-eighth/README.md); neither is canceled because of a modular gcd. The final pair has bidegrees (140,41) and (176,68). To work at U=1/γ, reverse each γ polynomial at its stated grade. At (p,v,u)=(1783,79,191) and (114689,55626,13970), all four coordinate grades remain full. The two sections U=2 and s=2 specified in the replay (a different integer is selected if necessary) have their full complementary grades and complete univariate Bézout certificates. Consequently the original curves have no common component: any positive-s-degree common factor would give a common root on the first full-grade section and a U-only common factor would survive the second. Full coordinate degrees prevent a characteristic-zero factor from reducing to a constant after primitive normalization at these places. Equivalently consider the two alternate-variable fixed resultants; a degree-preserving coprime section certifies each is a nonzero polynomial in the other coordinate. Bihomogeneous Bézout on P¹×P¹ gives at most `140·68+176·41=16,736` affine pairs per embedding, since the separate homogenizations add neither whole infinity divisor. This does not presume every intersection is transverse or physical.

## Ten actual losses are excluded

Write Q₅=q₂ y²+q₁ y+q₀ in the original K[γ,s]. The ten rows below are polynomials in γ,s whose vanishing would be necessary for the indicated loss. No upper bound comes from the previously used terminal-derivative curve. For the cubic and sixth rows only, divide the original fifth resultant by C(s) or C(s)², respectively and verify multiplication back.

| Lost physical datum | Original curve used | (γ,s) | U-degree of the primary height |
|---|---|---:|---:|
| Constant, linear, quadratic fifth coefficient | q₀, q₁, q₂ separately | (4,2), (4,2), (4,1) | 444, 444, 301 |
| Simple prospective fifth root | q₁²−4q₀q₂ | (8,4) | 888 |
| First fifth comparison slope | Resᵧ(Eₐ,Pₐ) | (8,4) | 879 |
| Second fifth comparison slope | Resᵧ(Eₜ,Pₜ) | (8,4) | 888 |
| Genuinely cubic four-head amplitude interpolant | Resᵧ(Q₅,a₃)/C(s) | (4,3) | 578 |
| Fourth calibration Rₐ or Rₜ | Rₐ or Rₜ separately | (0,2) | 280, 280 |
| Physical sixth contact or its amplitude pivot | Resᵧ(Q₅,Ξ)/C(s)² | (16,7) | 1,627 |

For either slope loss the true fifth equation forces the companion P to vanish, so that the displayed fixed linear/linear resultant is necessary even for simultaneous leading losses. If Q₅'s discriminant were zero or a coefficient vanished, the corresponding listed polynomial itself would vanish. Their exclusions imply a genuine simple quadratic with both roots nonzero and nonopposite; a real physical fifth is one root, hence both candidate roots are real.

Here `Hq(X)=J H(X)−rs E₃(X)=∑aⱼXʲ` satisfies Hq=J h at the four physical heads. Let `M=J Rₐ−a₃Rₜ`. At normalized clock X with true amplitude h, the paid grade-four flag expresses A′h and τ₄ as `lₐh+(Rₐ/d)(L−lh)` and `lₜh+(Rₜ/d)(L−lh)`. On the four strict nonfirst predecessors of the sixth, the moments of powers 0–3 are

    X−1−2h,    X²/2−X−2h,    X³/3−X²−4h/3,
    X⁴/4−X³+(lₜ(X)−2)h+(Rₜ/d)(L(X)−l(X)h).

Multiply those moments by a₀,…,a₃ and use their actual amplitudes Hq/J to read the strict amplitude moment. This gives the actual sixth equation `a(X)+b(X)h=0`, where

    B₀=a₀(X−1)+a₁(X²/2−X)+a₂(X³/3−X²)+a₃(X⁴/4−X³),
    B₁=J(1−lₐ)−2a₀−2a₁−4a₂/3+a₃(lₜ−2),
    a=M L−d B₀,                       b=−M l−d B₁.

The same identities hold at physical 2–5 by setting unavailable predecessors to zero. Thus `Ja+b Hq` vanishes at these four distinct sites and has degree at most four. It equals `Ξ E₃(X)(X−y)` where the actual leading coefficient is

    Ξ=J(Mγ⁴−d a₃/4)+a₃[−M·slope(l)+dJ·slope(lₐ)−d a₃·slope(lₜ)].

The listed height excludes Ξ=0, not just a particular trial sixth. At physical sixth this gives `b(X)(Hq(X)−Jh)=Ξ E₃(X)(X−y)≠0`. This uses its actual amplitude without any S/T division at that site. Subtracting the cubic Hq/J from the h column of the matrix `1,X,X²,X³,h` on physical 2–6 leaves zero at the first four and a nonzero residual at the fifth. Its nonzero four-site Vandermonde proves the stated physical seventh uniqueness.

## Local degree proof and reproducibility

For a necessary loss curve P let A,B be the two paid clock curves in U,s. The common finite s would force `Res_s(P,A)=Res_s(P,B)=0`, at the fixed original grades. The nominal upper degree of the first determinant is `deg_U(P)·41+140·deg_s(P)`. For q₂, slope A, cubic, and sixth the deficits from the nominal bound are 3,9,6,9; for the other six the bound is attained. For each deficit k the replay computes the original determinant at γ=0 modulo γ^(k+1) over **K**, as follows. Reverse the input U-polynomials back at their original grade. Change the homogeneous fourth clock by s=j+1/Z, choosing a constant j such that the transformed leading coefficient of P is a unit in K[γ]/γ^(k+1). Make P monic there. The determinant of multiplication by the transformed A on the free rank-degₛ(P) monic algebra, times the correct power of the leading unit and the projective sign, is the fixed binary resultant. The first k Taylor coefficients vanish exactly and the coefficient at γᵏ is a nonzero original field element. Its two residue images match the first determinant's leading U coefficient independently. A reciprocal finite/infinite limit is not dropped on the evidence of a prime alone. For k=0 the direct height reaches the nominal bound at both places, so there is no unseen higher original term.

On every row the full primary U-grade remains a unit at each selected prime. Each pair of reduced finite U heights has gcd one; the compared second polynomial in the Bézout certificate is its remainder modulo the first, never an inversion of a putative tableau parameter. All rational coefficient denominators used in reduction are checked units. Therefore the two characteristic-zero heights cannot have a common finite U: a root of the full-grade primary is integral at an extension of the selected place, and its reduction would give a prohibited common root. Alternatively the complete-primary-grade fixed further resultant is nonzero. No s, y, tableau, or true nonzero guard is reduced as a shortcut. One embedding of the irreducible coefficient field K suffices for the argument at each place; the real conclusions apply to all six labelled embeddings.

Run `python -Bu certify.py` then `python -Bu direct.py` with python-flint 0.9.0; no cache or network is used. The first replay rebuilds W₀,W₁,W₂,W₄,W₅ and the full primary and comparison planes. The direct replay independently reconstructs their reduced coefficients at 1783 from 23 fourth clocks, 25 diagonal samples for each, and nine three-predecessor fifth-clock tap experiments including h=0 and 1. It additionally reads the actual four predecessor moments at seven trial sixth clocks for each sample, checks all four power moments, and fits the leading quartic residual. These reconstructions have holdouts; all 12 first-place Bézout receipts agree coefficientwise with the exact proof. Run `python stock.py LEAN EMPTY_DIRECTORY` for the [module-first Lean source](../../lean/RKCert/ReviewedNative/SDIRK8GenuineMixedQuinticArithmeticFreeHead.lean). It and a distinct importing consumer check all 12 first-place arithmetic gates on stock Lean 4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1. They certify full carry-free integer identities, not every RK-to-polynomial implication. The digit test sets the top bit of a 40-bit lane precisely when its input reaches the given bound: the first bit-mask assertion keeps the highest bit of each input lane clear, making the second addition carry-free. The packed convolution coefficients and their p-scaled quotients are likewise strictly below the radix.
