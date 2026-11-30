# The five-active physical suffix is impossible

Over a characteristic-zero field, a strict ten-stage SDIRK tableau of order at least eight cannot have all of the following: its sole nonzero quadratic stage defect is the ordinarily silent first; its cubic defect is individually undetected (`bᵢhᵢ=0`); its five nonzero ordinary weights are precisely at physical stages 6,7,8,9,10 on five distinct ordinary clock sites. **No assumption about matching a silent clock with an ordinary clock is necessary.** This excludes both opening laws, both reverse-terminal laws and both embeddings of the head field. No equality between any original output weights is used. Other support and defect charts are separate; this is not a new unrestricted real stage bound.

## Genuine polynomials before any projection

Put `g=γ≠0, 2v²=1`. The normalized silent clocks are `A=2+2v`, `B=2−2v` (star) or `3+4v` (arithmetic), `s=c₄/g, y=c₅/g`. The [four-silent theorem](../sdirk-eight-undetected-last-five-four-distinct-silent-amplitudes/README.md) supplies four pairwise distinct silent sites with **individual** nonzero amplitudes `hA,hB,H(s),h₅`. Here H denotes the genuine cubic fixed by the first three physical rows. The terminal ordinary sites in physical units are `t₈=x−d,t₉=x−w,t₁₀=x`, `x=1−g`; `d=2g−w` (star) or `2w` (arithmetic). The last two remaining ordinary sites are distinct and distinct from all three t’s.

Use the [ordinary Hankel recurrence](../sdirk-eight-undetected-last-five-at-most-one-silent-ordinary-match/README.md#seven-masks-and-the-original-physical-finite-projection). Write `I(Xʲ)=1/(j+1), mⱼ=I(Xʲ∏(X−tᵢ))` for j=0,…,4. With `D=m₀m₂−m₁², n₁=m₁m₂−m₀m₃, n₀=m₁m₃−m₂²` put

    U(X)=n₀+n₁X+D X²,             Hord=Dm₄+n₁m₃+n₀m₂=0.

The two unmasked ordinary stages have nonzero masked masses, so D is their product times their squared gap, and D≠0. Thus U is D times their monic nodal quadratic. No choice of which site is sixth is needed.

The [true scalar moment](../sdirk-eight-undetected-last-five-universal-quadratic-fourth/README.md#one-true-scalar-moment-valid-also-at-shared-terminal-sites) gives one common nonzero μ in the four equations `U(ge)=μ h_e Λ(∏_{f≠e}(X−gf))` for e=A,B,s,y, with `Λ(P)=∑ᵢ κᵢ bᵢ U(tᵢ)P(tᵢ)` on the three terminal sites, up to an immaterial common nonzero scaling. This uses the individual cubic amplitudes and reverse weights. In particular this is still the *unpooled* ordinary summand when a silent and an ordinary clock agree. The third reverse read, including its possibly zero coefficient κ₈, is the actual one described in that proof. Define

    P_E=Λ((X−gE)(X−gs)),   Q_E=Λ(X(X−gE)(X−gs)),    E=A,B,
    L₀=Λ((X−gA)(X−gB)),   L₁=Λ(X(X−gA)(X−gB)),
    α=U(gA)/hA,   β=U(gB)/hB,   l=L₁−gsL₀.

Let q(s) denote the necessary [degree-at-most-two fourth polynomial](../sdirk-eight-undetected-last-five-universal-quadratic-fourth/README.md#the-fixed-quartic-determinant-and-exact-head-factors), the determinant of the three rows `(Q_B,−P_B,α),(Q_A,−P_A,β),(H(s)L₁,−H(s)L₀,U(gs))` after division by the two distinct-head factors and the paid normalization below. The A/B and A/s moments also give two affine equations `B₀+B₁y=C₀+C₁y=0`, with the following numerators:

    B₀+B₁y = βQ_B−αQ_A+g(αP_A−βP_B)y,
    C₀+C₁y = [U(gs)Q_B−αH(s)L₁+g(αH(s)L₀−U(gs)P_B)y]/(s−A).

In the implementation both rows are divided once more by the common terminal gap `w(g−w)(2g−w)` (star) or `w²` (arithmetic). The y and A moments give a third true equation `R₀+ρR₁=0`, where the actual fifth amplitude, not a fitted ordinary value, is `h₅=H(y)+ρ(y−A)(y−B)(y−s)`, and

    R₀=[U(gy)(Q_B−gyP_B)−αH(y)l]/(y−A),     R₁=−αl(y−B)(y−s).

The [chronological fifth rows](../sdirk-eight-undetected-last-five-no-initial-ordinary-clock-match/README.md#original-fourthfifthsixth-equations-before-specialization) give `P_A⁵+ρE=P_τ⁵+ρG=0`, using exactly the same ρ. Fourth calibration uses the nonzero d₄(s): if it vanished the two genuine, coprime fourth numerators would both vanish. Thus the polynomials `Q₅=(P_A⁵G−P_τ⁵E)/d₄(s)` and `Y=E R₀−P_A⁵R₁` vanish at the true s,y. Their original (s,y) grades are (2,2) and (4,3). In particular the zero fifth slope, zero numerator, fourth at a cubic anchor, and points where the A/B pair loses rank are not removed.

For clarity, all scalar divisions in this construction are accounted for. Individual hA,hB and g are nonzero. The silent-head factors used are s−A, s−B and y−A (and in defining ρ, y−B and y−s). All are nonzero by the [physical four-site proof](../sdirk-eight-undetected-last-five-four-distinct-silent-amplitudes/README.md). The terminal Vandermonde has only the three nonzero gaps w,d,w−d. The true ninth factor gives `k=g²+2gw−w²≠0`. The arithmetic third tap gives `J=−2g³+g²w+4gw²−w³≠0`: writing u=w/g, a zero forces u=2/3 by the undivided middle equation, whereas J/g³ evaluates to 4/27 there. In the three integral-cardinal numerators of Λ the polynomial common content is precisely 1 (star) or w (arithmetic). The scalar removed from the fourth determinant after (s−A)(s−B) is `gk w²(g−w)²(2g−w)²` (star) or `−gkJ w⁴` (arithmetic). All polynomial divisions take place in Q(v)[g,w,s,y], before reduction. In particular they are not an instruction to discard a scalar root because it reduces to a guard.

## Three necessary outer polynomials

Tilt by `T=g+3w`. After substituting g=T−3w in Hord its w-grade is nine with constant nonzero leading coefficient. Normalize it to a monic polynomial M(T,w). In its coefficient quotient by M form the following three companion polynomials, each the *fixed-grade* y-resultant of an affine row and a genuine fifth law:

| law | affine row | y-grade | s-grade after substitution |
|:---|:---|---:|---:|
| Q₅ | B | 2 | 4 |
| Y | B | 3 | 7 |
| Q₅ | C | 2 | 6 |

Explicitly for `P=∑pⱼyʲ` and the row `a+b y` the companion is `∑pⱼ(−a)ʲ bⁿ⁻ʲ`, n the fixed y-grade. This necessary scalar also vanishes when the entire affine row is zero. Form each corresponding fixed s-Sylvester against q(s) of grade two; reduce modulo M, obtaining f, f₂, f₃. Finally put `F=Res_w(M,f), G₂=Res_w(M,f₂), G₃=Res_w(M,f₃)`. All vanish at the true T: there is a common finite y, a common finite s and then a common finite w, whether or not the leading coefficient of a specialized s or y row vanishes. For the final norm M is monic so dropping the degree of an inner representative cannot remove a factor. The observed degrees at both proof places are (1008,1896,1260) for a rear star and (1224,2283,1530) for a rear arithmetic. Only F will need a proved original top degree; there is no assumption that the latter two degrees survive in characteristic zero.

### Original saturation at either rear law

With z an independent indeterminate consider `N_z(T)=Res_w(M,n₀+z n₁+z²D)` and its monic coefficient content C(T) in z. The z-degree is ≤18; evaluation at all 19 distinct rationals 0,…,18 gives exactly the coefficient gcd by Vandermonde inversion. `rankone.py:r1` computes over Q that C has degree 18, is squarefree, and is coprime to the resultant of M with **the entire** omitted geometry product `gk w d(w−d) J₀ cΛ`, where J₀=1 on a star and J otherwise, cΛ is the Λ content above. The latter norm has degree 51 or 87. Thus near a root of C *every* branch of M has unit denominators from these normalizations, not just branches conjectured to be physical.

Fix a point T₀ over an algebraic closure; use the (T−T₀)-valuation and the Gauss extension with z of independent residue. All nine roots W of M, counted with multiplicity, are integral. The valuation of n₀(W)+z n₁(W)+z²D(W) is precisely the minimum of the three valuations, since the residue of z is transcendental. Norms multiply; taking the minimum coefficient valuation on the left gives

    ord(C)=∑_W min(ord n₀(W),ord n₁(W),ord D(W)).

At T₀ in the support of C let this minimum on W be t_W. Treat the three coefficients of U as formal inputs before the listed unit normalizations. Λ and α,β are linear in them. The numerator coefficients of q are homogeneous cubic, those of the B row homogeneous quadratic. Q₅ is independent of U. Consequently the primary s-companion coefficients have homogeneous grade four in U. The original fixed (2,4) Sylvester has grade `4·3+2·4=20` in these inputs. The s-only factors s−A,s−B are monic over the local coefficient ring and stripping them coefficientwise preserves this divisibility. Reduction modulo the monic M agrees with evaluation on W. Hence `ord f(W)≥20t_W` and the original norm is divisible in Q(v)[T] by C²⁰.

There is also **strict additional order for a physical point** above T₀. Select a root branch through its actual w (the reduction of the monic splitting product contains every specialization root). There D is nonzero at the point, so t_W=0, whereas the true projection gives f(T₀,w)=0, i.e. positive valuation on that branch. All other branches pay at least their assigned share, so the original polynomial F/C²⁰ still vanishes at a true T even when another w above the very same T is a rank-one artifact. Outside C no argument about limits is needed.

### Real or complex arithmetic boundary

In a reverse arithmetic branch, separately set `T=3/2` in the original M. It is a nonzero rational scale of `(2w−1)² H₇(w)`, where

    H₇=3386880w⁷−15240960w⁶+27750240w⁵−26543440w⁴
       +14425712w³−4462248w²+729238w−48725.

At w=1/2 the original diagonal g is zero, forbidden. Every other possible w is contained in the full seventh-degree factor. Its top coefficient and those of all denominators used in the base field are units at each proof place. For each head law and each embedding the primary *inner* f(3/2,w) is coprime modulo the place to this whole H₇. A characteristic-zero w here is integral by the monic-normalizable H₇ and cannot escape; this rules out every genuine point at T=3/2. C(3/2) is nonzero (in fact a unit there). Only after separating that point do we use the extra original factor of (T−3/2)¹² (star head) or (T−3/2)⁸ (arithmetic head). No fixed arithmetic factor is used for a rear star.

## Original leading coefficients and specialization

`height.py` computes M and the complete primary f in the original quadratic field, not an interpolation across a single prime. The true w-grades are 9 and 8. For q(s)=a s²+b s+c, partner p of grade n=4, let S₀=2, S₁=−b, Sⱼ=−bSⱼ₋₁−acSⱼ₋₂. The identity

    Res(q,p)=∑ᵢ pᵢ² aⁿ⁻ⁱcⁱ + ∑ᵢ<ⱼ pᵢpⱼ cⁱ aⁿ⁻ʲ Sⱼ₋ᵢ

is homogeneous and polynomial, so valid even when the two roots are multiple or a=0. Used in the monic M quotient, it supplies the independent characteristic-zero inner expression.

Write δ=2v, δ²=2. Clear the actual constant denominators h₀,f₀ of M,f to integral polynomials with coefficients in Z[δ]. For a polynomial use the sum of the absolute values of all coefficients in both integer coordinates. The 17×17 w-Sylvester determinant has 8 rows from h₀M and 9 rows from f₀f. The first is rational. Each integer coordinate of the resulting scalar has coefficient bound

    B=16·17!·||h₀M||₁⁸·||f₀f||₁⁹,

since δ⁹=16δ. Its naive T-grade N is at most 1278 or 1494. Each integer coefficient after translation by `T=(Y+3)/2` and multiplication by 2ᴺ is bounded by `5ᴺB`. This last bound follows termwise from 2ᴺ⁻ʲ(3+1)ʲ≤4ᴺ≤5ᴺ and the same determinant coefficient-sum bound.

For each recorded prime `p=k2⁴⁰+1` the displayed witness a has `a^((p−1)/2)≡−1 (mod p)`, k odd and 0<k<2⁴⁰. Indeed each prime divisor r of p must then have 2⁴⁰ dividing r−1 (the order of a has 2-part 2⁴⁰), so r>√p and p is prime. The two residues δ are distinct: raising a to (p−1)/8 gives a primitive eighth root ζ and `δ=±(ζ+ζ⁻¹)`. Both embeddings are computed unless f is rational. The h₀,f₀ scalars are nonzero modulo each chosen p. For *every* prime the original scaled norm has no coefficient above 1008 (rear star) or 1224 (rear arithmetic); in the latter the translated first 12 or 8 coefficients also vanish. Both embeddings make each of the two integer coordinates vanish modulo p. The checked prime product exceeds twice the relevant bound; these zero coefficients therefore vanish in characteristic zero. The nonzero residue coefficients at the proof places show that the original top degree and the asserted boundary multiplicity are attained, not just bounded.

| front / rear | distinct height primes | product bits | sufficient bits | paid primary degree |
|:---|---:|---:|---:|---:|
| star / star | 178 | 10154 | 10123 | 648 |
| star / arithmetic | 239 | 13637 | 13623 | 852 |
| arithmetic / star | 189 | 10782 | 10734 | 648 |
| arithmetic / arithmetic | 248 | 14151 | 14131 | 856 |

At each place 20353 and 28921 and both signs of v, compare the reduced characteristic-zero coefficients of M,f with the separate direct Sylvester construction, including the exact h₀,f₀ scalings. Both are coefficientwise integral at each place, and monic C of degree 18 specializes with full degree. Thus the divided original A=F/C²⁰ (further divided by the separated boundary power on a rear arithmetic) has the indicated exact degree and a **unit leading coefficient**. All its other coefficients and those of G₂,G₃ are integral there; division by the monic paid factors preserves that integrality. On every section the full A is coprime to G₂+G₃ modulo the place. A true T was a common zero before this last reduction; in particular it would be algebraic and integral by the unit leading coefficient of A, and would specialize to a common zero, impossible. This last step does *not* assume that s, y or ρ is integral, or divide by a chosen row slope. It works over arbitrary characteristic-zero extensions, without treating a modular zero set as the characteristic-zero zero set.

## Reproduction and receipt scope

Run `python -Bu certify.py` and `python -Bu literal.py` with python-flint 0.9.0. The independent literal control uses tilt `T=g+5w` and different primes 38833,39503, in all 16 law/sign/place sections. It regenerates both chronological fifth reads from literal fourth/fifth taps on a 5×4×2 grid with held-out controls and actual trial slopes 0 and 1. It computes the terminal Hord separately from a three-Legendre determinant, rebuilds the three Λ-weights from the masked quadrature integrals and true third reverse read, and interpolates the actual fourth determinant with extra holdouts. All three s-resultants use the explicit symmetric-root identity rather than the primary finite-place s-Sylvester. It independently passes its own literal fixed boundary T=5/2 and all paid scalar coprimalities. The general coefficient-content formula and the outer norm/payment checker are shared, not represented as two independent proofs of that formula.

The [module-first stock Lean verification](../../lean/RKCert/ReviewedNative/SDIRK8UndetectedLastFiveSuffixExcluded.lean) checks the recorded Proth witnesses, square-root choices, four distinct-prime product bounds by lossless blocks, and 24 coefficient-bounded polynomial Bézout identities (16 whole paid projections and eight H₇ boundary checks). Distinctness of the primes and their actual support computations are checked by the Python source. Packed polynomials use base 2⁴⁴ with coefficient and convolution bounds verified in the kernel. `python stock.py LEAN EMPTY_DIRECTORY` builds the module and its public consumer. These are stock kernel arithmetic statements; the tableau-to-moment implication, valuation/content proof and determinant height bound are mathematical, not an end-to-end Lean formalization of a stage bound.
