# Five ordinary clocks, undetected cubic defect: simultaneous ordinary silences at 5 and 8 are impossible

Over any characteristic-zero field, take a strict ten-stage SDIRK tableau of order at least eight with its only nonzero quadratic defect on individually ordinary-silent physical first. Suppose the cubic defect is undetected by the ordinary weights (bᵢhᵢ=0 for **every** i), and there are five individually ordinary-active stages at five **distinct ordinary clocks**. If physical eighth and fifth are both ordinarily silent, there is **no such tableau**. The two initial nonfirst literal amplitudes h₂,h₃ are nonzero, so those stages are ordinarily silent as well. Thus the ordinary indices here are exactly 4,6,7,9,10. Neither the nine nonfirst clocks nor the four extra silent clocks are assumed pairwise distinct. No presumed reverse/ordinary weight equality is used in this proof.

This addresses one of the two [remaining five-ordinary silent-eighth geometries](../sdirk-eight-silent-one-five-cuts/README.md). When actual eighth is ordinarily silent, at least one of physical 4,5 must also be silent by the prior literal front Hankel test. With only four nonfirst ordinary silences including 2,3,8, this is exactly one of 4,5. The complementary silent-fourth case, an active eighth, and the unrestricted real interval **10–11** are not resolved by this packet.

## A fourth cubic, a ninth-degree diagonal, and the genuine two missing ordinary clocks

Normalize time by the nonzero diagonal g=γ. Let A=2+2v, B=2−2v (star) or 3+4v (arithmetic), 2v²=1. The normalized tap from stage 2 to 3 is m=0 or (1+6v)/2, respectively. The normalized cubic amplitudes are hA=(A−1)/2 and hB=(B−1−m)/2. At any subsequent stage of normalized clock Z and amplitude h, the strict taps to predecessors other than physical first have the three moments

    M₀=Z−1−2h,    M₁=Z²/2−Z−2h,    M₂=Z³/3−Z²−4h/3.

This separates the actual first strict tap 2h and the normalized diagonal one, not the activity of the predecessor. Physical fourth is ordinary, hence its actual amplitude is zero. Its normalized clock s obeys M₂=(A+B)M₁−AB M₀, i.e.

    s³−3(1+(A+B)/2)s²+3(A+B+AB)s−3AB=0.

Both earlier amplitudes are nonzero; the full cubic yields no collision with A,B, also directly tested at every residue. At actual silent eighth, the [two nonzero weighted successor reads](../sdirk-eight-four-zero-gaussian-rear/README.md#1-a-literal-reverse-gate-when-stage-8-is-silent) give physical x=c₁₀=1−g, c=c₉=x−gu with u³−4u²−u+2=0. This uses only the fully saturated rear flag, u≠0 and ordinary b₉,b₁₀≠0. No equality of the original b₉,b₁₀ has been deduced or assumed. In fact this proof only needs the two terminal clocks; the value of the silent eighth amplitude is immaterial.

At the three known **ordinary** sites q=gs,c,x multiply the monic factors to N₃. Put I(Xʲ)=1/(j+1) and mⱼ=I(XʲN₃) for j=0,…,4 (degree at most seven). If E₆,E₇ are the remaining two actual ordinary clocks, then

    mⱼ=b₆N₃(E₆)E₆ʲ + b₇N₃(E₇)E₇ʲ.

The 3×3 Hankel determinant Γ(g)=det(mᵢ₊ⱼ) for i,j=0,…,2 is zero. Each entry has g-degree ≤3, so Γ has grade ≤9. The 2×2 minor d=m₀m₂−m₁² equals b₆b₇N₃(E₆)N₃(E₇)(E₆−E₇)²≠0 by the distinct ordinary pegs. Thus the true remaining ordinary polynomial, in **physical** time, is

    U₂(X)=X²+(m₁m₂−m₀m₃)X/d+(m₁m₃−m₂²)/d.

The full grade-nine Γ and the d unit are separately tested in each original fourth reduction. This is signed quadrature exactness, not an assertion of Gaussian weights or their positivity.

## The literal fifth, including every possible repeated clock

Let L(Z)=L₄(gZ) be the monic shifted fourth Legendre in physical time, evaluated at normalized time. The [actual undetected grade-four flag](../sdirk-eight-silent-one-five-cuts/README.md) restricted to nonfirst stages is spanned by h,Zh,L: the two silent initial pegs with nonzero amplitudes are distinct, the active h and Zh vanish, and L cannot vanish on all **five distinct ordinary** sites. The flag has dimension at most three after removing the first axis. Thus the expressions A′h, τ₄=A′Z³−Z⁴/4 are each of the form

    lν(Z)h + αν [L(Z)−l(Z)h],    ν=A,τ.

Here A′ is the table divided by g; l is affine interpolating L/h at A,B, and lν interpolates the two genuine ν/h values. The ν readings there are (hA,hB+m hA) and (A³−A⁴/4+2hA, B³−B⁴/4+2hB+mA³). At the actual fourth h=0; its two strict taps to A,B are determined by M₀,M₁ and also obey M₂. Consequently its actual two readings give αA,ατ after dividing L(s), a unit on **every** retained full fourth/diagonal fiber. No global graph beyond this actual flag is used.

Take a trial normalized fifth clock Y and amplitude h. Use the three predecessor nodes A,B,s, with their amplitudes hA,hB,0, and M₀,M₁,M₂. Their strict taps are unique by the three-site Vandermonde. The resulting two actual ν readings minus the two flag expressions give

    V_A(Y)+E_A(Y)h=0,       V_τ(Y)+E_τ(Y)h=0.

The first reading before subtraction is h plus the weighted strict predecessor h; the second is 2h+Y³−Y⁴/4 plus their weighted cubes. One obtains V_AE_τ−V_τE_A, of degree ≤5 (the V have degree ≤4 and E degree ≤1), vanishing at each earlier peg. The quotient J by (Y−A)(Y−B)(Y−s) has grade ≤2. The three zeros at the earlier pegs come from their actual padded rows, not a generic distinctness assumption.

**If Y actually equals any one of these three earlier clocks,** the two undivided rows vanish at that earlier known amplitude. At each such peg at least one E is nonzero on every full fourth/diagonal reduction, hence is nonzero in characteristic zero. Its actual fifth amplitude would have to equal the earlier one. The first strict tap 2h and then the three strict taps to A,B,s are uniquely determined by the same moments; these are the earlier row's strict taps padded by zeros. The two rows have the same diagonal and identical right-hand sides after identification. Their identical formal stages can be merged, by combining their weights/strict successor columns, giving an impossible nine-stage strict order-eight tableau. Thus the **physical** fifth differs from A,B,s. Only now must J(Y)=0. Its full quadratic, all its extension-field factors, and a surviving fifth slope are tested over every fourth/diagonal; the residues too avoid the three preceding pegs. This second check pays the four-predecessor interpolation at sixth; the physical duplicate argument alone would not permit deleting a reduced collision.

## The actual ordinary sixth is not available

At every remaining fifth calculate its actual h₅ from a surviving E and check both true rows. Let H₃(Z)=ΣaⱼZʲ interpolate the four actual h values at A,B,s,Y. At actual sixth, Z=E₆/g and h₆=0. From τ₄ in the flag, the fourth strict predecessor moment is Z⁴/4−Z³+ατ L(Z). From A′h the strict predecessor h moment equals αA L(Z). Therefore the true sixth must annihilate

    K(Z)=a₀(Z−1)+a₁(Z²/2−Z)+a₂(Z³/3−Z²)
        +a₃(Z⁴/4−Z³+ατ L(Z))−αA L(Z).

It must independently zero U₂(gZ). This is imposed at physical **sixth**, not seventh. Either ordering of the two prospective ordinary roots is allowed. For every component the fixed (2,4) resultant of U₂(gZ),K(Z) is nonzero, computed as its quadratic-leading coefficient to the fourth power times the norm of K modulo its monic quadratic. This includes any specialized leading-degree loss of K.

At (p,v,u)=(1031,279,316),(1129,203,238) the two base defining polynomials have simple roots; their fields have coprime degrees two and three and are linearly disjoint. The monic cubic s is separable on both fronts. On **every** s component Γ retains full grade 9 and separability; on all its factors the actual leading, ordinary d, L(s), all earlier clock differences and duplicate slopes are units. J then retains full grade two, with simple roots and the genuine unit slope and predecessor gaps above. Per fixed head/gap embedding there are 27 fourth/diagonal and 54 fifth conjugates counted with extension degree, not 54 characteristic-zero or real tableaux. Each base place extends over any purported characteristic-zero solution. Monic fourth, full Γ and full J successively force s,g,Y integral. The listed units give integral K and U₂(gZ) after reducing the calibrated finite data. Their genuine fixed Sylvester would have to vanish before reduction even without integrality of an unknown sixth, contradicting every unit. The proof never presumes the original tableau or output weights reduce. Field conjugacy covers all signs and rear embeddings.

Run `python -Bu certify.py`, `python -Bu direct.py` with python-flint 0.9.0 and `python stock.py LEAN EMPTY_DIRECTORY`. The primary source rebuilds all stages and the scalar resultant, using only common finite extension/factor machinery. The independent control at 1783 and 65521, both head signs and both openings, reconstructs the ordinary nodal quintic directly as a monic combination L₅+aL₄+bL₃ through q,c,x. The raw three-by-three Legendre evaluation determinant is divided only by their three true ordinary gaps; the residual diagonal is full degree nine. It evaluates fifth taps directly with several holdouts, then examines all 108 possible sixth choices per front/orientation. Its nonzero augmented five-by-five determinants use the four power moments and the independent strict h moment, rather than interpolation of the sixth quartic. The [stock Init-only module](../../lean/RKCert/ReviewedNative/SDIRK8UndetectedFiveOrdinaryFourthSilentEighth.lean) checks four source-bound polynomial Bézout receipts (including the full fourth derivatives and descendant guard/resultant products); these are arithmetic proofs, not an end-to-end Lean tableau theorem.
