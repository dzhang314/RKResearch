# A silent eighth cannot share any of the eight distinct ordinary clocks

Let a strict ten-stage SDIRK tableau over a field of characteristic zero have order at least eight. Suppose its sole nonzero quadratic defect is at the ordinarily and reversely silent physical first stage, and that the **eight individually ordinary nonzero weights have eight distinct clocks**. Physical eighth cannot be the other zero-weight stage **at a clock already occupied by an ordinary stage**. Both literal head laws and all field embeddings are included. No equality or positivity of ordinary weights is assumed. The [separate distinct-nine-clock proof](../sdirk-eight-low-reverse-degree-mixed-quintic-entire-eighth/README.md) includes an ordered-field argument in one different chart. Combining these, over any ordered field the eighth weight cannot vanish when the eight ordinary clocks are distinct, whether the ordinarily silent row adds a ninth clock or not. This is *not* a result for repeated ordinary clocks or a ten-stage lower bound: the unrestricted real interval stays **10–11**.

## Aggregate the repeated clock before using any numerator

Write g=γ, A=2+2v, B=2−2v or 3+4v, 2v²=1, with m=0 or (1+6v)/2. Clocks a=gA, b=gB have normalized cubic amplitudes hA=(A−1)/2,hB=(B−1−m)/2, both nonzero. Only stages 1,8 are ordinarily silent. Write x=c₁₀=1−g, c=c₉=x−gu, k=1+2u−u². The [actual suffix reads with original weights](../sdirk-eight-silent-eighth-entire-arithmetic-closed/TERMINAL-WEIGHT-ERRATUM.md#what-the-actual-reads-give) give

    r=c₈=x−2gu,   u³−4u²−u+2=0,   2h(c)=k h(x).

Here is why the suffix extraction still applies. The true D(1) row gives A₁₀,₉=(b₉/b₁₀)gu and A₁₀,₈=−(b₉/b₁₀)A₉,₈. The [physical reverse observability](../sdirk-eight-four-zero-gaussian-rear/README.md#1-a-literal-reverse-gate-when-stage-8-is-silent) makes A₉,₈ and u nonzero, or an entire silent successor coordinate is invisible. Thus w₈=−2b₉guA₉,₈≠0. The paid M⁻¹e₈ column is supported at 8–10, M lower triangular with nonzero diagonal. Its ninth row and the paid w(A−gI) test in the corrected suffix give r=x−2gu and the displayed cubic without using any other clock. The cubic has no common zero with u or k. The [actual affine multiplier](../sdirk-eight-silent-one-eight-reverse-vanish/README.md#physical-support-without-a-distinct-active-clock-assumption) consequently gives bᵢhᵢ=μ(cᵢ−r)wᵢ, μ≠0: it vanishes at the true reverse-live eighth and is nonzero at either head. This proves the displayed amplitude comparison from w₁₀/b₁₀=−g², w₉/b₉=−g²k; both amplitudes are nonzero. In particular the repeated ordinary copy of r has **h=0** and is physical 4,5,6 or 7. Its value need not be h₈.

Let D be monic on the eight ordinary clocks, including r once. On these eight sites let w[e],(wh)[e] be the **sums of both actual entries at r** and the individual values at other clocks. The first coordinate contributes zero. Interpolate T₀(e)=D′(e)w[e], S₀(e)=D′(e)(wh)[e]. The six true scalar reverse moments of w and the three wh moments give deg T₀≤1 and deg S₀≤4 by the cardinal construction. T₀(x)≠0. The singletons satisfy S₀=T₀h. At r, S₀(r)=D′(r)w₈h₈; **no singleton relation at this clock is imposed**. Put

    T=(X−r)T₀,    S=(X−r)S₀.

At all eight ordinary sites, and also trivially at physical eighth, Th=S. At every ordinary site, b h D′=μT, including the double physical clock since its ordinary h is zero. All T,S at a,b,c,x are nonzero. In particular S is not zero. These are polynomial data, not a claim that the nonzero physical w₈ equals T(r)/D₉′(r): both numerator and denominator of that expression vanish.

Set I(Yʲ)=1/(j+1), W_F=I_Y[(F(X)−F(Y))/(X−Y)]. Quadrature gives W_D(e)=bₑD′(e) at each ordinary site. Since deg T≤2, I(XʲS)=0 for j≤2 by ordinary exactness and the actual b h moments through four. Therefore S W_D−D W_S has degree at most four (expand both Cauchy series at infinity). At eight ordinary sites its value equals μT², so in the original field

    S W_D−D W_S=μT².

The ordinary monic D remains squarefree. In particular every mixed-quintic common zero is in its genuine ordinary support as detailed [in the source ledger](MIXED-QUINTIC.md).

## A reproducing kernel for the silent/ordinary discrepancy

At every ordinary e except r we have S₀(e)=T₀(e)h(e); at the actual ordinary r-copy, h=0. Since deg T₀≤1 and deg S₀≤4, for j=0,…,3 ordinary degree seven yields

    I(XʲS₀)=αrʲ,      α=bᵣS₀(r).

Let Lⱼ be the monic shifted Legendre polynomials on [0,1]. In the cubic Hilbert pairing the unique reproducing kernel is
K(X,r)=1+12L₁(X)L₁(r)+180L₂(X)L₂(r)+2800L₃(X)L₃(r). Thus S₀=σL₄+αK for two scalars, not both zero. The source checks the coefficientwise Hilbert inverse. This is meaningful if α=0, L₄(r)=0, or T₀ has zero slope.

### All deg S≤4, independent of an ordering

Here σ=0, α≠0; normalize S=(X−r)K. Normalize the same T so that T=(X−r)U; U is affine with values K(a,r)/hA,K(b,r)/hB. Put Δ=b−a, Uhat=ΔU, i.e. Uhat(X)=(b−X)K(a,r)/hA+(X−a)K(b,r)/hB. The original endpoint comparison forces

    Γ(g)=2K(c,r)Uhat(x)−kK(x,r)Uhat(c)=0.

Its original degree in g is 13. If deg T≤1, then I(X³S)=0 by the fourth ordinary defect moment and ordinary degree seven, so S is a nonzero multiple of L₄. It follows that L₄(r)=0. Its degree-four diagonal is coprime to Γ. This argument includes a possible zero affine leading coefficient and uses no quartic cofactor on that branch.

Now consider true deg T=2. At the scalar fourth s=c₄/g, H(s) is its actual amplitude, where

    H(s)=[AB−(A+B+AB)s+(1+(A+B)/2)s²−s³/3]/[−4/3+2(A+B)−2AB].

This follows from the three true strict moments M₀=s−1−2h, M₁=s²/2−s−2h, M₂=s³/3−s²−4h/3 and M₂=(A+B)M₁−AB M₀. The coefficient of h is a nonzero unit in the quadratic front field. If c₄=r then H(r/g)=0. Its cleared cubic g³H(r/g) (up to the fixed head denominator) is coprime to all of Γ. Thus in the remaining case s differs from A,B and r/g, and the genuine mixed equality divides by gs−r to give Uhat(gs)H(s)=ΔK(gs,r). Removing the two actual physical pads leaves the quadratic F(s).

With τ the leading coefficient of (X−r)Uhat, the [signed low-degree cofactor lemma](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-pure-cubic-silent8-closed/README.md#signed-low-degree-cofactor-valid-at-shared-roots) applies solely to the ordinary signed identities proven above. In detail the degree-seven cardinal coefficient gives Σbₑhₑe⁵=μ[X²]T, so I(X³S)=μ([X²]T)²≠0. The adjacent Legendre identity then gives ([X²]T)²D=T²L₄+S R₃, deg R₃≤3, including cubic S; the linked proof uses just these eight different ordinary pegs and the true signed cofactor. In the common Uhat scale, dividing once by the **monic original factor X−r** gives

    τ²D/(X−r)=(X−r)Uhat² L₄+K R,    deg R≤3.

At the four nonhole pegs a,b,c,x this fits one cubic R. Divide their four linear factors to leave a degree-at-most-three polynomial P. The physical fourth differs from all five and therefore satisfies P(gs)=0. In every Γ field, at both proof places Uhat's slope, g, H's denominator, every interpolation gap and K-value, F's leading coefficient and both cubic leading coefficients are units. The *fixed (2,3)* Sylvester of F(s),P(gs) is nonzero (calculated as lc(F)³ times the quadratic norm). A common finite fourth would force its original vanishing. No root s has to be integral for that implication, and no unknown ordinary or silent weight is transported.

### Every zero-adjacent quintic

If S=(X−ρ)L₄ after common scaling, W_S=(X−ρ)W_L₄ since I(L₄)=0. Thus the signed cofactor at X=ρ forces T(ρ)=0. Put T=(X−ρ)Q, deg Q≤1. On all ordinary sites except possibly ρ the actual Qh=L₄. If ρ is an ordinary site, the sum Σb(Qh−L₄) is zero by ordinary precision and the defect moments. Since precisely one **ordinary** weight can contribute there and it is nonzero, Qh=L₄ there also. This is true even when that ordinary site is r; it says nothing about the other physical h₈. Thus L₄(r)=0. At the true a,b the usual affine interpolation gives Qhat=ΔQ in terms of L₄/hA, L₄/hB. The two remaining endpoints force the same Γ expression with L₄ replacing K. This original degree-nine polynomial is coprime to L₄(r) at each proof place. This replaces the full-matrix proof in the nine-distinct case: none of its inverses of ordinary/eighth gaps is used.

### Remaining genuine mixed quintics

For S genuinely quintic write it P L₄+ηL₃ with P affine of nonzero slope. The case η=0 is just covered. For η≠0 the [separate source-equation ledger](MIXED-QUINTIC.md) shows exactly which genuine fourth, fifth, ordinary cofactor and weight-independent endpoint inputs feed the already-proved contradictions, for both nonzero degrees of T. The old claim T(c₈)≠0 at an isolated reverse-live silent site is **false here** and is neither imported nor used.

## Exact transfer, independent checks, and Lean scope

At (p,v,u)=(1031,279,316),(1129,203,238) one has simple places of Q(v,u): 2v²=1 and u³−4u²−u+2=0 are irreducible and have coprime degrees. The original degrees 13 and 9 are attained at both places; the g^3 cubic and quartic also preserve their original grades. On the degree-13 set all factors are retained and the derivative is a unit. Thus a hypothetical g is integral at a prolongation and reduces to a listed factor. Regular interpolation denominators and both fourth-polynomial leading terms are tested there. The nonzero resultant precludes the common original root, even before any reduction of s. For the other cases the nonzero fixed univariate resultants of the g parents already exclude every characteristic-zero embedding. No quotient removes an unidentified factor.

Use python-flint 0.9.0 and run `python -Bu certify.py`, `python -Bu direct.py`, and `python stock.py LEAN EMPTY_DIRECTORY`. The exact program forms both full terminal polynomials over Q(v,u), derives all four true obstructions, and recomputes the sixteen source-bound modular Bézout receipts in the [Init-only, module-first certificate](../../lean/RKCert/ReviewedNative/SDIRK8EightDistinctOrdinaryRepeatedSilentEighth.lean). Four stock releases and separate importing consumers pass. The arithmetic is kernel-checked; the physical extraction and transitive quintic ledger are mathematical arguments.

The independent control constructs K from a Gauss–Jordan inverse of the 4×4 rational Hilbert matrix, rebuilds both complete diagonal coefficient arrays at 5023 and 65521 on direct scalar grids with holdouts for both front signs, and derives the fourth via the actual two predecessor moments. Instead of fitting R, it tests unmodified 5×5 cofactor determinants at both putative fourth roots in every extension. All 26 possible fourth conjugates per setting fail. It also supplies a small **all-shape, c₄=r-only check**: H(s)=0, g=1/(s+1+2u) is integral at each of three complete fourth conjugates; L₄(r)≠0 there. Hence h,Xh,L₄ are independent at physical 2,3,4 and span the nonfirst grade-four flag. Solve the two raw three-predecessor fifth equations in h₅, giving a degree-two cross after the actual A,B,s pads. Both roots are tested with an actual nonzero amplitude slope. In the two projective coordinates (σ,α), fifth supplies the linear row S₀(gy)−U(gy)h₅ (using separate affine U for each of L₄,K); its perpendicular is a legal trial even at a rank loss. The homogeneous quadratic terminal gap evaluated on that trial is nonzero at all six conjugates, so neither a zero fitted row nor a projective infinity direction is lost. This extra check needs neither the large mixed-quintic ledger nor its nodal cofactor.
