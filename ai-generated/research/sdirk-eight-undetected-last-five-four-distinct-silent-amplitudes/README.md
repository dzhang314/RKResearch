# The five-active suffix requires four distinct nonzero silent amplitudes

In a characteristic-zero, ten-stage strict SDIRK tableau of order at least eight, assume the first is ordinarily silent and the only nonzero quadratic defect, the cubic defect is individually undetected (bᵢhᵢ=0), and the five active ordinary stages are exactly **6,7,8,9,10** on five distinct clock sites. Then **physical 2,3,4,5 have pairwise distinct clocks and individually nonzero cubic amplitudes**. At the four silent clocks e their individual reverse weights satisfy w_e h_e=λ/N′(e), λ≠0, where N is their monic nodal quartic. Of the four silent clocks, precisely three cannot coincide with ordinary sites. This concerns a hypothetical lower endpoint: neither the surviving case nor the unrestricted real stage interval 10–11 is excluded.

Use normalized X=c/γ, actual opening A,B at 2,3, s=c₄/γ, y=c₅/γ, and the [literal head H(s)=h₄](../sdirk-eight-undetected-five-active-silent-fourth-eighth/README.md#two-physical-tests-on-the-same-fifth-and-fourth-without-assuming-all-nonfirst-sites-distinct). The two initial silent hA,hB are nonzero, A≠B, and s≠A,B: a fourth repeat there reproduces the padded earlier two strict taps by the three moment equations and can be merged. This does not assume the fourth amplitude is nonzero.

## Why two different ordinary sites each have a nonzero individual reverse weight

Let M=CA−AC−A² (here A denotes the tableau, C=diag(c)), w=bᵀM. The [saturated flag](../../lower-bounds/characteristic-zero/sdirk_saturated_weighted_mirror_duality_20261123.md) gives wE₅=0. In particular w annihilates all scalar Xʲ for j=0,…,5 and hXʲ for j=0,1,2, since h is pure through grade three. The sole nonzero quadratic profile, at first, gives w₁=0. Thus all sums below omit first. The three terminal output weights are **individually nonzero** here. D₁ gives x=c₁₀=1−γ and normalized reverse second gap u=(x−c₉)/γ. On an active suffix the weighted reverse block is legitimate even with earlier zero b entries: writing its row-sum clock as 1−c, one obtains w_i=−2b_i ĝ_i for its quadratic defect ĝ. Indeed bA=b(1−C) gives w_i=2(bCA)_i−b_i(1−c_i²). In particular

    w₁₀=−γ² b₁₀,       w₉=−γ² b₉ k,       k=1+2u−u².

The [actual k=0 active-eighth five-site exclusion](../sdirk-eight-silent-one-five-cuts/README.md#zero-reverse-factor-with-active-eighth) gives k≠0 under precisely these hypotheses. Therefore w₉,w₁₀ are nonzero at two **distinct** ordinary sites. No equality of terminal weights and no assertion about w₈ are used.

If, in addition to the five distinct ordinary sites, the remaining individual w entries can lie on **at most one** clock e, there are at most six occupied w sites. Their pooled masses all vanish by the scalar moments through degree five and Vandermonde. Since each terminal ordinary clock has just one ordinary occupant, its nonzero individual w must be canceled by a nonordinary occupant **at that very clock**. A single additional clock cannot cover both different terminals. This argument does not infer individual vanishing from a pooled cancellation at a repeated clock.

## The separate repeated-fifth lemma when h₄=0

Before dividing by a fifth/silent clock gap, suppose s is a root of the actual H. With v²=1/2, H is a nonzero scalar multiple of the monic cubic

    S³−3(1+(A+B)/2)S²+3(A+B+AB)S−3AB.

It stays irreducible at the completely specified simple head places (23,14) star and (17,3) arithmetic. In the original field K=Q(v)[s]/(that cubic), take the [two undivided affine-in-h₅ slopes E_A,E_τ](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/fifth_graph.py) from the actual A′h and τ₄ calibration on the five distinct ordinary sites. Its fourth denominator is nonzero at a true fourth because the original numerator pair R_A,R_τ has gcd one; at h₄=0 this also gives L₄(γs)≠0 despite s being silent. In K[γ], for **each** of the two front laws and **each** possible y=A,B,s, the two slopes are quartics and `repeated.py` computes Bézout multipliers of degree three with

    U(γ) E_A(γ,e) + V(γ) E_τ(γ,e) = 1.

This is an original characteristic-zero identity; no selected modular gcd or restriction on γ is needed. At an actual fifth repeat, both undivided affine rows already vanish for the padded earlier amplitude. The Bézout identity implies at least one slope is nonzero, so the true fifth has the identical amplitude. Its first strict tap is then the same 2h; the remaining three strict taps to A,B,s are uniquely the padded earlier ones by the first three power moments. With the same implicit diagonal the two rooted stages coincide and can be merged, regardless of their **different** individual output weights, against the nine-stage lower bound. Thus y≠A,B,s throughout the h₄=0 subcase. It is only a statement about those three nonfirst clocks.

## Exhaustion and the surviving signed relation

The [previous five-site cut](../sdirk-eight-silent-one-five-cuts/README.md) already excludes h₄=h₅=0. For exactly one nonzero extra amplitude:
* If h₄≠0, h₅=0, the three nonzero h rows are A,B,s at distinct clocks. Their individual products wh vanish by the quadratic Vandermonde. All possible nonordinary w entries are thus at the one remaining silent clock y, impossible by the two-terminal argument.
* If h₄=0, h₅≠0, use the separate repeat lemma just proved. The nonzero h rows A,B,y are distinct; the same Vandermonde zeros their three individual w, leaving only s. Again impossible.

If h₄,h₅≠0 and y repeats A,B,or s, the four nonzero silent h rows occupy three clocks with one doubled. The three **pooled wh** masses vanish separately. The two singleton clocks have w=0, but nothing says that either individual w at the doubled clock vanishes. Those two individual rows are nonetheless at just one additional site, again impossible. Therefore all four silent h are nonzero and all four labels e=A,B,s,y are different.

Put N(X)=∏_e(X−e), Ω(X)=∏_r(X−r) over the five distinct normalized **ordinary** clocks. The four silent wh entries lie in the nullspace of their 3×4 quadratic Vandermonde, hence w_e h_e=λ/N′(e) by leading-coefficient Lagrange interpolation. If λ=0, every silent w vanishes and the five ordinary w's all vanish by scalar moments, contradicting the terminal. Testing w against Ω, degree five, yields

    Σ_e Ω(e)/(h_e N′(e)) = 0.

Equivalently there exists a polynomial T of degree ≤2 with T(e)=Ω(e)/h_e at every silent e: the displayed sum is the cubic coefficient of their interpolant. This statement needs no distinction between silent and ordinary coordinates. If exactly three silent sites were ordinary, T would have three distinct roots and hence vanish identically, forcing the fourth site ordinary as well. If all four are ordinary, every pooled w mass vanishes by Vandermonde, and the unique unmatched ordinary site must have individual w=0: it is neither ninth nor tenth.

For each ordinary site r let ℓ_r be its **polynomial** cardinal on the five ordinary sites. The degree-four scalar w identity gives the actual individual value w_r=−λ D_r with D_r=Σ_e ℓ_r(e)/(h_e N′(e)). Using ℓ_r(r)=1 when e=r avoids division by a possibly zero cross-gap. With the individually nonzero terminal readings above, D₉,D₁₀≠0 and b₁₀D₉=k b₉D₁₀. This is a relation, not an equality of b₉ and b₁₀.

## Reproduction and formal scope

`python -Bu certify.py` (python-flint 0.9.0) computes all six original-field Bézout identities, lifts them to identities of ordinary integer multivariate polynomials by retaining the multiples of the two head defining polynomials, and emits the exact data checked by [the stock module](../../lean/RKCert/ReviewedNative/SDIRK8UndetectedLastFiveFourSilentAmplitudes.lean). For the latter check index vⁱsʲγᵏ by i+4j+20k. The input and products have i<4,j<5,k<8 before packing. Signed coefficient vectors are evaluated at 2M+1, where M is an explicit sum of products of their ℓ¹ norms plus the positive cleared denominator. Their exact signed equality at that integer implies coefficientwise equality: a first nonzero coefficient would be divisible by a base bigger than its absolute value. Run `python stock.py LEAN EMPTY_DIRECTORY` to check six public exact equivalences plus the different-terminals/one-extra logical lemma. The rest of the RK/rank proof is as above, not an end-to-end formalization.

`python -Bu direct.py` independently recovers both complete quartic slopes at each potential repeat by sampling true three-tap rows with h=0,1 at seven γ values (including two holdouts) on two totally split controls, 20353 and 28921, both head signs and all fourth roots. Explicit rational moment controls include 0,1,2 and 4 ordinary/silent matches and verify the individual-vs-pooled distinction; they are not tableaux. No larger diagonal certificate or nonzero-h₄ hypothesis is needed to read this packet.
