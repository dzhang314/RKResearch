# Original real DIRK14 M6 (1,1): necessary formal-clean profiles of the off-mask proper nonalgebra triple

**Exact scope.** Take an original real ordinary 19-stage order-14 C(2) DIRK tableau with full E11 and actual M6 double gain E7→E8, with (k,z)=(1,1), f5=3, nonzero numerical q pools, local reverse d and genuinely affine matching low factors. Suppose the true nonalgebra triple lies outside the mask and its clock τ is a **proper** fixed Lobatto root. Then its actual local ordinary first w moment is zero, and its actual block indicator has the genuine grade-six formal clean lift of mass β_τ. There are only the two profiles:
* No other proper clean: gcd(D,P) has degree one (root τ) and P is proportional to L³, with thirteen distinct exterior regular head labels.
* One actual exterior proper clean a: a≠τ, gcd(D,P) has degree two (roots a,τ), and P is proportional to (x−a)L², with twelve distinct exterior regular head labels.

Here P is the true endpoint profile and L is the common affine factor with zero τ. The three raw amplitudes remain distinct and their individual ordinary weights are not replaced by formal weights. This is not a chronology exclusion. The off-mask τ=0 branch and unrestricted width 19 remain outside the result.

## 1. True formal proper block indicator from the original ordinary form

By the [actual trace reduction](../dirk14-m6-one-one-matching-affine-literal-class-ingress/README.md) and [raw boundaries](../dirk14-m6-one-one-matching-affine-nonalgebra-raw-boundaries/README.md), the d-bearing triple I lies outside the singleton mask raw2 and is the full nonmask block at τ. Its physical rows are p<r<18. Their three w amplitudes are distinct and all three d entries nonzero; d kills both the local unit and w. The genuine V=Ann d contains each outside coordinate separately, and on I its two-dimensional piece is W=span(1_I,w_I), where w_I is the local restriction extended by zeros. The actual B(f,g)=Σ b_i f_i g_i has Rad(B|V)=Rh, supported at the different mask coordinate. Therefore its restriction to W is nondegenerate: W is B-orthogonal to the rest of V by disjoint support.

Write B_i=Σ_I b_t w_t^i, i=0,1,2. If B₂=0 then B₁≠0 by the local nondegeneracy. The actual w_I would lie in F7-perp within V, since F7 off the mask is wP4 and B₂=0. In the [tight Gram theorem](../dirk14-m6-one-one-node-local-constant-gram-clean-exits/README.md) §§1–2, valid at original matching-affine flags by the class ingress §§2–3, F7-perp is S₀+F6, where S₀=P6(c)+Re_s is the true positive fixed Lobatto/terminal block and F6 is totally isotropic and orthogonal to S₀. On S₀, w_I reads B₁ times scalar evaluation at τ and zero on the terminal, so its orthogonal projection has squared norm B₁²/β_τ>0. This contradicts B₂=0. Thus **B₂≠0**.

Let

    Zτ = 1_I − (B₁/B₂) w_I.

It is in the actual F7-perp. Its mass B(Zτ,1)=B₀−B₁²/B₂ is nonzero by local nondegeneracy, and equals B(Zτ,Zτ) because B(Zτ,w)=0. Its positive scalar projection as above has norm mass²/β_τ, so the mass and norm equal the fixed β_τ. If Cτ is the degree-six fixed nonterminal cardinal xD/[(x−τ)G′(τ)], G=xD, the exact raw support lift is

    Zτ + Cτ(1)e_s = Cτ(c)+u+w Tτ,    u∈Rh, Tτ∈P3.           (1)

This uses only the actual F6/F7 and signed ordinary form in V. In particular it is not an actual row with w=0 or a class contraction. The exact relations for raw pools at τ are

    Σ_I b−β_τ = B₁²/B₂,    Σ_I q = B₁/κ,    Σ_I qw=B₂/κ,

from bw=κq+ηd and d(1)=d(w)=0. The last pool is nonzero even in a zero q-pool case, by the just-paid B₂ guard.

## 2. True lower profiles and the paid q/qw interpolation

The actual origin and terminal are literal outside-I cleans, since τ is proper. At every other outside row d=0, the raw indicator is in V. The ordinary weight is nonzero except the mask by the actual radical, and bw=κq there pointwise. Thus actual exterior heads have nonzero b and q and actual exterior cleans are q-silent. There is at most one actual exterior proper clean a, by the original grade-six literal clean cross-primitive as in Gram §§4–5 (its proof needs only the two actual singleton indicators, not a class at I). Let e=0 or 1 indicate that clean. If present, a is a proper fixed root distinct from τ. There are 13−e genuine exterior headed rows.

The actual endpoint sum gives e_0+e_s=D(c)+u_0+wP(c), deg P≤3 and P nonzero. On I the left side and mask are zero and w has distinct values, so D(τ)=P(τ)=0. On outside heads the relation is D+wP=0. Taking the scalar/head determinant with (1) at the actual exterior heads gives the exact identity xP=(x−τ)G′(τ)Tτ: at most one q-pool label is in I, giving at least eleven exterior labels from the true q moments 0–10, more than its degree-nine comparison. Equation (1) on I gives Tτ(τ)=−B₁/B₂. These statements include the possible B₁=0.

Let J=gcd(D,P) be monic of degree j, D=J D₀, P=J P₀ after common scalar normalization, n=deg D₀=6−j and p₀=deg P₀≤3−j. At τ the preceding identity is exactly

    P₀(τ)/D₀(τ) = −B₁/B₂.                                  (2)

If B₁≠0 then the **numerical first-moment ratio** of the genuine q and qw pools at τ is B₂/B₁=−D₀/P₀, and their corresponding actual ordinary difference mass B₁²/B₂ has the regular numerical formula from bw=κq. This does not identify B₂/B₁ with any physical amplitude. If B₁=0, P₀(τ)=0 and τ has q and ordinary difference mass zero but true qw pool live. At an actual exterior clean a, the real degree-six literal cardinal comparison independently gives P(a)=0 and the regular relation D₀+wP₀=0 on any separate exterior head at that clock. Elsewhere exterior heads are regular away from the other common root labels. No exterior head is at a root of D₀.

Let B consist of the other common roots, omitting τ and a if present, so |B|=j−1−e. Only those B labels can have two exterior heads. Let h count actual exterior doubled B labels and K the simple hull of all exterior headed labels plus τ (kept for its nonzero qw), so m=deg K=14−e−h. Degree-10 q and degree-7 qw moments pay their exact numerator degrees m−12 and m−9 (coefficient of top power on K). On every K label outside B the polynomial P₀ W_q +D₀ V_q vanishes, including τ by (2) and the exact raw pool formulas. Its degree≤m−6−j is less than the at least m−j+1+e comparison labels. Thus

    V_q=P₀ U,    W_q=−D₀ U,    U≠0,    deg U≤j−1−e−h.       (3)

At a singleton exterior B label nonzero q forces regular measured w via (3). To subtract the fixed ordinary Lobatto rule, cancel the true exterior clean masses and at τ subtract the fixed β_τ, leaving precisely B₁²/B₂ there. With A_abs the hull of absent B labels, the actual signed ordinary difference lives on the simple K D₀ A_abs and has numerator degree≤m+n+deg A_abs−15. On exterior regular labels it equals −κ U P₀² A_abs. This polynomial has the same degree bound, and there are at least m−j+e exterior comparison labels, more than the bound. Thus it is the full actual numerator. An absent B label would then have zero numerator despite a missing fixed positive mass. A singleton B label would have just its recovered regular ordinary mass, missing the required nonzero fixed subtraction. Therefore every B label **genuinely doubles**, h=j−1−e, m=15−j, U is constant nonzero, and

    N=−κ U P₀²             on the actual ordinary hull K D₀.       (4)

The removal of the known fixed mass at τ here is a statement about the numerical ordinary measure, not the raw triple's chronology.

## 3. Only the true q L³ (1,c) w² square is used

Since wL∈F4 and qL P1⊂M5=Ann E8, the two paid raw scalar moments are q L³ w² against 1,c. All three raw τ terms vanish literally because L(τ)=0. On an actual exterior double b≠τ with P₀(b)≠0, its total Q=U P₀(b)/K′(b) is nonzero by (3), and its measured first moment gives the signed square anomaly q₁q₂(w₁−w₂)²/Q≠0. In the paid moment it has a nonzero coefficient multiplied by L(b)^3. This uses actual distinct weighted amplitudes and signed masses, not positivity. A possible P₀ root on an exterior mark is kept as an undivided separate case. Normalize L=x−τ.

If P₀(τ)≠0, then the regular rational expected square at τ is also zero, so the complete hull K has expected rational expression U L³D₀²/(P₀ K′), with only the j−1−e exterior doubled anomalies. This is exactly the degree situation of §3 of the [literal mask profile](../dirk14-m6-one-one-matching-affine-nonalgebra-mask-profile/README.md), where the marked τ itself contributes zero to both sides. Explicitly:
* For j=1 there is no anomaly, m=14, and the numerator A=L³D₀² has degree 13. A constant P₀ gives a nonzero leading sum. Otherwise the inverse of K modulo P₀ gives Q=(A−KR)/P₀ of degree≤13, and two moments force deg Q≤11. Since p₀≤2, deg(A−P₀Q)≤13 forces R=0; hence P₀ divides L³, contradicting P₀(τ)≠0.
* For j=2, m=13, A has degree 11 and there is at most one exterior anomaly. A constant P₀ gives zero zeroth leading sum, so any anomaly is impossible, and with none the first sum's degree-twelve coefficient is nonzero. An affine P₀ has a real zero θ≠τ. Off a coincident exterior mark the regular moment vector is a nonzero scalar times (1,θ): the degree≤10 polynomial part and its clock multiply kill the leading sum, and A(θ)≠0 by coprimality and θ≠τ. This cannot be canceled by one nonzero (1,b) vector at a distinct actual b. If θ=b, multiply the true test by x−b; this kills the original unknown term at b and gives the degree-eleven leading sum with the nonzero A(b) term omitted, contradiction.
* For j=3, A has degree nine, P₀ is constant, m=12, and there are one or two exterior anomalies. The two polynomial expected sums vanish and the distinct nonzero discrepancies cannot both sum to zero.

Thus P₀(τ)=0, and B₁=0 by (2). Now K=(x−τ)K_ext. On the exterior hull of degree 14−j the expected square rational numerator is A=L²D₀², since K′(t)=(t−τ)K_ext′(t) on the exterior. We have p₀≥1, so j≤2.
* For j=1 necessarily e=0 and no anomaly. On K_ext of degree 13, A has degree 12. The same exact quotient inversion with deg R<p₀ makes Q degree≤12 and then ≤10 by the two moments. As p₀≤2, A−P₀Q has degree≤12, so R=0. Thus P₀ divides L² and its degree must be two (otherwise A/P₀ has degree above ten). This gives P proportional to L³.
* For j=2 necessarily p₀=1, so P₀ is proportional to L. On K_ext degree 12 the expected square polynomial has degree nine (ten after x), and both sums vanish. If e=0 there is one exterior doubled anomaly at b≠τ with P₀(b)≠0, impossible. Thus e=1, no anomaly, and P proportional to (x−a)L².

In either survivor Zτ=1_I, the scalar projection is its true β_τ, and the exact β_τ mass is the entire ordinary numerical τ pool. Equation (4) has removable zero-mass τ factor, but the actual nonzero qw at τ remains. In the second profile, after canceling the factor from K we can normalize P₀=L and obtain the exact two formulas

    K_ext(d)=κ U L(d)/[β_d D₀′(d)]    at every root d of D₀,
    B₂=−κ U D₀(τ)/K_ext(τ).                               (5)

Here the second uses the actual raw qw moment in (3), not an extrapolated exterior amplitude. These formulas are suitable for a subsequent true raw chronology test.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Original mathematical proof and exact integer degree/rational sample replays. No new Lean theorem, endpoint nonalgebra or unrestricted width claim.
