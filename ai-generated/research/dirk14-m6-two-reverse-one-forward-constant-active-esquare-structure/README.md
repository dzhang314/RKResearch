# Original real DIRK14 M6: active square at a proper second reverse clock has a fixed cubic, quartic or quintic profile

**Necessary structure, not a full exclusion.** Original real ordinary lower triangular order-14 RK, width 19, full E11, M6 double gain E7→E8, (k,z)=(2,1), nonzero numerical q pool, f5=3, constant forward factor, nonzero q coefficient of bw, and **nonzero e read of the true w²**. Then the actual second reverse clock θ is a root of G=xD and of the terminal head polynomial S (possibly θ=0 but never θ=1). If θ is proper, or if θ=0 and the scalar line specified below vanishes, the actual head is a fixed divisor of D away from that one numerical block. The number of head labels and all regular ordinary clean pools are forced exactly. The endpoint with a nonzero scalar line, and the remaining genuinely irregular tableau, are not excluded here.

Use the [actual original M6 flags](../dirk14-m6-original-low-core-exits/README.md), with C(2), D2, D3 and literal endpoints. The cubic h=Ac²−c³/3 nontrivially spans the local forward core U_f; its noncore alternative at z=1 is already excluded. Here w∈F4 because the genuine forward factor is constant. The nonzero d spans actual M3 and is localized at one numerical clock; otherwise d,Cd would fill the invariant U_r and M4 would be invariant. Let e be the orthogonal independent local axis of U_r, supported at θ. Then

    U_r=span(d,e), M4=span(d,r), M5=span(d,r,Cr), r=q+αe,
    bw=λ d+B r, with B≠0.

The actual terminal identity is e_s=G(c)+u_s+wS(c), G=xD, deg S≤4, u_s∈U_f. Here e_s denotes the literal terminal unit, not the second reverse axis e. We distinguish every polynomial degree, true E/F grade and numerical clock closure.

## 1. The local geometry and the paid scalar line at grade nine

The true local h²∈F6=U_f+wP₃ has no head part (at least eight distinct active labels, of which at most one has the local product supported). So h=κH with H a literal mask and κ nonzero. Its clock σ is the first actual nonzero clock (C(2) gives h=σ³/6 there), so σ≠0. Similarly h w∈F7=U_f+wP₄ is localized and has vanishing head polynomial; its Euclidean pairing with h equals the pairing of w with h², which is zero. Thus wH=0 pointwise. All pure core and head values vanish at the literal origin and terminal.

If S(θ) is nonzero, at numeric θ the terminal identity forces one single value of w on all unmasked nonterminal coordinates, with w zero on the mask and literal terminal. Then w² is locally a scalar multiple of w and e kills it. If S(θ)=0 but G(θ)≠0, there cannot be an unmasked nonterminal row there by the same identity, so w is zero on the block. Hence the assumed active e read forces G(θ)=S(θ)=0, with θ a proper D root or the numeric zero. At θ, at least three distinct **unmasked** w amplitudes actually occur: with at most two, w² is an affine function of w on the unmasked block, and is zero on H, so it is in the local span of 1,H,w killed by e. Moreover there are at most four raw unmasked rows there, because the local rank-two unmasked trace gives a kernel of dimension at least the number of such rows minus two inside the two-dimensional U_r. If d is at a different clock, that local kernel has dimension at most one and there are exactly three such unmasked raw rows, with all three amplitudes distinct. This is literal multiplicity information, not a class collapse on θ.

The actual w² lies in F8, with e read nonzero, so it gives the unique extra direction of E8 outside B₈, and similarly of E9 outside B₉ and of E10 outside B∞. Its next genuine shifted product (C−θ)w² lies in F9 and kills d by grade and e by support. It therefore lies in

    E9∩B∞ = Ann(U_r+R q) = B₉ = P₇(c) ⊕ U_f ⊕ wP₆.

The head strip wP₆ is genuinely F9 via F7 and two clock advances. The scalar part p of this actual shifted square is orthogonal to P₄ under true ordinary moments; its literal endpoint values vanish. Hence p is a scalar multiple μ(L₅−L₇) of shifted Legendre polynomials. At θ the actual product is zero and, on distinct unmasked amplitudes, 0=p(θ)+w R(θ), where R is the head multiplier of degree at most six. Therefore p(θ)=R(θ)=0. If θ is proper then (L₅−L₇)(θ)≠0: at a root of L₇′ the derivative identity gives L₆=(2θ−1)L₇, and the three-term recurrence gives (L₅−L₇)(θ)=(13/6)((2θ−1)²−1)L₇(θ), nonzero by simplicity and θ∈(0,1). Thus μ=0 at every proper θ. For θ=0 this reasoning still gives R(0)=0 but does **not** kill μ. If μ is nonzero there, off 0 and the mask one only has w²=μ(L₅−L₇)(c)/c+wQ(c), with Q of degree at most five; the following fixed-divisor argument must not be applied to that endpoint case.

Assume from now on the actually paid μ=0. The pure core coefficient then vanishes on H, since the two head terms there are zero. The factor R(θ)=0 gives the genuine identity

    (C−θ) w² = (C−θ) w Q(c),   deg Q≤5.

At a head label different from θ every nonzero w value is thus Q(c). Since the numerical bw pool there and everywhere equals B times the q pool, any label without a head has zero q pool. True scalar q moments through degree nine imply at least eleven head labels. At each head different from θ the true terminal relation gives G+S Q=0; there are at least ten such labels, and its degree is at most nine. Consequently

    G+S Q=0 identically,   Q divides G,   3≤d_Q=deg Q≤5.

In particular Q(θ)≠0 because S has the simple root θ, and G is simple. The anomalous square difference Z=w²−wQ(c) is now **genuine F8 and actually localized at θ** (wQ lies in wP₅⊂F8). It replaces w² as the nonzero e-surplus in E8=B₈+R Z, E9=B₉+R Z and E10=B∞+R Z. These equalities do not classify the local θ amplitudes by their q-weighted mean.

## 2. The true pooled head measure, without replacing the anomalous raw rows

Divide G,S by the simple root θ, writing G_θ,S_θ. There is an actual localized stage vector

    Θ=G_θ(c)+w S_θ(c)+u_θ,       (C−θ)Θ=e_s.

If σ differs from θ set u_θ=u_s/(σ−θ), which is a true cubic; if σ=θ then necessarily u_s=0 on its support by the original terminal identity at θ, so use u_θ=0. Thus Θ is genuinely in E6, since the scalar degree is six and deg S_θ≤3, with wP₃⊂F6. It is supported only at θ and the literal terminal (there it equals 1/(1−θ)). The true q annihilates E6 and has zero literal terminal entry. Thus at θ, G_θ(θ) q_pool+S_θ(θ)(qw)_pool=0. Because G_θ+S_θ Q=0 and S_θ(θ)≠0, the numeric head read is (qw)_pool=Q(θ) q_pool. At every other label, the ordinary bw equality and local literal binary masks show q has zero sum on the clean and mask groups: pair their actual localized graded trace indicators in B∞, which are orthogonal to d,e. It then gives (qw)_pool=Q(c) q_pool also there. This is a statement about two numerical signed measures; w itself need not equal Q pointwise at θ.

The genuine headed q moments through degree six therefore give q·(Q P₆)=0 numerically, in addition to q killing scalar P₉. Since Q has degree d_Q, leading terms successively give all scalar degrees through d_Q+6. Thus the nonzero q measure requires at least d_Q+8 head labels.

## 3. Exact ordinary clean support and sharp head count

The true contrast R_θ=(C−θ)[Q(c)−w−Q(σ)H] is supported only on **actual clean rows off θ**, and is zero on the entire θ block. Its scalar model is (x−θ)Q(x). Its actual grade is at most max(d_Q+1,5), so it is grade **five even in the cubic case if the head shift needs it**, and at most six in all cases. No F4 credit is taken. Every actual unmasked clean clock is a G root or the literal terminal. A fixed degree-seven Lobatto cardinal test at any omitted G root different from θ, or at 1, therefore forces the positive fixed ordinary pooled weight at an actual clean class there. Indeed the model at that label is nonzero, every other actual possible clean label is killed by the same cardinal, and the product has total stage grade at most thirteen. The fixed Lobatto rule gives its exact integral (divide by (x−1)G; the quotient through degree five is orthogonal to that hull).

For each numeric label count the independent scalar unit direction in B∞ relative to local U_f and w, and write l for their number, m for the head count. At every omitted G root different from θ there is such an actual clean unit, at literal terminal there is one, and at θ itself 1 is independent of H,w because the unmasked w amplitudes vary. The local scalar count is therefore at least 8−d_Q. The total dimension is

    17 = dim B∞ = 1 + m + l,

summing local unit, head and U_f dimensions in the genuine clock-invariant numerical linear space. Because m≥d_Q+8, equality forces m=d_Q+8 and l=8−d_Q. The literal origin already has w=h=0, so if θ is proper, zero must be an omitted root as well; otherwise it would contribute an extra scalar dimension. If θ=0 it is already omitted since Q(θ)≠0. Hence Q divides **D**, not only G. Exactly all m head label pools of q are nonzero; they are the sharp coefficients η/K′ for K their monic hull and η≠0. The regular clean labels outside θ are precisely the omitted G roots other than θ plus the literal terminal. At θ we have counted a scalar unit, not inferred a physically clean amplitude.

## 4. The anomalous ordinary cubic moments and fixed hull residues

Write μ_j for the actual ordinary moments of the amplitudes w^j on the θ block, with μ_0 its total ordinary mass. Mask weights have pooled sum zero because bH is a genuine pure moment. The ordinary read of (1−C)Θ, using its true grade-seven scalar model (1−x)G_θ against the fixed Lobatto rule, yields

    μ₀−μ₁/Q(θ)=β⁰_θ>0.

Here only θ contributes among the fixed G roots, the literal terminal is cleared, and S_θ(θ)≠0. Also bZ=0 by true F8, and the actual covector bw lies in M4 and annihilates this same Z, so

    μ₂=Q(θ) μ₁,     μ₃=Q(θ)² μ₁.

Thus the raw θ weights have exactly the first four amplitude moments of two **formal** atoms of weights β⁰_θ and μ₁/Q(θ) at amplitudes 0 and Q(θ). The second mass is nonzero by μ₁=B q_pool,θ and the sharp q support. This is not a collapse of the three or four actual raw amplitudes.

Outside θ the literal binary profiles separate head, mask and clean groups in B∞ on each block. Pairing bw with their actual indicators, the ordinary head mass at each such head is B q_pool/Q(c); the regular clean masses are β⁰ by §3. At θ, by the μ₀ formula, the **numeric** ordinary mass is likewise the sum β⁰_θ+B q_pool,θ/Q(θ). Thus the complete numeric ordinary measure is the fixed ordinary weights on all omitted G roots and literal terminal, plus the sharp head correction γ/[Q(c)K′(c)] on the m head labels, where γ=Bη≠0. Comparing with the same true fixed Lobatto quadrature and using leading Lagrange interpolation on the mutually distinct head and Q-root labels gives

    K(b)=−γ/[β⁰_b Q′(b)]    at every fixed root b of Q.

Indeed their joint denominator KQ has degree m+d_Q, and the sum of all corresponding simple interpolation residues of any scalar polynomial of degree at most m+d_Q−2 is zero. Fixed degree-at-most-(d_Q−1) cardinals suffice to identify the remaining positive ordinary masses, within the paid accuracy. These residues do not replace raw stage weights on the anomalous θ block.

The required proper-clock charts now have d_Q=3,4,5 fixed simple divisor choices with θ among the omitted proper roots. The endpoint θ=0 with μ=0 also satisfies all these conclusions, whereas θ=0 with μ≠0 has only the earlier scalar-line reduction. Nothing here claims the active square is impossible as a whole.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The replay pins the original mathematical flag input; no new finite arithmetic or Lean theorem is needed for this structural packet.
