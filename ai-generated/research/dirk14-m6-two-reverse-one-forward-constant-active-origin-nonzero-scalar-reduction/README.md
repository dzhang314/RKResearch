# Original real DIRK14 M6: a nonzero shifted scalar at the anomalous origin forces a quadratic terminal quotient

**Necessary structure, not an exclusion of this remaining branch.** Take the original real, ordinary lower triangular, width-19 order-14 full-E11 M6 gain with (k,z)=(2,1), nonzero numerical q pools, f5=3, constant forward factor and a nonzero q coefficient of bw. Assume the genuine e-square is active at numeric zero and the grade-nine scalar coefficient μ of L₅−L₇ is nonzero. Then the actual terminal polynomial S=xT has deg T=2, the actual shifted-square head polynomial Q has degree five, and every common proper root of the fixed D and T is a two-amplitude head block. In particular both possible cubic T cases are impossible. We identify the exact head hull and the four original ordinary amplitude moments at zero. The quadratic T case is **not** excluded here.

Use only §1 of the [active-square structure](../dirk14-m6-two-reverse-one-forward-constant-active-esquare-structure/README.md) before it assumes μ=0. Write B≠0 for the q coefficient of bw, so numerically the pooled bw is B times the q pool. Numerically pooled quantities are on clock labels, with no chronological or individual-weight substitution. Let H be the true cubic mask at σ≠0, G=xD, and D=L₇′/56. The literal terminal identity e_s=G(c)+u_s+wS(c), deg S≤4, has S(0)=0; put S=xT. The actual (C−0)w² has model μ(L₅−L₇) plus the mask and head, the head multiplier is xQ with deg Q≤5, and

    V(x)=(L₅(x)−L₇(x))/x,   deg V=6.

Thus at each nonzero unmasked nonterminal row, the two **actual** equations are

    D(c)+w T(c)=0,     w²=Q(c)w+μ V(c).

The second also applies at the literal terminal with w=0, since V(1)=0. At every proper D root, V is nonzero by the fixed Legendre identity (or the exact rational checks below).

## 1. Original trace and multiplicity count

A nonzero unmasked preterminal row cannot have w=0: it would have to be a proper root of D by the terminal identity (D(1)=1), where the square equation with μ≠0 forbids w=0. A head label is a numeric clock where at least one raw w is nonzero. Numeric zero is a head label with at least three raw distinct amplitudes, including the literal origin amplitude zero. The true clock-invariant B∞ has local trace spanned by 1,H,w. Apart from that origin block (rank two) and the literal terminal (its separate unit independent of any common-clock head, even at 1), there are only heads and mask rows. At an off-zero headed block with T nonzero, the unmasked w is single-valued. Off zero, T can vanish on an unmasked preterminal row only at a common proper root of D and T; there, the square permits at most two values, both nonzero. Let j be the number of such labels where both distinct amplitudes actually occur. Exactly those give one extra local scalar direction besides the head. The mask contributes one independently wherever σ lies. Thus if m is the number of all head labels,

    17=dim B∞=1+m+2+j,     m=14−j.

The all-zero T case is already impossible: all nonzero head labels would be among at most the six fixed proper D roots, whereas the nonzero numerical q measure needs at least eleven labels by its true P₉ moments and is supported on head labels by the bw relation. Let d_T=deg T and d_Q=deg Q for nonzero polynomials, and give a zero polynomial degree minus infinity. Put J=gcd(D,T) monic, r=deg J, and let p count its roots that are actual head labels. J has simple proper roots, and j≤p≤r≤3.

Eliminating the actual w from the two equations gives at every nonzero head label (including common roots)

    E=D²+D T Q−μ V T²=0.

E is nonzero because at any of the six proper D roots not shared by T its value is −μ V T²≠0. Every one of the r shared roots occurs with multiplicity at least two in E whether or not it is physically present. The number of distinct nonzero head labels that are not common roots is m−1−p. Therefore

    13+(r−j)+(r−p) ≤ deg E ≤ max(12,6+d_T+d_Q).

In particular (d_T,d_Q) is one of (2,5), (3,4), (3,5).

## 2. Two paid q measures and a separate ordinary measure

Let K be the monic hull of all m head labels, including zero. Use the numerical q and qw measures (the latter is the pooled pointwise raw product). Both are supported there: for q use its proportionality to pooled bw, and for qw use its definition. By the original bounds q kills P₉ and qw kills P₆. Thus their exact simple-pole numerators at K are polynomials A_q and B_q:

    q_pool(t)=A_q(t)/K′(t),     (qw)_pool(t)=B_q(t)/K′(t),
    deg A_q≤3−j,               deg B_q≤6−j.

This uses Vandermonde and simple interpolation on all head labels, even where a particular numerator happens to vanish. A_q is nonzero. To compare these measures at *all* labels, not only away from poles, take

    Φ=D(c)+w T(c)+u_s/σ,         C Φ=e_s.

This is a true E6 vector: deg D=6 and wT lies in original wP₃⊂F6. Its support is numeric zero plus the literal terminal, where its value equals one. Now q annihilates Φ and the mask, has zero literal terminal coordinate, and hence pairs to zero at numeric zero as well. On any nonzero clock its pairing with Φ is already zero, as is its mask contribution. Thus D q_pool+T(qw)_pool=0 on every label, including zero and roots of T. After multiplying by K′, the degree is at most 9−j < m, so the numerator comparison is an exact polynomial identity. Define D₀=D/J and T₀=T/J; these are coprime. Then

    A_q=T₀ U,      B_q=−D₀ U,      U≠0,     deg U≤r−j.

For the separate ordinary measure, bΦ is the integral of D, and b CΦ=b_s is the integral of xD. Since L₇(1)=1 and L₇(0)=−1, those integrals are 1/28 and 1/56 (the latter uses ∫L₇=0). Hence the pooled ordinary Φ mass at both endpoint clocks is 1/56, and is zero on other labels. On any label the mask piece in Φ has b sum zero, and the pooled bw is B times the q pool. Thus

    D(t)b_pool(t)+B T(t)q_pool(t)=(δ₀(t)+δ₁(t))/56.

Subtract the exact fixed eight-node Lobatto measure from the ordinary numerical one, and call the resulting signed measure ν. It kills P₁₃. All its possible support is the m head labels, together with the six fixed proper D roots not already there. Indeed on other labels the only possible weights are at a pure mask (whose sum is zero) or at the single terminal (with mass 1/56 if not sharing a head). The origin is included in K. Let J_p be the monic hull of the p actual common-head D roots, and D_p=D/J_p. Then K and D_p have distinct, disjoint roots. A Vandermonde numerator W_ν with denominator (K D_p)′ has degree at most m+6−p−15=5−j−p. This degree cannot be negative: ν is nonzero due to the positive fixed ordinary mass at any omitted D root, of which at least three exist.

For each head label not a root of J_p, D is nonzero there, including at zero and any numeric-one head. Its exact actual ν is −B T q_pool/D; the endpoint β masses were subtracted. Hence W_ν(t)=−B(T/J_p)(t)A_q(t) at m−p distinct labels. The right side has degree at most 6−j−p, and the left at most 5−j−p. Therefore this is a **polynomial identity**. Comparing actual degrees now gives

    2d_T−r+deg U ≤ 5−j.

Neither comparison requires nonzero q pool at every head, nor any assumption about individual ordinary signs.

## 3. Both cubic terminal quotients are impossible

If (d_T,d_Q)=(3,4), E has degree exactly 13 because the term D T Q has that degree and the others degree at most 12. Its root/multiplicity inequality gives r=j=p. But the ordinary bound would then require 6−r+deg U≤5−r, impossible.

If (d_T,d_Q)=(3,5), E has degree exactly 14, so (r−j)+(r−p)≤1. The ordinary bound requires r−j≥1+deg U. Consequently r−j=1, p=r, and U is a nonzero constant. Exactly one shared proper root t is physically headed but has only one actual nonzero unmasked amplitude a. The mask q sum is zero, so (qw)_pool(t)=a q_pool(t). Since D₀(t)≠0 and U≠0, the formula for B_q makes (qw)_pool(t) nonzero; then T₀(t)≠0 and a=−D₀(t)/T₀(t). Apply the *actual* square equation to that amplitude. It implies that t is a root of

    Π=E/J² = D₀²+D₀ T₀ Q−μ V T₀².

The same polynomial already vanishes at all m−1−r=14−2r distinct nonzero head labels not among the shared roots. Adding t gives 15−2r distinct roots of this nonzero degree-(14−2r) polynomial, impossible. This last step includes an inactive cancelled denominator as well: T₀(t)=0 was already ruled out by its true nonzero qw reading, not divided away.

## 4. Exact remaining quadratic hull and actual origin moments

It remains necessary that (d_T,d_Q)=(2,5). Then deg E=13 forces r=j=p and all r shared proper roots actually have both amplitudes. Here r≤2, U=η≠0 is a constant, and the polynomial Π in §3 has degree 13−2r, exactly the number m−1−r of actual nonzero head labels not in J. They exhaust its roots and are simple. In particular Π(0)≠0 and Π is disjoint from J. Write L=lc Π and Γ=Bη. The monic full head hull and signed ordinary numerator are

    K=x J Π/L,       W_ν=−Γ T₀²     [denominator (K D₀)′].

At any omitted fixed root b of D (so D₀(b)=0), the actual ν_b equals minus its fixed positive Lobatto mass β⁰_b. In that formula K(b)=b J(b)Π(b)/L and Π(b)=−μ V(b)T₀(b)², with T₀(b)≠0 by coprimality. Thus exact cancellation gives

    Γ L=−μ β⁰_b b V(b)D′(b)=−13 μ/84.

The last fixed equality can be checked over the rational polynomial ring, not in a split residue or by numerical approximation. At the proper D roots,
L₅−L₇=−(26/3)x(1−x)L₇ and x(1−x)D′=−L₇. Also the fixed cardinal weights are β⁰_b=1/(56 L₇(b)²). The included independent Fraction replay reconstructs the polynomials by binomial coefficients, verifies the Legendre recurrence and both congruences, and checks the weight formula directly by integrating the monic-hull cardinal synthetic quotient modulo D. It also checks β⁰₀=β⁰₁=1/56 separately; it does not involve any unknown tableau parameter.

Write m_i for the actual ordinary signed raw w-amplitude moments at clock zero (i=0,1,2,3). The ordinary ν and the q numerators give

    m₀=1/56−Γ T₀(0)²/[D₀(0)K′(0)],
    m₁=Γ T₀(0)/K′(0),       m₂=−Γ D₀(0)/K′(0).

The second and third of these are actual raw moments because the localized d,e kill 1 and w, so pooling bw and then (bw)w gives B q_pool and B(qw)_pool. In particular m₂≠0 even if T₀(0)=0. For m₃, at any nonzero clock the raw w³ moment is Q times the w² moment plus μ V times the w moment; this follows by multiplying the actual square by w and also holds on zero-w mask and terminal rows. The actual total moment b w³=0 by the true grade twelve. The total of Q times the w² moments plus μ V times the w moments is likewise zero by the genuine qw and q polynomial moments (deg Q=5, deg V=6). Therefore the difference at numeric zero vanishes too:

    m₃=Q(0)m₂+μ V(0)m₁.

None of these equations identify individual w amplitudes. The shifted-square scalar line is necessarily detectable at the origin in the lower ordinary moment:

    m₂−Q(0)m₁−μ V(0)m₀ = (13/21) μ ≠0,
    m₀ m₂−m₁² = m₂/56 ≠0.

Indeed the first left side is −Γ Π(0)/[D₀(0)K′(0)]−μ V(0)/56=−Γ L−μ V(0)/56, and V(0)=−26. The second follows directly from the first three raw moments above. The calculation leaves a genuine anomalous origin, not a coordinate-algebra collapse or a whole constant-chart exclusion.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The replay verifies the structural input and all stated fixed scalar identities in characteristic zero. No Lean theorem, real-root claim for an arbitrary choice of T,Q, or unrestricted stage bound is asserted.
