# Original real DIRK14 M6 (1,1), two shared roots: no seven weighted heads after an AAR start

**Exact scope.** In an original real ordinary lower triangular width-19 order-14 tableau, full E11 and M6 double gain, restrict to the node-local constant-forward (1,1) [cleanless two-shared chart](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md), j=2. In either actual retained orientation the first seven heads cannot all be nonzero-clock weighted with its first two the proper marks and next five regular. This closes the previously necessary rank-one weighted-seventh residual, retaining the actual nonzero seventh diagonal. No conclusion about other original starts or the unrestricted bound is asserted.

## 1. The actual seventh advance gives a second signed recurrence

Use the [literal weighted sixth theorem](../dirk14-m6-one-one-node-local-constant-two-shared-aar-weighted-sixth-diagonal/README.md) and [necessary seven-weighted rank theorem](../dirk14-m6-one-one-node-local-constant-two-shared-aar-seven-weighted-rank-one/README.md). In the true compensated bank use scalar x, triangular T, actual scalar source β, and genuine low head R. The seven actual weighted clocks t_i are distinct and nonzero, with β_i and ρ_i=R_i/β_i both nonzero. In reverse β is the true signed ordinary class sum, not the fixed Lobatto mass; the unique physical duplicate keeps its earlier-forward representative. No raw row is interchanged in the proof. Write v=t₆,w=t₇, so v≠w, and Δ=δ₇≠0. In the actual bank δ₆=0, the compensated adjacent T₇₆≠0, and the two actual mismatch rows have rank one. The argument below uses the seventh advance with Δ retained, not a zero-diagonal substitution.

Let h₅,h₆,h₇ be the monic respective weighted hulls in literal order. Set u_i=1/[ρ_i h₇′(t_i)], N_j=Σ_{i≤7} u_i t_i^j, and let

    M_j=Σ_{i≤6} t_i^j/[ρ_i h₆′(t_i)] = N_{j+1}−w N_j.

The equality follows from h₇=(x−w)h₆. Each of the first-six weights is nonzero. The true weighted-sixth theorem pays, for X=2,…,7,

    (X−λ) M_X=v X M_{X−1},       λ=1/κ≠0.

Here κ is its leading Lagrange scalar, shown nonzero there. This is a genuine six-point primitive using the actual zero **weighted** sixth diagonal.

For an independent weighted-seven relation choose p=x S of degree≤6 and Q∈P3 matching p(t_i)=ρ_i Q(t_i) only through the first five actual rows, with S∈P5. The true difference g=βp−R Q advances to zero through the sixth, since it vanishes before sixth and δ₆=0. At seventh the only possible entries give exactly T₇₆ g₆+Δ g₇. By the original paid pure strip the vector T g has model β I p+R E with deg E≤4, where I is integration from zero. Thus the first six values (Ip)(t_i)/ρ_i equal −E(t_i), while the seventh differs from −E(w) by (T₇₆ g₆+Δ g₇)/R₇. The leading coefficient of the seven weighted-value interpolant gives

    L(S)=Σ_i u_i I[x S](t_i)
        =[ c_v (v S(v)−ρ_v Q(v)) + c_w (w S(w)−ρ_w Q(w)) ]/h₇′(w),
    c_v=T₇₆ β_v/R₇,   c_w=Δ/ρ_w.

All of these are actual taps or amplitudes in the same bank. No opposite or weighted-row normalization is applied at an absent stage.

Subtract from L(S) the two direct S(v),S(w) terms. With S=h₅ and Q=0 the difference vanishes, hence it factors through evaluation on the old five sites. The remaining Q(v),Q(w) are known five-site Lagrange evaluations of Q∈P3. In those representing weights, subtract their specified Lagrange part: the residual row after multiplication by ρ_i/t_i annihilates P3 on five sites, so is κ₀/h₅′(t_i), by Vandermonde. More explicitly, for an old site t_i its Lagrange coefficient at v is h₅(v)/[(v−t_i)h₅′(t_i)], with the analogous coefficient at w. Using h₇=(x−v)(x−w)h₅, the resulting true representation for L through **all** seven sites is

    L(S)=Σ_i u_i t_i [κ₀(t_i−v)(t_i−w)+A(t_i−w)+B(t_i−v)] S(t_i),
    A=c_v ρ_v h₅(v)/h₇′(w),  B=c_w ρ_w h₅(w)/h₇′(w)=Δ/(w−v).

In particular at v and w this gives exactly the original direct coefficients c_v v/h₇′(w), c_w w/h₇′(w). This verifies the extension to every S∈P5 without pretending that evaluation on seven sites for that space is surjective.

On S=x^k, X=k+2, this reads

    N_X/X=κ₀(M_X−vM_{X−1})+A M_{X−1}
           +B[M_{X−1}+(w−v)N_{X−1}].

Apply the already paid weighted-six lead M_X/X=κ(M_X−v M_{X−1}) and N_X=wN_{X−1}+M_{X−1}. With K=A+B and α=κ₀/κ this simplifies to the independent true recurrence

    (w−Δ X) N_{X−1}=(K X−1) M_{X−1}+α M_X,       X=2,…,7.

The actual seventh diagonal is not inferred from a pure case or divided out in this derivation. No signed stage product beyond the original grade six/seven primitive is used.

## 2. A leading cubic, and the genuine identically-zero rational-shift case

Let ℓ be the first nonzero M_j for j≥1 in j≤6, which exists by Vandermonde on the six earlier sites (nonzero clocks and weights). Their recurrence shows zeros form a prefix of M₁,…,M₇: a zero M_X forces M_{X−1}=0 since v X≠0. Thus all M from ℓ onward through seven are live. If ℓ>1, the first equation at X=ℓ gives λ=ℓ.

Define the scalar polynomials in X

    P(X)=(K X−1)(X−λ)+α v X,
    Q₀(X)=(w−Δ X)(X−λ),
    Z(X)=[wP(X)+Q₀(X)]/X.

The last is polynomial of degree≤1 because the numerator has zero constant term. Multiplying the actual second recurrence by X−λ gives Q₀(X)N_{X−1}=P(X) M_{X−1} even at vanishing coefficients. Use the next such equation and N_X=wN_{X−1}+M_{X−1}; substitute (X−λ) M_X=v X M_{X−1}. For X=2,…,6 one obtains

    [v(w−Δ X)P(X+1) − Q₀(X+1) Z(X)] M_{X−1}=0.

This is cross multiplication and cancellation of just the fixed nonzero X; neither Q₀ value was divided by. The bracket is a polynomial F of degree≤3. If ℓ≤2 there are at least four live M₁,…,M₅ and hence F is **identically zero**, not merely low degree in a residue.

In this identity case f=P/Q₀ is a rational function satisfying

    (v X/(X−λ)) f(X+1)=w f(X)+1.

Since Δ≠0 the denominator has degree two and the numerator degree≤2. Its possible poles, including coincidences before cancellation, are the real values λ and w/Δ. At zero f(0)=−1/w. If all poles cancel, boundedness at infinity makes f constant and its value −1/w is incompatible with the identity since v≠0. Thus work with the actual nonempty pole set **after cancellation**. Its largest pole must be λ: at the largest pole the shifted function f(X+1) is regular and the only possible pole of its multiplier is λ. At one less than the smallest pole, f(X) is regular while f(X+1) has a pole. The multiplier could remove it only at its unique zero X=0; its possible pole at λ cannot help. Thus the smallest actual pole is 1. If there is one pole, λ=1. If there are two distinct poles, they are 1 and λ; at X=λ−1 the shifted pole must meet an actual pole there or the multiplier's zero. The latter gives λ=1, contrary to distinctness, hence λ−1=1 and λ=2. This covers movable pole cancellations, double collisions and pole-order losses without selecting a reduced root.

Both options fail already on the six-node signed moment functional, as exact characteristic-zero math:
* For λ=1 the recurrence gives M_j=M₁ j v^(j−1) for j=1,…,7, with M₁≠0. On degree≤7 **anchored polynomials** this is M₁ times first derivative at v. On xh₆ the actual six-node sum is zero, but its derivative v h₆′(v) is nonzero.
* For λ=2 one has M₁=0, M₂≠0, and M_j=(M₂/2)j(j−1)v^(j−2) for j=1,…,7. This is a nonzero second-derivative functional at v. Set g=xh₆, so g(v)=0, g′(v)≠0, and the zero actual sum gives g″(v)=0. For each i≤5 apply this moment identity to the anchored Lagrange polynomial g(x)/[t_i (x−t_i)h₆′(t_i)], which is one at t_i and zero at the other five live sites. Its second derivative at v is −2g′(v)/[t_i (v−t_i)² h₆′(t_i)]. The resulting true ratio on these sites is

      ρ_i/t_i = −(v−t_i)²/[M₂ g′(v)].

  In particular the three actual φ(t)/t at t=a,b,z must lie on a nonzero scalar square of an affine linear polynomial. Their unique quadratic interpolant has nonzero discriminant by the exact fixed gate below, impossible.

Evaluation of these degree-seven anchored polynomials refers only to the **already derived scalar moment numbers** M₁,…,M₇. It is not an unearned primitive advance of an original grade-seven input.

## 3. Excluding every other first-live index

We are left with ℓ∈{3,4,5,6}, so λ=ℓ. If ℓ≥4, at X=2 and X=3 both M_{X−1},M_X are zero and N₂=w N₁. The second true recurrence forces N₁=0, since w≠0 prevents both w−2Δ and w−3Δ from vanishing. Then N_j=0 for j≤ℓ. For any ℓ≥3 when N₁=0, at X=ℓ the second recurrence gives α=0, and at X=ℓ+1 it gives K=1/(ℓ+1). For ℓ=3 or 4 in this N₁=0 case use both X=ℓ+2 and X=ℓ+3, which are in range. At the first, N_{ℓ+1}=M_ℓ and M_{ℓ+1}=v(ℓ+1)M_ℓ, so Δ=(w−v)/(ℓ+2). At the second, use N_{ℓ+2}=[w+v(ℓ+1)]M_ℓ and M_{ℓ+2}=v²(ℓ+2)(ℓ+1)M_ℓ/2. The equation simplifies to

    [(ℓ+3)v−w][w+(ℓ+1)v]=v²(ℓ+2)²,

i.e. −(w−v)²=0. This contradicts two distinct actual weighted clocks.

If ℓ=5 or 6, apply Lagrange interpolation on the first six with weights t_i/[ρ_i h₆′(t_i)], whose moments on P5 are M₁,…,M₆. If ℓ=6 then t_i/ρ_i is the constant M₆; the values φ(a)/a and φ(b)/b are unequal, their twelvefold difference −(a−b)(a²−ab+b²) being nonzero for the actual distinct proper marks. If ℓ=5 then t_i/ρ_i=M₅(t_i+[x⁵]h₆)+M₆, an affine function on the true a,b,z. The fixed reciprocal gate rejects this.

It remains ℓ=3 and N₁≠0. At X=2 we get Δ=w/2. Put R₀=w/v≠0, and normalize moments by defining

    m_j=M_j/(M₃ v^(j−3)),    n_j=N_j/(M₃ v^(j−4)),   ξ=n₁.

Thus m_j=n_{j+1}−R₀ n_j and the normalized second recurrence has α replaced by vα and Δ by Δ/v=R₀/2. In particular m₁=m₂=0, (m₃,m₄,m₅,m₆)=(1,4,10,20), and n₂=R₀ξ,n₃=R₀²ξ,n₄=R₀³ξ+1,n₅=R₀⁴ξ+R₀+4. The equations at X=3,4 give vα=−R₀²ξ/2 and K=[1+R₀²(2−R₀)ξ]/4. Now the literal X=5,6 equations are

    R₀²(3R₀²−10R₀+10) ξ + (3R₀+2) = 0,
    R₀²(2R₀³−15R₀+20) ξ + (2R₀²+8R₀+5) = 0.

Their coefficient/constant determinant is exactly 10R₀², nonzero. The replay independently checks this integer polynomial coefficient identity. There is no division by either individual coefficient of ξ and no possible singular or infinite parameter was discarded.

## 4. The tiny fixed-label replay

By the [actual AAR profile](../dirk14-m6-one-one-node-local-constant-two-shared-aar-weighted-fourth/README.md), the first three reads are precisely ρ=φ=I[x(x−a)(x−b)], z=−ab(a+b)/(a²+b²−4ab), with a,b distinct proper roots of D. At each of 1237, 202751, 202987 the monic fixed D/429 has six distinct proper residue roots, and their multiplication and all fixed denominators are checked. The replay covers all fifteen unordered mark pairs, since the three **already paid** scalar profiles are symmetric in the listing of a,b. It computes the discriminant of the unique quadratic through φ(t)/t at t=a,b,z, with independent Lagrange and divided-difference calculations. It similarly checks nonaffinity of the actual reciprocal t/φ(t), with separately cleared denominators. Both gates are always nonzero at each complete prime. Their actual characteristic-zero vanishing would specialize to a false fixed equality. No unknown stage abscissa, movable pole, raw weight or true Δ is reduced; the entire moment case split and its pole analysis are exact over the original reals.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

No native Lean theorem or unrestricted DIRK14 stage result is asserted.
