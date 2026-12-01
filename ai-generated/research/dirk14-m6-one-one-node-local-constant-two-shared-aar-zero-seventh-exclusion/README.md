# Original real DIRK14 M6 (1,1), two shared roots: no pure zero seventh after six weighted heads

**Exact scope.** In an original real ordinary lower triangular width-19 order-14 tableau with full E11 and M6 double gain, restrict to the node-local constant-forward (1,1) [cleanless two-shared chart](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md), j=2. In either actual retained orientation assume two distinct proper marks are followed by four nonzero-clock weighted regulars. Its seventh cannot be a pure head at numeric zero. The proof keeps the actual seventh diagonal as an arbitrary unknown throughout. It neither uses nor implies the separate rank-one constraint for a genuinely weighted seventh.

## 1. The earlier genuine weighted diagonal and the independent pure condition

Use the literal class chronology, genuine grade-six pure bands and true weighted-sixth theorem of the [weighted sixth packet](../dirk14-m6-one-one-node-local-constant-two-shared-aar-weighted-sixth-diagonal/README.md). In the true compensated chosen bank the six weighted clocks t_i are nonzero, distinct, with signed β_i, ρ_i=R_i/β_i both nonzero. The marks are a,b and the true regular third z=−ab(a+b)/(a²+b²−4ab). On a,b,z the measured ratios are φ=I[x(x−a)(x−b)] from the [actual AAR reads](../dirk14-m6-one-one-node-local-constant-two-shared-aar-weighted-fourth/README.md). Neither bank evaluates a fictitious regular ratio at an active pole. The inverse β is the actual ordinary **class sum**, not a fixed Lobatto weight. The actual seventh candidate is a distinct physical head at numeric zero; the real causal same-clock shear makes β=0, R≠0 at that row. Denote its actual diagonal by Δ. No assumption Δ=0 is made. The original weighted sixth v=t₆ has δ₆=0 by the earlier weighted theorem, not by any pure coordinate trick.

Let h₆=∏_{i≤6}(x−t_i), u_i=1/[ρ_i h₆′(t_i)], and N_j=Σ_i u_i t_i^j. The earlier packet gives the genuine paid leading relation

    (1/(k+2)−κ) N_{k+2}=−κ v N_{k+1},     k=0,…,5,  κ≠0.

It uses the zero sixth diagonal and matching the first five through original grade six. This is a leading coefficient on **six weighted rows**. We now obtain an independent pure evaluation, with its actual diagonal term intact.

For Q∈P3 choose p=x S with S∈P5 matching p(t_i)=ρ_i Q(t_i) on **all six** weighted clocks (unique anchored interpolation, since t_i≠0). The two actual inputs βp and R Q are grade≤6, and their difference vanishes through those six. At the pure seventh the difference is −R₇ Q(0), so its actual advance equals −Δ R₇ Q(0). The true paid βIp + R·P4 error therefore gives a quartic-or-less fitting (Ip)(t_i)/ρ_i at six weighted sites whose value at zero is exactly Δ Q(0), not zero unless so earned. Lagrange evaluation at zero on the six sites uses coefficients −h₆(0)/[t_i h₆′(t_i)], whence

    Σ_i (u_i/t_i)(Ip)(t_i) = −Δ Q(0)/h₆(0).

The same Lagrange evaluation of Q itself gives Q(0)=−h₆(0) Σ_i u_i S(t_i), because Q(t_i)=t_i S(t_i)/ρ_i. Thus the linear functional

    S ↦ Σ_i (u_i/t_i) I[x S](t_i) − Δ Σ_i u_i S(t_i)

annihilates all vectors S(t_i)=ρ_i Q(t_i)/t_i, Q∈P3. Evaluation of S∈P5 on six distinct nodes is invertible. The annihilator of P3 on six nodes is exactly the two-dimensional span of 1/h₆′ and x/h₆′, by Lagrange and Vandermonde. Hence the representation of this functional on the six sites has weights u_i t_i (A+B t_i), for real A,B. On S=x^k this gives the second independent relation

    (1/(k+2)−A) N_{k+1}=Δ N_k+B N_{k+2},    k=0,…,5.

These equations never divide by a raw ordinary weight or by the pure scalar column.

## 2. Exact moment-prefix argument

Write U_k=1/(k+2). Since κ v≠0, the first relation implies that a zero N_{k+2} forces the preceding N_{k+1}=0. Thus within N₁,…,N₇ the zeros form an initial prefix, and its first live index ℓ is at most six by Vandermonde on six consecutive powers (all t_i,u_i are nonzero). In particular all moments after that index through seven are nonzero.

For k=1,…,5 the preceding first relation gives (U_{k−1}−κ)N_{k+1}=−κ v N_k. Substitute N_k using only κ v≠0 into the second relation, multiply by U_k−κ, and use the current first relation. Using U_{k−1}=U_k/(1−U_k) shows that each live N_{k+1} forces a zero of the following fixed cubic in U=U_k:

    (U−κ)[(1−U)(U−A)+Δ (U−κ(1−U))/(κ v)]
         + B κ v (1−U).

Its top coefficient is −1; lower terms, including any choice of Δ, cannot cancel it. The five U_k for k=1,…,5 are distinct with 1−U_k nonzero. So at most three of N₂,…,N₆ are live, forcing ℓ≥4. At k=ℓ−2 the first relation gives κ=1/ℓ and the second gives B=0 (both N_{ℓ−1},N_{ℓ−2} zero, N_ℓ live). At k=ℓ−1 the second then says A=1/(ℓ+1). For k≥ℓ with k≤5, the adjacent live pair and the two equations force

    Δ/(κ v) = −ℓ(k+1)/[(ℓ+1)(k+2)].

This comparison uses k+1−ℓ≠0 and a genuinely live N_{k+1}; it does not assume Δ nonzero first. At ℓ=4 both k=4 and k=5 are possible and give different numbers, contradiction. Only ℓ=5 or ℓ=6 could remain.

## 3. Both remaining supports violate the literal early reciprocal data

On the six weighted nodes put d_i=t_i u_i=t_i/[ρ_i h₆′(t_i)]. Its moments through degree five are N₁,…,N₆.

* At ℓ=6 these have only their highest coefficient functional nonzero, so Lagrange interpolation gives t_i/ρ_i=N₆ constant. This contradicts the first two literal φ ratios because the difference of their twelvefold values φ(a)/a and φ(b)/b is −(a−b)(a²−ab+b²), nonzero over the reals for distinct proper a,b.
* At ℓ=5 the only nonzero degrees of this functional on P5 are 4 and 5, with values N₅ and N₆. Evaluating on the six Lagrange basis polynomials gives

      t_i/ρ_i = N₅ (t_i+[x⁵]h₆)+N₆,

  since those are the degree-four and degree-five coefficients of h₆(x)/(x−t_i). Thus t/φ(t) must be affine on the three actual clocks a,b,z. These genuine fixed data are not affine.

The last gate is the same mathematical three-value obstruction as in the pure-sixth analysis, but the included standard-library replay separately checks divided differences and clears all three primitive denominators explicitly. On all fifteen unordered proper fixed pairs at each of 1237, 202751, 202987 the affine test is nonzero. The monic D/429 and all its simple distinct proper reductions are reconstructed; the rational third and all φ denominators are verified units. A characteristic-zero zero would specialize to one of these rejected fixed cases. No unknown later clock, raw weight, pole, or actual diagonal is reduced. The leading cubic and actual moment-zero prefix already handled all other singular alternatives.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

No native Lean theorem or unrestricted stage-bound claim. Only the pure numeric-zero seventh is excluded; an actual weighted seventh is separate.
