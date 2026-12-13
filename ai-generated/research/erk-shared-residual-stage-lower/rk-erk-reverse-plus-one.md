# An extra stage by reversing the defect argument

This strengthens the ordinary case of rk-erk-asymmetric-cut.md, using the local lemma in rk-erk-twojump.md. The written argument was independently reviewed. It is not a Lean theorem.

**Statement.** For ordinary denominator-cleared rooted order p≥14, a strictly explicit Runge–Kutta method over a nonzero commutative unital ring has

    s ≥ 2p−5 + Σ_{3≤k≤floor(√((p+2)/8))}(p+4−8k²) = B(p)+1.

Work over a field with p! nonzero; passage to any maximal-ideal quotient gives the ring conclusion. Truncate at t, the last stage with L_t≠0, where L=bᵀ. Strictness preserves all rooted conditions, so from now on s=t. Write c=A1, C=diag(c), y=1−c, Y=I−C. The forward spaces E_j,F_j are the full rooted ones in the asymmetric argument.

## The two cases

Write h₁=LA−LY, h₂=2LYA−LY², V₀=span(h₁), and
V_{i+1}=V_i+V_i A+V_i Y+span(h₂).

If h₁≠0, the already established V₃ argument gives at least four reverse dimensions, not just three; this proves B(p)+1 immediately. For the remainder assume h₁=0. Its last entry is −L_t y_t by strictness, so y_t=0. We do not assume any other L_i is nonzero.

## Backward pairs

Generate pairs (w,Q) of rows and polynomials in y from (L,1) by linear span, nesting, and two degree-one operations

    (w,Q) ↦ (wY, yQ),        (w,Q) ↦ (wA, J_y Q),

where J_y is the ordinary polynomial primitive based at 0. The budget counts operations along a word, not the actual degree after cancellation. Let D_k be all rows paired with zero through grade k. Every pair through grade k satisfies w_t=L_t Q(0): multiplication by Y vanishes at t and the last column of A is zero.

For a backward pair (w,Q) of grade k and a forward pair (v,P) of grade j with k+j≤p−1,

    wv = ∫₀¹ Q(1−x) P(x) dx.

Indeed k=0 is ordinary order. For (wY,yQ), use (Yv,(1−x)P) on the forward side, available at grade j+1. For (wA,J_y Q), use (Av,J_x P) on the forward side, then integrate by parts:

    ∫₀¹ Q(1−x) (J_x P)(x) dx = ∫₀¹ (J_y Q)(1−x) P(x) dx.

The boundary product (J_y Q)(1−x)(J_x P)(x) vanishes at both ends. For the induction step the old Q has degree ≤k−1 and P has degree ≤j, so this product has degree ≤k+j+1≤p. All needed denominators are therefore field units. In particular D_k annihilates E_{p−1−k}.

Now h₁∈D₁ by J_y 1=y; h₂∈D₂ by 2J_y y=y². Right multiplication by A or Y costs one grade. Thus V_i⊆D_{i+1}, including **V₄⊆D₅** (h₁ followed by ≤4 letters, h₂ followed by ≤3). Strict growth through V₄ follows by the same plateau test as in the asymmetric argument: a plateau would force LY into V_i, impossible since V_i kills 1 while LY1=1/2. Here V₀=0, so dim D₅≥dim V₄≥4.

## Weighted columns and the local lemma

Reverse coordinates using the permutation matrix R with R²=I; let

    T=R Aᵀ R,   z=R y,   Z=diag(z),   g=R Lᵀ/L_t,
    U={R wᵀ:w∈D₅},   V={R wᵀ:w∈D₆},
    H(P)=g ⊙ P(z) = R (L P(Y))ᵀ/L_t.

Then T is strictly lower triangular. Since D₅,D₆ vanish at t, U,V vanish at their first coordinate. Also g₁=1, z₁=0, hence H(P)₁=P(0). We do not replace z by T1, or conjugate by a diagonal of weights. The operations give TU,ZU⊆V and, for degree P≤5,

    H(yP)=Z H(P),
    H(J_y P)−T H(P) = R [L (J_yP)(Y)−L P(Y) A]ᵀ / L_t ∈ V.

Indeed the two unscaled rows in brackets represent the same polynomial J_yP through grade ≤6, so their difference belongs to D₆. Both terms are scaled by the same nonzero L_t.

If H(P)∈U with degree P≤6, then L P(Y)∈D₅. The backward pair (0,P) is therefore available through grade 6, since (L P(Y),P) has grade ≤6. The last coordinate gives P(0)=0, so write P=yQ with degree Q≤5. Pair with the forward profiles ((1−c)^a,(1−x)^a), a=0,…,5; these cost ≤5, so 6+5≤p−1. The anchored matrix (1/(a+b+2))_{0≤a,b≤5} is invertible since 12!≠0. Hence P=0.

For clarity the extension of the local lemma does not need z=T1. In its chronological elimination π,ι for U write H(P)=ιπH(P)+w with w∈U. On retained coordinates Z₀=πZι is diagonal and B=πTι is strictly lower triangular. Put L₀(P)=πH(P). Then

    L₀(yP)−Z₀L₀(P)=πZw,
    L₀(J_yP)−B L₀(P)=π[H(J_yP)−T H(P)+T w].

Thus both residuals belong to the same πV, rank on degrees ≤6 is seven, and the first row is evaluation at zero. These are exactly the hypotheses used after chronological elimination in rk-erk-twojump.md. Its seven-row recurrence proof now gives dim D₆≥dim D₅+2≥6. This works even if some entries of g vanish.

## Count

D₆ annihilates E_{p−7}. Forward separation at j=p−7, d=7 is valid because max(p−7,7)+7=p for p≥14. Hence E_{p−7} contains eight polynomial dimensions in addition to F_{p−7}. Its increments j=5,…,p−8 number p−12, each worth at least two. Every extra layer k≥3 in the asymmetric argument is retained: its last contributing j=p−4k²+1≤p−35. Therefore

    s ≥ 6 + 8 + 5 + 2(p−12) + Σ_{k≥3,8k²≤p+2}(p+4−8k²) = B(p)+1.

At p=14 the cut is j=7, includes exactly two increments, and yields 23 stages. This argument does not supply the extra stage at p=12 or 13. It is ordinary-only: the shifted weight m>0 changes the backward primitive. In particular one cannot substitute a general L of β-weight m into the ordinary pairing proof.
