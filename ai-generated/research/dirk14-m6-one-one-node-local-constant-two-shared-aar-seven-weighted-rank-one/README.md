# Original real DIRK14 M6 (1,1), two shared roots: exactly one mismatch direction through seven weighted heads

**Exact scope.** Take a real ordinary lower triangular width-19 order-14 tableau with full E11 and M6 double gain in the node-local constant-forward (1,1) [cleanless two-shared chart](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md), j=2. In either actual orientation assume its first two heads are distinct proper marks and its next **five** heads are all genuine nonzero-clock weighted regulars. The physical two-row mismatch of the two anchored grade-five inputs defined below has rank exactly one. The sixth retained physical diagonal is zero, but the seventh diagonal and the true compensated adjacent tap are nonzero. This is a necessary restriction, not an exclusion. It does not apply to a pure numeric-zero seventh.

## 1. A rank-two mismatch forces three actual zero entries

Use the literal chronology, true bands and anchored mismatch construction of the [weighted sixth theorem](../dirk14-m6-one-one-node-local-constant-two-shared-aar-weighted-sixth-diagonal/README.md). The seven weighted clocks t₁,…,t₇ are distinct nonzero in their actual chronological bank, with the first five followed by v=t₆ and w=t₇. Signed β_i and ρ_i=R_i/β_i are nonzero, including in the reflected bank where β is the actual ordinary class sum. Use T for the genuine compensated triangular advance and its diagonal δ_i. For Q∈P1 let p_Q of degree≤5 have zero at the initialized anchor and p_Q(t_i)=ρ_i Q(t_i) through the **first five**. Set g_Q=βp_Q−R Q, and let

    M: Q ↦ ((g_Q)_6, (g_Q)_7).

These are the two actual scalar-weighted mismatches, not formal divided-difference evaluations from a swapped tableau. We know K g_Q=0 for K=C T−T C−T², and δ₆=0 by the earlier true grade-five argument. Since both v,w are new nonzero weighted clocks, the same nonzero leading coefficient d of p_1 gives p_x−x p_1=−d x h₅; neither individual row functional of M can vanish.

At row seven the exact K equation is

    ((w−v)−δ₇) T₇₆ (g_Q)_6 − δ₇² (g_Q)_7=0.

Indeed all input rows strictly before sixth vanish; T g_Q also vanishes at sixth by the zero diagonal there. The commutator uses only the two indicated actual lower triangular taps and the two diagonal terms. If M had rank two, then δ₇=0 and T₇₆=0 since w≠v. Also, **independently of rank**, δ₇=0 would imply T₇₆=0 because the sixth row functional is nonzero.

## 2. The genuine seven-weighted grade-six contradiction if those entries vanish

Suppose δ₆=δ₇=T₇₆=0. Let p=x S with S∈P5 and Q arbitrary in P3 with p(t_i)=ρ_i Q(t_i) through the first five. The actual grade-six difference βp−R Q has all earlier inputs zero, including the clean initialized anchor. At sixth its only possible present entrance is killed by δ₆. At seventh the only possibly nonzero inputs are those of the two rows 6,7, and both taps from them, T₇₆ and δ₇, are zero. Thus its actual advance is zero through all seven, even though p,Q need not match on either of those later rows. The paid grade-seven pure strip then says (Ip)(t_i)/ρ_i fits one polynomial of degree≤4 on the actual seven weighted labels. No pure seventh or diagonal from a pure theorem has entered this inference.

Let h₇ be their monic hull, u_i=1/[ρ_i h₇′(t_i)], and N_j=Σ_{i≤7}u_i t_i^j. Taking both the leading coefficient of that fitted polynomial and the leading coefficient after multiplying it by x gives

    L_e(S)=Σ_i u_i t_i^e I[x S](t_i)=0,  e=0,1.

These two are the genuine degree-six Lagrange tests of polynomials of degrees≤4 and ≤5 on seven nodes. Taking S=h₅ and Q=0 makes each L_e descend to evaluation at the first five. Its representing row on those five annihilates all Q∈P3 after multiplication by ρ_i/t_i, as before. Thus its true weights are κ_e t_i/[ρ_i h₅′(t_i)]=κ_e u_i t_i(t_i−v)(t_i−w) on those five. The last expression also vanishes at v,w. On S=x^k, k=0,…,5, we obtain two exact signed equations with the same bracket:

    N_{k+2}/(k+2) = κ₀ [N_{k+3}−(v+w)N_{k+2}+vw N_{k+1}],
    N_{k+3}/(k+2) = κ₁ [N_{k+3}−(v+w)N_{k+2}+vw N_{k+1}].

Seven consecutive moments N_j cannot all vanish: every t_i and u_i is nonzero, and the seven-label Vandermonde is invertible.

* If κ₀=κ₁=0, N₂,…,N₈ all vanish.
* If κ₀=0 and κ₁≠0, the first equation gives N₂,…,N₇=0. The second at k=0 then gives N₁=0 since vw≠0.
* If κ₁=0 and κ₀≠0, the second equation gives N₃,…,N₈=0. The first at k=1 gives N₂=0.
* Otherwise with r=κ₁/κ₀≠0, cross-multiplication gives N_{j+1}=r N_j for every j=2,…,7. If even **one** of N₂,…,N₈ were zero, all seven would be zero. Hence all are nonzero. For k=1,…,5 the first equation reduces to 1/(k+2)=κ₀[r−(v+w)+vw/r], independent of k, a contradiction.

Thus three literal zero entries are impossible. In particular M cannot have rank two and cannot have rank zero because its two row functionals are nonzero. It has rank exactly one. Also δ₇ cannot be zero, by the implication in §1. If (g_Q)_7=η(g_Q)_6 is their unique proportionality, then η≠0 and the exact equation now reads

    ((w−v)−δ₇) T₇₆ = η δ₇² ≠ 0.

Thus the compensated adjacent tap is nonzero and so is its displayed factor. No statement here forces the two later rows to be equal or identifies their actual ordinary weights. This is strictly a weighted seven-head constraint.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The replay verifies the canonical inputs. No unrestricted stage claim or new Lean theorem is made.
