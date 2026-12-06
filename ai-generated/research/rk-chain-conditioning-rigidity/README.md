# Chain conditioning rigidity and bounded-row robustness

The [near-minimum chain counterexamples](../erk-bounded-abscissa-chain-conditioning-falsification) do not contradict an exact converse: at an exact minimum the chain condition numbers control all trees. There is also a uniform quantitative version when the absolute row sums stay bounded.

**Theorem.** Let a real RK tableau satisfy the conditions through order p, and let κ_t be the actual componentwise relative coefficient condition number of the normalized elementary weight for tree t. Write κ_n for the n-vertex chain, and put

    M = max_i ∑_j |a_ij|,
    δ_n = (κ_n−n)/(2 n!).

For any rooted tree t of n≤p vertices and leaf depths r_l (number of edges from root to leaf),

    κ_t−n ≤ 2 n t! ∑_l ∑_{j=0}^{r_l}
                       ((r_l+1)!/(j+1)!) M^(n−1−j) δ_{j+1}.

Consequently κ_n=n for 1≤n≤p if and only if κ_t=|t| for all trees through order p. For families with uniformly bounded M, convergence of all chain condition numbers to their minima implies convergence for all paid tree conditions, uniformly in the stage count. No triangularity or sign restriction is needed.

**Proof.** Let H_r be the total absolute monomial mass of output-rooted labelled chains of r edges that contain any negative factor, including the output weight. In particular, a positive product containing two negative factors is included. By relative Euler homogeneity, δ_n is the sum of the negative parts of the unnormalized chain-relative derivatives. Thus H_0=δ_1.

For r≥1, split the chains counted in H_r into those already containing a negative factor after r−1 edges and those whose first negative factor is the last edge. The former have total mass at most M H_{r−1}. For each negative entry e of A, let W_e be the absolute mass of the latter paths ending with e. Its unnormalized signed relative derivative g_e contains contribution −W_e: such paths use e exactly once. Other negative products cannot increase g_e. Therefore W_e≤max(−g_e,0)+P_e, where P_e is the sum of the positive terms in this derivative, counting multiplicities of e.

Every positive-product path contributing to P_e already contains a negative factor before its last edge, because it uses at least one negative coefficient and has positive product. Summing over e counts each such path at most r times. Hence ∑ P_e≤r M H_{r−1}, and ∑ max(−g_e,0)≤δ_{r+1}. This proves

    H_r ≤ (r+1) M H_{r−1}+δ_{r+1}
        ≤ ∑_{j=0}^r ((r+1)!/(j+1)!) M^(r−j) δ_{j+1}.

For a tree, expand the elementary weight as the sum of monomials over all assignments of stage labels to vertices. Every monomial with any negative factor contains a root-to-leaf path with a negative factor. For a fixed labelled path of length r_l, sum the absolute contributions of all off-path edges from leaves inward; this gives a factor at most M^(n−1−r_l). The total absolute mass of bad tree monomials is therefore at most ∑_l M^(n−1−r_l) H_{r_l}. Each negative monomial contributes at most n times its absolute mass to the sum of negative parts of the relative derivatives (degree n, including multiplicities). Cancellation can only decrease that sum. Multiplying by 2t! and applying Euler homogeneity gives

    κ_t−n ≤ 2 n t! ∑_l M^(n−1−r_l) H_{r_l}.

Substitute the chain recurrence. All exponents are nonnegative; 0^0 has its usual monomial convention. Exact equivalence follows because every chain is a tree. ∎

The exact-minimum condition is also equivalent to every nonzero labelled output-reaching chain monomial of length at most p−1 having all factors nonnegative. This does not constrain a coefficient that cannot occur in a nonzero output path within the paid orders. The bounded-row result explains why the divergent examples need unbounded absolute row sums even when the abscissae are bounded. It is a worst-case coefficient-sensitivity statement, not a prediction of actual rounding or truncation error.

## Replay

`python -B verify.py` checks the underlying unnormalized negative-mass inequalities directly by enumerating labelled monomials over deterministic signed rational matrices (including general nontriangular matrices). This checks the combinatorial estimates independent of exactness; Euler's identity gives the conversion to normalized excess at satisfied conditions.
