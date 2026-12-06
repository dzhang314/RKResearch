# Finite-box optimality and clipping at exact chain minima

These are direct consequences of [chain-conditioning rigidity](../README.md). They apply to actual mathematical coefficient perturbations, not to execution roundoff.

**Theorem.** Let a real RK tableau satisfy the order conditions through order p. The following are equivalent:

1. All paid chain condition numbers equal their degree.
2. Every nonzero output-rooted labelled path of length at most p−1 contains only positive factors, including its output weight.
3. At any one fixed relative perturbation radius 0<ε<1, every paid chain attains the universal lower bound on its worst-case normalized elementary-weight error.
4. At every such radius, every paid tree attains that bound.

For a tree t of order n, the bound in question is (1+ε)^n−1. More precisely, write F_t=t! bᵀΦ_t(A)=1, and consider independent multiplicative perturbations of each coefficient by factors in [1−ε,1+ε]. The maximum of |F_t'−1| is always at least (1+ε)^n−1.

**Proof.** Uniform scaling of all coefficients by 1+ε attains this excursion by homogeneity, proving the universal bound. The equivalence of 1 and 2 was proved in the parent note. Under 2, every nonzero labelled monomial of every paid tree is positive: all edges and the root coefficient belong to root-to-leaf paths of length at most p−1. After perturbation each monomial is multiplied by a product of n factors in [1−ε,1+ε], including repetitions. Thus (1−ε)^n≤F_t'≤(1+ε)^n. The upper excursion is at least the lower one by convexity. This proves 4 and hence 3.

Conversely, if the condition number of a paid chain exceeds n, Euler's identity implies that some signed relative derivative x∂_xF_t is negative. At the all-(1+ε) corner the same signed relative derivative remains negative by homogeneity. Decreasing the multiplicative factor on that coefficient alone slightly increases F_t strictly above (1+ε)^n, still inside the box. This contradicts 3. ∎

For an isolated condition its first-order minimum alone need not imply finite-box optimality; the equivalence uses the entire paid chain sequence. Actual binary coefficient rounding is not the same as adversarial independent relative perturbations.

## Clipping negative coefficients

**Corollary.** Under exact paid chain minima, the two tableaux obtained by replacing A by its entrywise positive part A_+ or absolute value |A|, leaving b unchanged, preserve every elementary weight of a tree of height at most p−1 (height measured in edges), including arbitrarily high-order trees of this height. In particular they preserve order at least p and every nonchain principal elementary weight.

Indeed, b is nonnegative. Every nonzero monomial for such a tree contains only positive factors by assertion 2. Neither clipping nor taking absolute values changes any positive factor or turns a zero factor into a nonzero one. Thus each labelled monomial is unchanged.

For the (p+1)-vertex chain, any nonzero path with a negative factor must have its first and only negative factor at its last edge. Let D be the total absolute monomial mass of these paths. If the original elementary weight is α, the corresponding weights after clipping and taking absolute values are α+D and α+2D, respectively: the negative products are removed or change sign.

The stage count, ERK/DIRK triangularity, and (for p≥2) strict SDIRK structure are preserved. In the strict SDIRK case at p≥2, the common nonzero diagonal must already be positive: a positive b_i exists, and the length-one path using its diagonal cannot have a negative factor. If exact order p rather than order at least p is required, a transformed tableau could have higher order; the reduction preserves the chain-omitted optimization objective, not necessarily the exact-order stratum.

Hence minimizing a chain-omitted principal-error norm subject to exact minimum paid chain sensitivity and order at least p cannot benefit from signed tableau entries. The sign transformations may change the stability polynomial and execution roundoff; those are separate criteria.
