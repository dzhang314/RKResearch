# Bounded abscissae and bushy-tree conditioning

This complements the [bounded-abscissa counterexample](../erk-bounded-abscissa-chain-conditioning-falsification). It is an exact mathematical lemma, not an empirical predictor or Lean formalization.

**Theorem.** Let a real RK tableau satisfy the order-p conditions. Put B = max_i |c_i|, and denote the actual componentwise relative coefficient condition numbers of the order-one and order-two chains by κ₁ and κ₂. For the n-vertex bushy tree S_n, 2 ≤ n ≤ p,

    κ(S_n) − n ≤ n(n−1) B^(n−2) (κ₂−2)/2

if n is even, and the same bound plus n² B^(n−1)(κ₁−1) if n is odd. If the weights and abscissae are nonnegative, the first bound holds for every n.

Thus uniformly bounded abscissae and κ₁→1, κ₂→2 imply κ(S_n)→n for all paid bushy-tree conditions, independently of the stage count. The bound does not extend to all nonlinear trees: the fourth-order mixed-depth counterexample cited above has bounded abscissae.

**Proof.** For an exact normalized elementary weight F=1 homogeneous of degree n in all tableau coefficients, Euler's identity implies that the sum of signed relative derivatives is n. Hence κ−n is twice the sum of their negative parts. Write N(x)=max(−x,0), and put

    L = ∑_i N(b_i),
    Q = ∑_i N(b_i c_i),
    U = ∑_{ij} N(b_i a_ij).

The order-one and order-two conditions give κ₁−1=2L and κ₂−2=4(Q+U). For the n-vertex bushy tree the normalized condition is F=n ∑_i b_i c_i^(n−1)=1, so its relative derivatives give

    κ(S_n)−n = 2n ∑_i N(b_i c_i^(n−1))
             + 2n(n−1) ∑_{ij} N(b_i a_ij c_i^(n−2)).

For even n the sums are at most B^(n−2) Q and B^(n−2) U, respectively. Use Q+(n−1)U≤(n−1)(Q+U).

For odd n the first sum is at most B^(n−1)L. In a row with c_i≥0, the second sum uses negative b_i a_ij; for c_i<0 it uses positive b_i a_ij. The positive-part sum in such a row equals its negative-part sum plus b_i c_i, and the positive part of b_i c_i is at most B N(b_i). The second sum is therefore at most B^(n−2)(U+BL). Substitution proves the claimed odd bound. If b,c≥0, the first sum vanishes and the second is bounded by B^(n−2)U irrespective of parity. ∎

## Moment structure when weights and abscissae are nonnegative

In this case the exact identity simplifies to

    (κ(S_n)−n)/(2n(n−1)) = ∑_{a_ij<0} b_i |a_ij| c_i^(n−2).

This is the (n−2)-th moment of the nonnegative discrete measure with mass b_i |a_ij| at c_i for each negative entry a_ij. If c_i lies in [0,1], the normalized excesses form a truncated Hausdorff moment sequence: nonincreasing, completely monotone under alternating finite differences, and log-convex by Cauchy–Schwarz. These identities apply to the exact order conditions, not to arbitrary higher-order defects.

For the 3/8 rule the measure has mass 1/8 at 2/3 and 1/8 at 1. Its first three moments are 1/4, 5/24, and 13/72, giving κ₂=3, κ(S₃)=11/2, and κ(S₄)=25/3. Every exact bushy-tree condition of classical RK4 is at its minimum because A and b are nonnegative.

The lemma identifies a limitation on the information provided by bushy-tree conditioning: once the first two chain condition numbers approach their minima and c is bounded, the additional sensitivity must arise from other tree shapes. It does not imply that worst-case coefficient conditioning predicts actual deterministic rounding errors.
