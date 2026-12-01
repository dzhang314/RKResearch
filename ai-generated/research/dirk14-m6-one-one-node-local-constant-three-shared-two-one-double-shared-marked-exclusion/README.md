# Original real DIRK14 M6 (1,1): double-shared RAA × marked fourth is impossible in 2+1

**Exact scoped theorem.** In the original real ordinary lower triangular width-19 order-14 RK tableau, full E11 with M6 double gain in the node-local constant-forward (1,1) [cleanless three-shared chart](../dirk14-m6-one-one-node-local-constant-cleanless-menu/README.md), let one actual bank begin with two regular heads, its first marked third, and a genuinely different marked fourth. Let the other begin with one regular head followed by two genuinely different marks (RAA). These two actually observed mark sets cannot be equal. This is only the double-shared marked-fourth slice of 2+1, in either physical orientation.

## 1. The correct observed amplitudes and actual early profiles

Use the [raw boundaries](../dirk14-m6-one-one-node-local-constant-raw-boundaries/README.md) and [actual low banks](../dirk14-m6-one-one-node-local-constant-two-sided-third/README.md). The fifteen retained head representatives are raw 3 through 17; raw 1, 2, 18 and 19 are the clean origin, forward mask, late duplicate and terminal. The retained representative of the unique duplicate is the earlier-forward one. In the inverse bank the scalar source at any retained head is its nonzero true ordinary class sum. The actual grade E6→E7 advance respects the retained class space. The three genuine support intervals overlap pairwise by the fixed cross-primitive argument in [3+3](../dirk14-m6-one-one-node-local-constant-three-shared-three-three-exclusion/README.md), and thus all first appearances precede all second appearances in either actual bank. In particular the two marks inside each prefix are distinct physical anomaly clocks, not the two copies of one mark.

Write x on the two-regular side and y=1−x on the one-regular side, with the fixed D and quadrature reflected in the latter. This does not interchange raw rows. Let a,j be the actual two-side marked third and fourth labels in x. In the double-shared situation the one-side two marked labels in x are a,j in either order. These actual rows are at different ends of the fifteen-head timeline; the observed amplitudes at a common label are therefore its two different genuine retained amplitude classes.

For one true low bank with first-three clocks s,t,z, put p₃=X(X−s)(X−t), φ=I p₃ with I the integral from zero, p₄=(X−z)p₃ and let ℓ be the genuine affine interpolation of I(X p₃)/φ. The true degree-three comparison and zero third diagonal give R/β=φ at the three weighted debuts. No classification as regular is needed for that normalization. When a regular at q is available the reference is T=φ(q)W/W(q), W the monic missing cubic in this bank. The actual dimensionless ratio at a marked site k is its measured R/β divided by T(k).

* The two-side first two heads are regular and the third mark is a. Its symmetric coefficient profile is the exact reciprocal cubic from [2+2](../dirk14-m6-one-one-node-local-constant-three-shared-two-two-exclusion/README.md) §1. For r=t/s and v=r+r⁻¹, the two known regulars' product and sum are Π=z²(4−v)²/(v+2) and Σ=z(4−v); their hull is X²−ΣX+Π. The genuine reference T is fixed from the congruence γ W≡φ modulo that hull; this does not split or swap the actual first two roots. The measured third ratio is U=φ(a)/T(a).
* The actual one-side first head at y=s is regular; its next two a,j in some order are fixed proper y clocks t,z. The true RAA profile from [4+1](../dirk14-m6-one-one-node-local-constant-three-shared-four-one-exclusion/README.md) gives
  (t+z)s²+(t²−4tz)s+zt²=0. Its unit lead and all low guards are checked; both roots are used. The reference T calibrated at s gives the actual ratios V_a,V_j in x labels, measured separately at the two real marked rows.

The pure zero-clock case is not used as a weighted contact: this theorem assumes the true fourth is marked at the proper nonzero j. The E4 contact there is

    f(Y)=p₄(j)[Iφ(j)−T(j)Y(j−ℓ(j))]
                 +[T(j)Y−φ(j)][Ip₄(j)−T(j)Y(ℓ(j)−z)].

It is a necessary equation f(U_j)=0 for the actual unknown fourth ratio U_j, from the genuine affine advance of R and true degree-four primitive error to the anchored prefix interpolation. The degree is at most two; no degree-two leading guard is needed here because we will not choose roots of f.

## 2. The two actual pair products force the fourth amplitude

Let C_k=1/[β_k D′(k)] for the fixed positive Lobatto weight β_k at proper root k, and W the monic missing cubic in x. The original signed second-deviation identities of 3+3 §3 give one common nonzero H such that

    M_k · u_k · v_k = H,       M_k=W(k)²/C_k,

at each anomalous label, with u_k,v_k the actual two dimensionless amplitudes. This is the consequence of the genuine pooled q(w−w₀)² read and its degree-zero and degree-one moments, not of individual positivity of ordinary weights. The factor M_k is fixed by the missing/grid division and independent of the unknown remaining regular hull.

Both observed pairs here are physical pairs, so the actual identities give

    M_a U V_a = H = M_j U_j V_j.

Thus U_j is forced to be L/N, with L=M_a U V_a and N=M_j V_j. These are nonzero under the stated actual chart and their residue units are all checked. The two-side actual fourth at j therefore requires f(L/N)=0. There is no interpolated interior parameter, no singular determinant and no root-at-infinity step. In particular a lower degree of f causes no loss.

## 3. Exact arithmetic and lift

At both 202751 and 202987 the six fixed roots are simple completely split, with their exact factor and fixed constants reconstructed. The replay checks all twenty missing sets and sixty reciprocal cubic data sets with their proved degree and forbidden guards, and all ordered genuine RAA marked pairs with both quadratic roots. For each left reciprocal factor of degree d the common field of degree lcm(d,2) contains both full low residue profiles; every relative phase and multiplicity is checked. Choosing the two ordered left marks, both right orders, three reciprocal degree branches and two RAA roots gives 1,440 paired profiles per prime. On each, f(L/N) is nonzero. The optional `direct` additionally clears the sole denominator by independently evaluating f₀N²+f₁LN+f₂L² and verifies nonzero equality to N² f(L/N). All observed amplitudes and fixed local multipliers needed for this read are units.

At a place over either checked prime in the fixed splitting field, the actual reciprocal root and actual RAA regular first clock are integral by their checked unit leading coefficients. Their exact reconstruction and both measured ratios use only the paid unit denominators. Their joint reductions occur in the complete field enumeration. The exact product equality would then force the actual fourth ratio to be the integral L/N, and its true quartic contact would have zero residue, contradicting the test. No unobserved regular clock or amplitude has been reduced or assigned. This excludes only the two-observed-shared marked case; the single-shared case and the other actual chronological choices require separate arguments.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~

Python with python-flint. No native Lean theorem or unrestricted real stage claim is asserted.
