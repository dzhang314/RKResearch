# Arithmetic rear, true zero at the quiet fourth or fifth

Assume the real strict ten-stage order-eight SDIRK one-dirty-first nine-distinct chart, physical first silent both ways, exactly eight ordinary sites plus one extra genuinely reverse-live silent site, reverse numerator T of true degree two, coprime mixed numerator S of true mixed degree four, literal star head and star-gap fifth Y=(3s−1)/2. The ordinary rear is arithmetic. **Neither the true fourth nor the true fifth amplitude can be zero.** The proof excludes these branches over characteristic zero. It does not exclude a regular nonzero early-silent arithmetic rear or another support pattern. The global **10–11** interval is unchanged.

The [original signed eight-site cofactor](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-pure-cubic-silent8-closed/README.md#signed-low-degree-cofactor-valid-at-shared-roots) and [literal signed-amplitude guards](../sdirk-eight-quadratic-coprime-mixed-quartic-star-gap-reflected-reconstruction/README.md#original-data-and-true-stage-guards) imply that every genuinely ordinary site has S,T,h nonzero, and every actual nonfirst site has T nonzero by coprimality. Thus if h₄=0 the actual extra silent clock is ζ=s, and if h₅=0 it is ζ=Y. They cannot both vanish. The numerator shape in each case is the unique projective S=L(ζ)C−C(ζ)L, with C,L the normalized shifted Legendre cubic and quartic. They have no common root and both coefficients must be nonzero for a genuine mixed quartic. Put Q=S/(X−ζ) by exact polynomial division. There is no true zero in any denominator used below.

The actual arithmetic rear is c=t−u,d=t−2u, t=1/γ−1, k=1+2u−u². With H_r=−2+u+4u²−u³, J_r=2+3u−12u²+4u³, the [two physical rear comparisons](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quartic23-closed/README.md#two-exact-rear-comparisons) are the true first (t−ζ)h(c)=k(c−ζ)h(t) and second H_r h(d)+2J_r h(c)−kJ_r h(t)=0. The first can be cleared to

    G(u)=[Q(t−u)T(t)−k Q(t)T(t−u)]/u=0.

Only nonzero differences c−ζ,t−ζ and the nonzero u were canceled. Substituting the first into the second, 2(c−ζ)−(t−ζ)=d−ζ. This is nonzero, so H_r Q(d)T(t)+kJ_r Q(t)T(d)=0. The exact identity H_r k(2u)+k(u)J_r=−4u²(3u−2) yields a second necessary polynomial

    V(u)=H_r [G(2u)−G(u)]/u−2(3u−2)Q(t)T(t−2u)=0.

This never divides by H_r, J_r or 3u−2. With W the ordinary missing quartic at the *appropriate* four genuinely ordinary pegs, the actual u is simultaneously a root of G,V,W(t−u),W(t−2u), at formal gap grades 3,5,4,4. The fixed-grade resultant of G against each other parent vanishes even if some leading coefficients happen to drop. All source contents removed below have their guards paid before specialization.

**Fourth zero.** The literal s obeys −s³+9s²−18s+6=0. Use the original fifth law e h_Y+z=0; its e,z gcd is one over (Q[s]/H₄)[t], and Y is actual ordinary with h_Y≠0, so both are nonzero. Reconstruct T at A,B,Y from the true three responses. The ordinary cofactor is calibrated on A,B,Y,t only, never at the silent s. The arithmetic resultant triple over Q[s]/H₄, normed down to Q[t], has exact degrees **654,660,417**. Its complete joint gcd is the product of three distinct, multiplicity-one irreducibles of degrees 18,12,18. For each original E=Q[t]/n compute the entire gcd in E[s] of the literal cubic and all three unnormed resultants. Each is monic linear, with no projection basepoint at infinity. At that sole original s:

| Original t factor | Exact zero guard | Why forbidden |
|---|---|---|
| First degree 18 | [X²]T | T is genuinely quadratic and its A,B,Y calibration scale is nonzero |
| Degree 12 | L(s) | Since S(s)=0 and C,L never vanish together, this would give pure L rather than a genuine mixed shape |
| Other degree 18 | S(t) | Physical terminal is truly ordinary |

The program computes these equalities over the actual number fields, not after reducing at any prime. It does not reapply the regular three-head calibration at H₄=0.

**Fifth zero.** Here A,B,s,t are the genuine ordinary cofactor anchors and H₄(s)≠0. Reconstruct T from A,B,s. Use the true fifth condition z=0, whether or not e=0. The three proper gap resultants, in the order G against W(t−u),W(t−2u),V, have bidegrees (48,61),(81,105),(70,95). The divisor ledger in zero5-replay.txt gives every common scalar removed from the quartic or resultant: actual node differences, ordinary S(s), S(A)S(B), S(t), [X²]T or a factor of the true coprimality resultant. Each is demonstrably nonzero on a hypothetical method at this stage. The three fixed-grade original fourth-coordinate resultants against z have degrees **558,954,850** and their exact joint gcd is one over Q; there is no need to choose a t place, assume h_Y≠0, divide by the fifth slope or numerically isolate a root.

## Reproduce

Use python-flint 0.9.0 and SymPy 1.14.0; the two sibling packets contain the complete literal front, original signed cofactor and arithmetic rear definitions. Set RK8_WORK to a new writable scratch directory, then run from here:

    RK8_SITE=4 python -B -u zero_fibers.py
    RK8_SITE=5 python -B -u zero_arithmetic.py
    python -B -u zero_native.py

The [stock Init receipt](../../lean/RKCert/ReviewedNative/SDIRK8CoprimeQuarticStarGapArithmeticEarlyZero.lean) checks one full original projected Bézout unit for each zero branch (after removing exactly the known gcd in the fourth case), plus three full degree-preserving, residual-quotient Bézout units at the original terminal factors. The actual monic fourth, its true guard value, all denominator checks and the original norm arithmetic are independently rebuilt by the driver. The vectors are reconstructed at 3001, then the entire arithmetic is tested at 65537. The original characteristic-zero arithmetic, not this modular check, proves the three guard identities. The standalone receipt passed Lean 4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1. This is not an end-to-end formalization of the RK assumptions.
