# Real scalar order-twelve tunings of the 13-stage DIRK11 family

In the [moving real DIRK11 family](../dirk11-thirteen-free-clock-identifiability/README.md), the [previous tuning quadratic](../dirk11-thirteen-family-weight-stability/README.md) has positive discriminant in exactly twelve of its 120 ordered real base embeddings and negative discriminant in the other 108. The positive embeddings are all six old-label permutations at each of real D360 roots 2 and 10 in ascending order, using only the Radau orientation with (x=(6+sqrt6)/10), (y=(6-sqrt6)/10). Both base roots have seven positive ordinary weights. Each positive case has two distinct admissible real parameters, giving **24 ordered real tableaux** of scalar linear order exactly twelve and nonlinear order exactly eleven. This is a classification within this family, not a stage-bound improvement.

## A genuine negative-axis pole in each pair

The two tuned parameters in each positive case share the scalar stability function by the established partner identity. Use the negative parameter (T), for which the dirty diagonal is (lambda_d=c_a T/2<0), and put (h_0=1/lambda_d). After multiplying the stage resolvent vector by (1-hlambda_d) and evaluating at (h=h_0), its origin value is zero, its dirty value is exactly two, and the remaining entries obey the literal triangular recurrence
[
 v_i=rac{h_0sum_{j<i} A_{ij}v_j}{1-h_0 A_{ii}}.
]
Every other diagonal denominator is bounded away from zero, and all twelve responses (b^{mathsf T}v) have strict interval signs. In particular the response does not cancel the pole in the scalar output (1+h,b^{mathsf T}(I-hA)^{-1}mathbf1). Thus **none of the 24 tuned real tableaux is A-stable**. The real untuned family is not classified for A-stability here.

The smallest certified positive discriminant lower bound is 0.2163290276; the largest negative upper bound is −0.0416254312. The pole response closest to zero lies between −0.0048438137 and −0.0048438136. For root 2 with the increasing old-label permutation, the two parameters lie in (−0.638733995,−0.638733994) and (0.312767826,0.312767827).

## Replay and scope

Run from this directory:

```sh
python3 -B verify_boxes.py
git show e96de9e73498f2ba221ce64c2a21851574b3498b:ai-generated/research/dirk11-thirteen-k3-unramified-9049/replay.mjs > /tmp/dirk11-tuning-original.mjs
node real-tuning.mjs /tmp/dirk11-tuning-original.mjs real-tuning-boxes.json
```

The Python checker independently refines every bracket by exact integer bisection and encloses the two published trace fractions; the frozen boxes are outward at scale (10^{62}). The optional Wolfram generator proposes finer endpoints and certifies their signs and trace bounds by integer intervals at scale (10^{400}). The Node replay uses outward BigInt interval arithmetic for the clock reconstruction, discriminants, parameters and every pole denominator/response. It reuses the formula body of the indicated pinned source; do not substitute a later version. The exact zero of the fourth reverse diagonal and the partner identity are the existing mathematical results, not inferred because an interval contains zero. This is an exact arithmetic certificate, not a new Lean proof.
