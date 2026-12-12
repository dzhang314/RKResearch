# DIRK14: the exact Lobatto 5→6 chronology is impossible in the eight-clock rank-two chart

## Scope and conclusion

Use the normalized real width-twenty DIRK14 last-double equal-support f5=3 zero-ξ-pool, eight-active-clock all-rank-two chart, with the EXACT scalar parameter θ=−1. Assume the first observable proper clock (zero-u group appearance, or both distinct-u groups physically complete) occurs with exactly five distinct proper active labels present and the second distinct observable proper clock with exactly six present. The proof excludes this 5→6 case. It does not apply when the first event is already at six. Either ordinary-mark branch λ is allowed, and no assertion is made about an origin pair completion or literal terminal clock.

The actual F8 omitted-class comparison from the non-Lobatto 5→6 packet is a characteristic-zero scalar necessity valid before its θ≠−1 restriction: clear both true F6 masks from the active cardinal of the missing proper label τ, and at each actual observable endpoint remove the uP4 trace by its one zero-u row or its two-row affine combination. The remaining proper profile is the scalar v line and the real lower triangle gives zero taps into τ. Hence the pure comparison factor for ({r,s},τ) vanishes.

At θ=−1, W_{−1}=(15/56)(x−1)L7′(x) for shifted Legendre L7. The pure comparison norm packet proves that the fifteen comparison factors with omitted clock τ=1 and two interior endpoints have order at least two at θ=−1, and the complete product has exact order thirty. All seven roots there are distinct and simple, so each individual factor is analytic in a neighborhood (its nonzero role denominators stay nonzero). Hence those fifteen exhaust all zero factors at that parameter. This is a statement about the pure scalar factorization, NOT the earlier exact-Lobatto tableau exclusion from a different rank window.

Accordingly the second event's six present proper labels are exactly the six interior roots of L7′, with 1 still absent. The first one's five labels are those six minus one interior root e; its endpoint r is one of the five included roots, so r≠e. At that original first physical prefix, clear both genuine inactive indicators from P=x times the monic hull of those five already present labels. This is degree six, true F7 discrepancy, and gives J_r(P)=0 exactly as in the earlier 5→6 argument before any non-Lobatto reduction. It is equivalent to
    integral from 0 to r of x L7′(x)/(x−e) dx = 0,
since the omitted-root quotient is a polynomial and its fixed leading coeff is nonzero. There is no division by x−e at an evaluated clock.

## The exact p107 field and thirty-role scope

The p107 scalar-moment packet explicitly certifies at θ-bar=−1 that W has a squarefree factorization of degrees (1,1,1,1,1,2) over F107, with all seven roots distinct and nonzero. Its fixed simple root 1 can be removed; equivalently the derivative L7′ has squarefree factor type (1,1,1,1,2) with no root 0 or 1. Its leading coeff is 24024 (a unit at 107), and 15/56 is a unit. Thus for the actual θ=−1, every interior proper root is integral at any place over 107 and all their reductions are the six distinct roots of L7′ in F107². This uses only specialization of that fixed characteristic-zero polynomial, no variable-θ field transport, no lifting of a tableau and no real-order claim on the residue roots.

All possible endpoint/omitted pairs (r,e) are exactly the 6·5=30 ordered distinct-root roles. Compute the monic polynomial x product_{s≠e}(x−s), and integrate coefficientwise at r, only dividing by degrees 1 through 7, units at 107. Independently check the same integral by synthetic division and Horner on the exact derivative coefficients. All roles must be considered even if a different ordering of actual roots reduces to that field. All 30 roles give nonzero values in both evaluations. This excludes exactly the stated θ=−1 5→6 chronology. With the pinned non-Lobatto result, it rules out 5→6 for every θ in this chart. It says nothing about first event at six (including 6→6), an event at seven, or the unrestricted 20–21 bound.

## Direct pins (relative to ai-generated/research)

packet<TAB>manifest_sha256
dirk14-width-twenty-low-nineteen-ranktwo-five-to-six-p19	0501141abe37e2457c209899d03e2963156d3f445e9b5ca3b16cbfa2e70b1207
dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-comparison-norm	b0f149426965e78bd56daa3d39c60937237b21c5a8ff8a37fbe5db6c00f361c5
dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-fourth-prefix-moments	57599b54c3f6c940291a714e01f1cd725743e7c1f4df2947917ad2ba2ef7fd6f

The first pin is used for the exact first-prefix and F8 comparison derivation, not the p19 test; the second for the exact order-thirty exhaustion; the third for its pure p107 squarefree Lobatto field split, not the fourth-stage prefix theorem. The replay uses one factorization over F107 and one split over F107², with both primitive evaluations at exactly thirty roles. This is exact arithmetic, not Lean.


## Replay

Run with Python and python-flint:

~~~sh
set -o pipefail
sha256sum -c SHA256SUMS
sha256sum -c JOIN_INPUTS.sha256
python3 -B ../../tools/verify-inputs-v1.py .
timeout 8s python3 -B replay.py .. | sed '/^six interior-root reductions:/d' | diff -u replay.expected.txt -
~~~
