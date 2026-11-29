# The DIRK11 K3 clock field has 120 real embeddings

The candidate 13-stage K3 construction has a single explicit clock
field of degree **4,320**, with signature **(120,2100)**. Its base
field K = Q[z]/D360 has degree 360 and exactly ten real embeddings.
This result describes the field of the **candidate**. It does not
prove order 11 in characteristic zero.

## The ten real base places

The [physical polynomial](../dirk11-thirteen-weighted-first-two-ghost-degree360/physical.txt)
factors in degrees 30, 60, 168 and 360. The degree-360 factor
also has an independent irreducibility certificate modulo 9049:
the Frobenius and three gcd tests in the replay certify irreducibility
without relying on the integer factorer's irreducibility decision.
For real-root isolation, the verifier uses
integer Descartes transforms (not numerical roots). On an open
rational interval with endpoints a/b and c/d, the polynomial
`(b+dT)^360 D360((a+cT)/(b+dT))` has positive roots precisely at
the preimages of roots in the interval. An exact sign change at the
ends and one coefficient sign variation certify exactly one simple
root. Zero variations certify the complementary open pieces. The
negative and above-one tails are handled by z = −T and z = 1+T.
The verifier also evaluates all rational endpoints exactly.

The ten intervals are:

    (4/9, 5/11), (5/11, 17/35), (17/35, 1/2), (1/2, 3/5),
    (3/5, 5/8), (5/8, 2/3), (13/19, 11/16), (4/5, 5/6),
    (8/9, 9/10), (9/10, 1).

## The extension has degree 12 over K

Use the [two-ghost cofactor reconstruction](../dirk11-thirteen-weighted-first-two-ghost-degree360/README.md)
for a, p₀ and r. In order, the norm of the relative resultant
vanishes in the ordinary quartic, the relative resultant vanishes
in the conditional cubic, and the contact polynomial vanishes in
the first-ghost cubic, at the respective recovered roots. To see
why the cofactor recovers a root, the transpose nullspace of the
multiplication matrix is one-dimensional (a live complementary
minor and the vanishing determinant). It is invariant under
multiplication by the coordinate. With its zeroth component
normalized to one, the coordinates are powers of the recovered
root; the monic quotient equation and the corresponding
resultant/contact then vanish there. This argument applies at
each successive recovery. Use the trace of the genuine second
quadratic for s and the trace of Γ for τ. The ordinary polynomial S
is the monic cubic quotient of the ordinary quartic by X−a.

The two degree-one places below are simple, the integer leading
coefficient of D360 is a unit at both, and all three reconstruction
minor denominators are nonzero in both residues. In particular the
monic S has integral coefficients at these local places.

| p | z mod p | S, coefficients ascending | Factor degrees | Discriminant mod p |
|---:|---:|---|---|---:|
| 109 | 43 | (3,88,13,1) | 3 | 28 |
| 131 | 127 | (33,65,21,1) | 1,2 | 110 |

At 109, the irreducible cubic residue proves irreducibility over K:
a monic polynomial integral at a discrete valuation has integral
monic factors there. At 131 the discriminant is a nonsquare unit,
so the discriminant is nonsquare over K. Consequently the Galois
group of the splitting field of S over K is S₃. At 109, its
discriminant is a square unit but 6 is a nonsquare unit, so the
Radau square class 6 is neither trivial nor the discriminant
class. The Radau quadratic extension K(√6) is disjoint from the
S₃ splitting field, whose only quadratic subextension is the
discriminant extension. The compositum L has group S₃×C₂ over K
and degree 12·360 = 4320 over Q.

## All twelve choices above each real base place are real

The source polynomials J₄ and J₅ are 42 and 132 times the monic
polynomials ψ₄ and ψ₅ of the shifted Jacobi recurrence. The
recurrence has diagonal 1/2 and subdiagonal squares

    βₙ = n(n+2) / [4(2n+1)(2n+3)] > 0,  n = 1,2,3,4.

The verifier reproduces both source polynomials coefficient by
coefficient. For a real z of degree 360, neither z nor ψ₄(z) is
zero. Before removing the ordinary root T=z, the polynomial in
T=zX is proportional to ψ₅(T)−μψ₄(T), where μ=ψ₅(z)/ψ₄(z).
It is the characteristic polynomial of the real symmetric
five-by-five Jacobi matrix with μ added to its last diagonal.
Its nonzero off-diagonals make its eigenspaces one-dimensional:
in the eigenvector equation the first component determines all
others. Symmetry then makes all five roots real and simple.
This proves that the remaining ordinary clocks are real at each
of the ten real places. So are both Radau roots. There are twelve
real embeddings of L over each real embedding of K, and hence
(4320−120)/2 = 2100 complex pairs.

## What this does and does not prove about the tableau

At the split place 331, z=209, the reconstructed a, p₀, r, s, τ
are the same as for the [tied-clock lift](../dirk11-thirteen-k3-algebraic-tower/).
Taking the ordered old labels and Radau pair as in that lift makes
every denominator used in the literal reconstruction a unit at
that place. This shows the guarded rational reconstruction is
defined over L. Its normalized order-12 tall expression is nonzero
over L, since the finite reduction is 308 modulo 331. The
outstanding problem is to show the reconstructed rows satisfy the
surplus defining identities and the rooted order conditions
**exactly**. If they do, all 120 real embeddings transfer the
same argument, and the verified physical clock vector would
distinguish those ordered conjugate tableaux. The real 13–14
interval does not change here.

As evidence beyond the prime-power places, the second ghost mark,
the K3 affine condition, and the independent second K(XV) read
also vanish as polynomials in the **entire** degree-360 quotient
over each of F₁₀₀₉, F₁₀₀₀₇ and F₁₀₀₀₀₀₃. They are not just point
evaluations on split fibres. These congruences are not
characteristic-zero identities or an all-rooted-conditions test.

## Replay

With Python 3.10 or later and `python-flint==0.9.0`:

    python3 -B isolate.py
    python3 -B field_audit.py

The whole-quotient marker checks use the adjacent projection packet:

    d=../dirk11-thirteen-weighted-first-two-ghost-degree360
    for p in 1009 9049 10007 1000003; do
        python3 -B "$d/check-regular.py" "$d/physical.txt" --factor 360 --whole-mod "$p"
    done

The full reduction modulo 9049 is a field, and the five triangular
root derivatives are all units there. Regenerate its dense seed for
a future quotient-wide Hensel calculation with:

    python3 -B "$d/check-regular.py" "$d/physical.txt" --factor 360 --whole-mod 9049 --clock-seed /tmp/dirk11-seed-9049.json
    cmp seed-9049.json /tmp/dirk11-seed-9049.json

These are exact mathematical field and embedding arguments with
arithmetic replays, not a Lean theorem of existence of the method.
