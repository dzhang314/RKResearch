# An algebraic clock tower for the 13-stage DIRK11 witnesses

Every one of the ten published prime-power families comes from the
same irreducible degree-360 clock polynomial, **D360**. We extracted
the clock parameters from the previous literals, independently lifted
the scalar roots by Newton iteration, and rebuilt the tableaux from
those roots. This reproduces every entry of the previous witnesses
at their published precisions and extends all ten families through
exponent **256**. A separate leaf-graft replay checks the 3,047
rooted conditions of order at most 11 for the new highest literals.

Thus 13 stages suffice for exact order 11 over every nonzero
commutative ring of characteristic greater than 1 dividing

    (331 · 457 · 461 · 523 · 547 · 619 · 787 · 811 · 1249 · 1277)^256.

This assertion concerns the listed **finite** precisions. It is an upper
bound, not a lower bound, and does not close the real 13–14 gap.

## Extracting the algebraic branch

Let c be the physical vector of row sums, with physical stages
numbered from 1 to 13. Set z = 1−c₉, and for reversed indices i,j
starting at 0 let

    Xᵢ = (1−c₁₃₋ᵢ)/z,
    wᵢ = b₁₃₋ᵢ,
    Nᵢⱼ = A₁₃₋ⱼ,₁₃₋ᵢ/z.

The clock polynomial in the
[degree-360 projection packet](../dirk11-thirteen-weighted-first-two-ghost-degree360/)
has four integer factors of degrees 30, 60, 168, and 360. At the
extracted z, precisely D360 vanishes modulo each selected prime, and
it vanishes at the entire published precision. See the
[residues and derivatives](extract-receipt.txt).

The remaining scalar clock choices are fixed by small
equations. The reversed labels (r,s,τ,a) are X₅ through X₈. To recover
p₀, interpolate a quadratic at X₁,X₂,X₃ with values

    (Σⱼ Nᵢⱼ wⱼ Xⱼ² − wᵢ Xᵢ³/3) / (wᵢ Xᵢ).

Its linear-to-quadratic coefficient ratio is p₀ and its
constant-to-quadratic ratio is p₀²/(p₀+6). The Radau ratios are
x = c₄/c₅ and y = c₃/c₅; the extra stage uses η = c₂/c₅.

The triangular scalar system is as follows, in the order used by
the Newton lift:

1. D360 for z;
2. the unscaled ordinary Jacobi quartic
   (J₅(zX)J₄(z)−J₄(zX)J₅(z))/(X−1) for a and each old label;
3. the conditional cubic for p₀ obtained from the monic quotient S
   of that quartic by X−a;
4. the genuine first-ghost cubic C(B+X−1)−(X−1)B² for r;
5. the genuine second-ghost quadratic
   (X−1)B−(1+(r−1)/B(r))C for s;
6. the cubic Γ for τ, computed by inversion modulo (X−1)S and
   calibration at r.

The Radau ratios are roots of 10u²−12u+3. Each selected root is simple
modulo its prime in its equation, with the preceding variables fixed.
Every denominator used to lift this scalar system is a unit.
Consequently these root choices do give an algebraic p-adic **scalar
tower** by Hensel's lemma, not merely a list of compatible digits.
The regular interpolation formulas for the matrix candidate use square
systems with the same unit guards. At 331 we include reconstructions
with both the separated ratio (taking the published residue
representative as an integer) and with η=1. The other nine use η=1.

**What remains for characteristic zero.** Simplicity lifts the
chosen scalar equations, not every extra consistency relation in
the tableau construction. The second root must also satisfy Γ; the
overdetermined row reads, Radau/ghost identities, and full rooted
conditions have to be identities on the exact branch, not just
multiples of a large prime power. One route is to use the exact
cofactor formulas for a,p₀,r,s over Q[z]/D360, take τ from the cubic
trace, then verify the surplus identities and a small graded flag
in the splitting algebra for the ordered old roots and Radau pair.
A separate real-root and denominator analysis is necessary for a real
tableau. No p-adic order-11 theorem or real existence is asserted here.

## Exactness over the stated rings

Every highest literal is lower triangular, has first diagonal zero and
second diagonal a unit, and has a unit normalized tall-tree defect in
order 12. Reduce the highest literal to the required prime power and
combine entries by CRT if needed. The order equations are polynomial,
so hold componentwise and after mapping to the target ring.
The order-12 defect is a unit in each factor and hence stays a unit
in any nonzero target ring. The tree factorials up to order 12 are
also units in these characteristics.

## Replay

Use Python 3.10 or later and `python-flint==0.9.0` to rebuild:

    python3 -B extract.py --output /tmp/dirk11-k3-extracted.json
    cmp scalars.json /tmp/dirk11-k3-extracted.json
    python3 -B lift_tower.py --matrix /tmp/dirk11-k3-literals --exponent 256
    python3 -B lift_tower.py --matrix /tmp/dirk11-k3-tied --prime 331 --exponent 256 --tied
    python3 -B audit_lifts.py

The final command uses only the standard library and the shipped
literals. The rooted checks are exact arithmetic replays, not a
new end-to-end Lean theorem.
