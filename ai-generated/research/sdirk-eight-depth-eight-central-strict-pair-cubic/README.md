# Two genuine ratio bicubics at a depth-eight central double

Over a characteristic-zero field, consider an ordinary order-at-least-eight lower-triangular RK tableau with a common nonzero diagonal γ and at most ten stages, exact active depth eight, and the sole doubled true forward height 4. **At any fixed γ there are at most 18 ordered end-ratio pairs, at most 36 complete clock vectors in forward-height order, and at most 180 in the literal input order.** This sharpens the [earlier bounds 378, 756, and 3,780](../sdirk-eight-depth-eight-central-carriers-and-finite-clocks/README.md). It does not count tableaux or exclude the remaining distinct-middle/unequal-end placement. The real width interval is unchanged.

Let u be the normalized ordinary first shift and v the shift in the reflected fixed cover with its unnormalized signed input b. Neither equals 0,1,2 by the [actual height, head, and vertical guards](../sdirk-eight-depth-eight-central-noncancellation/README.md); the nonzero initial tap and the signed first-row identity give the zero guard. In the [original centered three-slot notation](../sdirk-eight-depth-eight-central-twin-clocks-distinct/README.md#three-genuine-marks-only-in-the-repeated-clock-case), M=W(NNN) and K=K₀₂ both vanish: only the *singleton* heights 3 and 5 are marked. These equations hold without assuming any equality between the central clocks or the local end ratios. They have original degree triples (7,3,3) and (17,9,9) in (γ,u,v).

## Remove only factors that are genuine original units

Use the following update in ℚ[γ,u,v], first in x=v, then in x=u. For c=0,1,2 perform respectively 3,2,1 successive updates:
```
m = M|_{x=c},       k = current K|_{x=c}
Q = exact polynomial quotient k/m in ℚ[γ,the other ratio]
K_new = exact polynomial quotient (current K−Q M)/(x−c).
```
The complete source identities **k=mQ** and **current K=Q M+(x−c)K_new** are verified at every update. In particular, m need not be nonzero at the actual table: Q is a polynomial *before* specialization, not a quotient taken at the physical point. The only physical scalar removed is x−c, already a unit. The sequential degrees are:
| Axis | c and number of divisions | Degree triple after this group |
|---|---|---|
| v | 0, three | (17,9,6) |
| v | 1, two | (17,9,4) |
| v | 2, one | (17,9,3) |
| u | 0, three | (17,6,3) |
| u | 1, two | (17,4,3) |
| u | 2, one | (17,3,3) |

Clear only the final rational numerical denominators/content to obtain J. It is symmetric, and every actual point solves both M=J=0. No removed projected component, rank coincidence or isolated intersection has been tacitly deleted.

## Both ordered projections remain finite on every strict diagonal

Over ℤ, the two padded degree-3 versus degree-3 Sylvester resultants give the same primitive polynomial (identifying the retained variable t):
```
 Resᵥ(M,J) ∝ γ¹⁴ C(γ,u),       Resᵤ(M,J) ∝ γ¹⁴ C(γ,v).
```
The proportionalities here are only nonzero rational numerical constants. C is irreducible of bidegree (42,18). Its complete integer coefficients are supplied in [controls.json](controls.json). The gcd of its 19 t-coefficient polynomials in ℚ[γ] is 1; the two primitive whole sections C(γ,3) and C(γ,4) have degree 42 and are already coprime. Thus for *each* fixed γ≠0, C(γ,t) is nonzero in t, regardless of whether its top t-degree falls. A common finite coordinate annihilates the padded determinant even if a specialized leading coefficient vanishes. Consequently all affine common pairs (including any spurious ones) form a finite set. Neither specialized source polynomial can vanish identically: a zero one makes either positive-nominal-degree resultant identically zero.

To obtain 18 rather than multiplying the two axis bounds, homogenize the two nonzero specialized polynomials to their **actual minimal** bidegrees in ℙ¹×ℙ¹. There is no common affine curve by the double finite projection just proved. Neither homogenized divisor contains an entire coordinate-infinity line by minimality, so there is no common projective curve either. Their intersection number is at most 3·3+3·3=18. A specialized nonzero constant gives an empty intersection. This counts absolute ordered pairs at a fixed γ, not merely real solutions or one chosen residue. Also, symmetrizing the true pairs gives the previously retained large sheet: this new necessary curve does not prove that the bidegree-(42,9) **symmetric** carrier contains no actual point for unequal middle clocks.

For a fixed physical pair, the [regular two-site pencil](../sdirk-eight-depth-eight-central-carriers-and-finite-clocks/README.md) fixes both central clocks and all singleton clocks. There are at most two choices when labeling the central twins in forward-height order. For literal execution order the second central site can interleave among the four remaining singleton heights, giving at most five placements after the first central stage. Hence 36 and 180 respectively. The [previous finite-diagonal theorem](../sdirk-eight-depth-eight-double-four-finite-diagonals/README.md) makes this a finite total set of clock vectors without asserting an absolute bound from the per-diagonal count.

## Replay

With python-flint 0.9.0, `python3 -Bu certify.py` computes all twelve original divided differences, both full resultants, the complete irreducible coefficient array and the two characteristic-zero no-vertical controls. `python3 -Bu direct.py` independently reconstructs the original marked tensors from rooted words and applies simultaneous Taylor jets in the *opposite* order of the three faces before checking both whole norm polynomials at 1009 and 1013. The [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightStrictPairCubic.lean) checks the two lossless polynomial Bézout witnesses for the full-degree section controls: run `python3 -Bu kernel.py` and `python3 -Bu stock.py LEAN EMPTY_DIRECTORY`. The geometry, dimension bound and original polynomial transport are source proofs, not a native end-to-end HasOrder theorem.
