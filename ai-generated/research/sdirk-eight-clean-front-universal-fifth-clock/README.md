# Two possible physical fifth clocks after a clean fourth, independent of weights and of subsequent dirty stages

Consider a ten-stage strict SDIRK tableau of ordinary order at least eight over a characteristic-zero field. Set `g=γ≠0`, let G=Ac−c²/2 be the actual quadratic defect vector, and call stage i clean if **its individual Gᵢ=0**. Suppose physical rows 2,3,4,5 are clean; nothing is assumed about later rows, the ordinary weights, individually silent stages, or repeated later/ordinary clocks. For a fixed literal head, common diagonal g, and fourth clock s=c₄/g, **there are at most two possible fifth clocks y=c₅/g in the algebraic closure**. This includes repeats of clocks 2,3,4. The two roots are candidates, not constructed tableaux.

The star head gives an especially simple alternative in every ordered field:
```
y=(3s−1)/2       or       y=E(g)/F(g)−s,
F=1680g⁴−840g³+180g²−20g+1,
E=6720g⁴−4200g³+1080g²−140g+8.
```
For the arithmetic head write A=2+2v with 2v²=1. Two explicit closed rectangles are impossible for this clean prefix over every ordered field:
* 1/4≤g≤1/3, v>0, 0≤s≤1/2;
* 1/4≤g≤1/3, v<0, 4≤s≤8.

More generally, assume only G₂=0. The [literal three-row identities](../clock-localized-tail/tied-stage-floor/FIRST-THREE-ROWS-AND-PHYSICAL-LEVEL-OBSTRUCTIONS.md) force G₃=0 and (C−gI)G=0, where C=diag(c). Thus even if four or five is dirty, the division-free necessary equation is **(s−1)(y−1)P(g,s,y)=0** with the same P below. At s=1 or y=1 a dirty coordinate must not be silently treated as clean; the two-clock theorem still applies if the tested coordinates are in fact clean. This is not an exclusion of all arithmetic openers, or all tables with one dirty row. The unconditional real interval remains 10–11.

## Why a rank-three test is valid on every clean row

Use the [order-eight saturated flags](../sdirk-eight-saturation/README.md), [two-way pairing](../../lower-bounds/characteristic-zero/sdirk_saturated_weighted_mirror_duality_20261123.md), and [characteristic-zero floor proof](../../lower-bounds/characteristic-zero/nonsingular-two-sided-quadratic.md). We have dim F₃=2, dim F₄=4 and F₄=Ann(W₃)=M E₂. Moreover E₆ is the full ten-coordinate space: duplicate rooted-feature profiles at two physical stages are impossible. All uses of low-degree scalar duality can pair against individual monomials using the invertible rational Hilbert matrix; no positivity assumption is needed for the characteristic-zero statements. Put N=A−gI, h=N G. The vector G belongs to F₂ and G₁=g²/2≠0. Therefore restricting F₄ to the set of **all** clean rows has rank at most three, independently of what happens on its complement.

On these clean rows take the five columns h, Ch, L(c), τ=Ac³−c⁴/4, α=Ah. Here `L=1−20X+90X²−140X³+70X⁴` is 70 times the monic fourth shifted Legendre polynomial. Indeed L(c) annihilates W₃: any row there has polynomial density q of degree at most three, and ordinary order pairs it with L(c) as I(qL)=0 since the total grade is at most seven. The other four columns are pure of grade at most four by construction. Individual powers of the nonzero diagonal can be removed from each column.

The normalized clocks of physical 2,3 are A=2+2v and B=2−2v (star) or 3+4v (arithmetic); m=0 or (1+6v)/2 is the actual normalized third-to-second strict tap. The normalized h-readings are a=(A−1)/2 and b=(B−1−m)/2. Both a,b and B−A are nonzero in K=Q(v), hence the first two columns h,Yh are independent at these rows. Since dim F₃=2, the order-three pure relation Ac²−c³/3=(4g/3)G+(2/3)h follows by evaluating at 1,2 where G,h are independent. In normalized units (clocks c/g, taps Aᵢⱼ/g, h/g³), up to and including row five the first strict tap of a row with reading H is 2H. This uses the absence of any dirty *earlier* donor except the first, not an assumption on ordinary weights. The nonfirst predecessor strict taps thus have moments
```
M₀=Y−1−2H,   M₁=Y²/2−Y−2H,   M₂=Y³/3−Y²−4H/3.
```
The actual readings are τ=Y³−Y⁴/4+2H+ΣλⱼYⱼ³ and α=H+ΣλⱼHⱼ. At four only two nonfirst predecessors precede the row, so M₂−(A+B)M₁+ABM₀=0. Its H coefficient −4/3+2(A+B)−2AB is nonzero in each head. It yields the actual cubic H₄(s) in [the source](original.py), with H₄(A)=a, H₄(B)=b. Then M₀,M₁ uniquely recover the two taps. If s=A or B the first tap and these taps reproduce the earlier row padded by zeros; the same diagonal at the new row recursively reproduces all its rooted features. Thus s differs from both marks. This reasoning is the [literal three-tap argument](../sdirk-eight-silent-one-eight-reverse-vanish/README.md#physical-support-without-a-distinct-active-clock-assumption), not an assumption that all nodes are distinct.

## An actual fifth determinant, including a repeated fifth and a lost fourth pivot

For Z=L(gY),τ,α form the residual after removing the first two columns at A,B:
```
r_Z(Y,H) = ab(B−A) Z(Y,H) − H[b(B−Y)Z(A,a)+a(Y−A)Z(B,b)] .
```
Write d=(r_L,r_τ,r_α)(s,H₄(s))/[(s−A)(s−B)]. Both divisions are original polynomial identities. The last two components of d are nonzero constants in the star geometry and coprime quadratics in s in the arithmetic geometry (the original four-by-four Sylvester determinant is a nonzero scalar in K). Thus d is nonzero at every actual fourth. The residual map has rank at most one on the clean rows; on each such row the actual three readings are a multiple of d. In particular, if d_L=0 then the affine multiplier interpolated from A,B gives L(cᵢ)=ℓ₁(cᵢ/g) hᵢ/g³ at **all clean rows**, without dividing by that multiplier or by hᵢ. At any fixed g there are at most two fourth clocks s enabling this alternative: d_L is quadratic in s with three g-coefficients of degree four, with no common root as verified below. No part of the principal fifth conclusion requires d_L≠0.

At a trial fifth (y,H) solve the three literal moments for its taps at A,B,s by their nonsingular Vandermonde. After clearing the same nonzero `D=(B−A)(s−A)(s−B)`, the three residuals are **u(y)+H w(y)**. At the true fifth this vector is proportional to d. Hence the necessary polynomial is U=det[d,u,w], even when d_L or a coefficient of H vanishes. Over K[y,g,s], [original.py](original.py) verifies by multiplication back
```
U = constant · (y−A)(y−B)(y−s)(s−A)²(s−B)² · P(g,s,y).
```
The constant is nonzero in K; the primitive integral-coordinate P has grades (g,s,y)=(4,2,2). [polynomials.json](polynomials.json) supplies all coefficients as [power y,power g,power s,power v,numerator,denominator].

**Paying a fifth repeat.** If y=t is one of A,B,s, let hₜ be the original reading there. The pair (t,hₜ) gives a padded earlier row by the same Vandermonde, hence u(t)+hₜw(t) is a multiple of d. The actual fifth must have a different H, since equality would give full rooted-feature twins as above. Its second collinearity implies that u(t) and w(t) are each multiples of d. Differentiating the determinant in its trial variable y, both terms in U′(t) therefore vanish. The three marks are distinct and the two fourth gaps are nonzero, so U′(t)=0 in the displayed identity implies P(g,s,t)=0. We did not cancel a zero fifth gap or set two original amplitudes equal.

## Nonzero entire fifth fibers; the ordered-field cuts

In the star geometry the source factors exactly as
```
P = −v (2y−3s+1) [F(g)(y+s)−E(g)].
```
F,E are coprime, so P stays nonzero even if F(g)=0 in a non-ordered field. Over an ordered field it is genuinely quadratic: F=1680(g−1/8)⁴+(45/2)(g−11/72)²+149/2304>0.

In the arithmetic geometry write P=c₀+c₁y+c₂y². Their s-grades are 2,2,1; their g-grades are all four. Compute the three original padded Sylvester resultants in s, giving exact g-grades 16,12,12. If a finite (g,s) killed all three cᵢ the three resultants would vanish there, even if a leading coefficient dropped. At both 30119 and 30137, with both v signs, the first two resultants specialize with unchanged degrees and are coprime. The characteristic-zero scalar Sylvester resultant of that pair is a unit at the stated place: a common g in any algebraic closure is impossible. Exactly the same argument for two degree-four coefficients of d_L and for F,E certifies the other nonvanishings. These are reductions of genuine polynomials with locally invertible rational denominators; no finite-field solution count or specialization of a hypothetical unbounded variable is assumed.

For the two real arithmetic boxes apply the discriminant c₁²−4c₂c₀. Its bidegree in g,s is (8,4). For each interval [a,b] substitute (a+bu)/(1+u) and multiply by (1+u) to the appropriate grade, and likewise in s. In either box **all 45** corresponding coefficients are strictly negative in the specified real embedding of K (checked by rational sign and squaring in [certify.py](certify.py)). This includes every face and vertex, by taking the leading or constant coefficients in the relevant variable. A real fifth root is impossible, including a repeat; a linear drop cannot have negative discriminant.

## Reproduction

With python-flint 0.9.0 run `python -Bu certify.py`, `python -Bu direct.py`, and `python -Bu stock.py LEAN EMPTY_DIRECTORY`. The independent direct check builds the raw 5-by-5 physical determinant at separate places 20113,20129, solving for the first strict tap rather than using the fourth cubic. Its three divided marked values come from a reconstructed degree-five polynomial, not division by a zero difference. The 16 small Bézout receipts are checked by the [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8CleanFrontUniversalFifthClock.lean); the original polynomial constructions, physical flag extraction, repeat and ordered-field proof are supplied at source level, not represented as an end-to-end Lean tableau theorem. No hypotheses about order-nine or about a nodal reverse numerator are used.
