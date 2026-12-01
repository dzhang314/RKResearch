# Original real DIRK14 M6 (1,1): a single proper clean with no other common fixed root

**Exact scoped result.** In the original node-local constant-forward (1,1) chart of the [tight Gram and clean theorem](../dirk14-m6-one-one-node-local-constant-gram-clean-exits/README.md), suppose there is one proper clean at ρ and the common divisor of the nonzero profile P and fixed D has degree one. Put D₀=D/(x−ρ), P₀=P/(x−ρ). Then P₀ divides the genuine nonzero degree-at-most-one reverse factor L. In particular the entire cubic P subcase under this common-root hypothesis is impossible; for quadratic P the reverse factor is forced to be proportional to P₀. This does not exclude the smaller profiles, other common roots, or zero proper cleans.

Use the actual terminal-plus-origin identity e_0+e_s=D(c)+u_0+wP(c), literal q support and degree-zero-through-ten numerical moments from the pinned theorem. Its M4/M5 are genuinely Rd+qL and Rd+qL P1; subtracting a d component allows this L to be scaled, and bw has literal q coefficient L. We use the actual chart, not a reweighted barycentric construction.

## 1. Fourteen distinct actual heads with a sharp numerator

There are exactly fourteen headed classes. Any numeric clock with two different nonzero headed amplitudes requires a common root of D,P and no clean at that clock. The sole possible common root ρ has its actual clean, so there is one amplitude per headed clock. Let K be their monic, simple degree-fourteen hull. Every actual head class has individually nonzero q mass, and all clean classes and the mask are q-silent. Thus the numerical q support has exactly these fourteen labels. At every one the actual amplitude is

    w=-D₀/P₀.

This follows by division away from ρ; on a head sharing ρ the lifted clean cardinal gives the same identity without division by x−ρ. In detail its head read is 1+w T_ρ(ρ)=0 and G′(ρ)T_ρ(ρ)=ρ P₀(ρ), so D₀(ρ)+w P₀(ρ)=0 there. Since D₀,P₀ are coprime, P₀ does not vanish on K. The case of a repeated root of P at ρ is included: then there is no actual head there.

For a measure on the fourteen simple K roots with masses M(x), interpolate K′(x)M(x) by the unique polynomial of degree ≤13. If the measure kills degrees 0 through s, its numerator degree is at most 12−s. This follows successively from the leading coefficient form of Lagrange interpolation, by testing 1,x,…,xˢ. Conversely a numerator of degree d kills all moments through 12−d. The paid q moments through 10 and qw through 7 therefore give numerator polynomials V (degree ≤2) and W (degree ≤5) respectively. On every K root, P₀ W+D₀ V=0 from the known actual amplitude; its degree is at most seven, so this is a polynomial identity. Thus V=P₀ U and W=−D₀ U. Since D₀ has degree five, W has degree at most five, and V is nonzero, U is a nonzero constant κ.

## 2. The actual w² reads exclude a quadratic denominator

The vector w² is of true grade eight. Both qL and qLc belong to the true M5=Ann E8 by the original local reverse flag. Consequently the head measure qLw² kills degrees 0 and 1. Substitute the actual sharp numerators:

    0 = sum over K(a)=0 of [a^j L(a) D₀(a)^2 /(P₀(a) K′(a))],  j=0,1.

The nonzero scalar κ is divided out. These are true adjoint reads, not a degree-ten square refund.

Let A=L D₀², of degree at most eleven. If P₀ is nonconstant (degree one or two), K is coprime to it. In the polynomial quotient modulo P₀ choose the unique residue R of degree below deg P₀ such that A ≡ K R. Put Q=(A−KR)/P₀. This has degree at most thirteen. At the K roots its actual values are A/P₀. The first displayed moment is exactly the coefficient of x¹³ in Q by monic Lagrange interpolation, so deg Q≤12. The second is then the coefficient of x¹³ in xQ, so deg Q≤11. Because deg P₀≤2, A−P₀Q has degree at most thirteen; as it equals KR, and deg K=14, R=0. Hence P₀ divides A. Coprimality with D₀ gives P₀ divides L, as claimed. No split, squarefreeness or real-root property of P₀ was used. Its degree-two case is impossible, since L is nonzero and deg L≤1.

## 3. A remaining numerical moment, not extra order

For the surviving smaller profiles, the actual ordinary head mass at a K root is −κ L(a)P₀(a)²/[D₀(a)K′(a)] by the class-summed bw identity. The five fixed roots of D₀ are disjoint from K and have no ordinary clean class here. Subtract the fixed Lobatto measure from the true ordinary measure: the fixed weights of the two clean endpoints and the one actual proper clean cancel, leaving exactly the fourteen head labels and the five missing fixed proper labels (with negative fixed rule masses). The combined hull K D₀ has degree nineteen and simple roots. Degree thirteen moment cancellation bounds the numerator of this difference by degree four. On each of the fourteen head labels it equals −κ L P₀², whose degree is at most three in the surviving cases. By interpolation this is the full numerator polynomial. Consequently the true numerical ordinary measure matches the **fixed Lobatto measure** at least through degree fourteen; this is not an extra moment of the uniform integral and does not increase order.

~~~sh
bash replay.sh
sha256sum -c SHA256SUMS
~~~

The script checks the exact integer grade and polynomial-degree ledger and the input pin. The exclusion is the elementary polynomial proof above. No new Lean or unrestricted width claim is made.
