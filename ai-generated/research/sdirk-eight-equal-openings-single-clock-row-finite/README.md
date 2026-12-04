# One clock-row pair suffices for equal-opening diagonal finiteness

**Theorem.** Fix the ordinary order-eight strict SDIRK problem over characteristic-zero fields. Consider original lower triangular tableaux with at most ten stages, a nine-edge path of nonzero strict entries ending at a nonzero output weight, a nonzero ordinary quadratic defect at every stage, and equal forward and signed-reverse opening ratios. There is a single nonzero integer polynomial that annihilates the common diagonal of every such tableau. In particular every such diagonal is algebraic, and in any fixed characteristic-zero field only finitely many diagonal values are possible.

This gives a short second proof of the [previous equal-opening finiteness theorem](../sdirk-eight-depth-nine-equal-ratios-finite-diagonals/README.md). It does not count actual tableaux, exclude the equal-opening case, or establish a stage bound. The statement here is the mathematical projection argument with an exact arithmetic replay; the complete composite endpoint is **not** claimed as Lean-checked by this packet.

## Two equations at the same fourth clock

Work universally over the integer polynomial ring in the diagonal variable G and the common opening-ratio variable U. Use the full normalized forward fourth clock X=c₃/G, numbering the stages from zero. The [symmetric clock relation](../sdirk-eight-nine-edge-native-symmetric-clock/README.md) gives the necessary integer equation

    S(G,U) = S_clock(G,2U,U²) = 0.

This polynomial has degree at most 36 in U: in the published tensor every term σʲπᵏ has j+k≤18; under σ=2U and π=U² the exponent is j+2k≤36.

Only the strict and mass clock rows are needed, indexed 0 and 1 in the [original integral clock system](../sdirk-eight-nine-edge-integral-clock-cofactor/README.md). In the native column order (constant, forward, rear, product), write their entries as r₀,r₁,r₂,r₃ and t₀,t₁,t₂,t₃. At the actual fourths these two bilinear rows vanish, with forward clock GX and the same unknown rear clock. Eliminating the rear coordinate by cross multiplication gives L(X)=a+bX+cX²=0, where

    a = r₀t₂−t₀r₂,
    b = G(r₁t₂+r₀t₃−t₁r₂−t₀r₃),
    c = G²(r₁t₃−t₁r₃).

No rank or nonzero fourth coefficient was used.

For the second equation, let n,d be the [primitive fourth numerator and denominator](../../lean/RKCert/ReviewedNative/SDIRK8FourthPrimitiveScalar.lean) at (U,X−1). Let e be the mass of the forward three-node interpolation, P and D its two spatial quadratics evaluated at GX, and let E be the shifted Legendre quartic at GX. With q₁,q₂ the two middle native complementary minors of the even-fit system, put

    F(X) = q₁ (e E d² − P n d) + q₂ n(D d − e n).

All expressions are integral polynomials. The raw fourth equation gives F(X)=0 at the true forward fourth under the hypotheses above. One way to see it from [the two proper cubics](../sdirk-eight-nine-edge-native-proper-fourth-cubics/README.md) is to multiply the forward cubic equation by its monic three-donor factor. Then q₂=Bq₁ by the [homogeneous interpolation identity](../../lean/RKCert/ReviewedNative/SDIRK8LegendreHomogeneousRatio.lean). The argument does not invert a minor, the cubic slope, or any difference between the actual fourth and a previous node. In particular these two equations remain necessary on the repeated clock-rank-loss component. Since n has degree at most three and d at most one, F has degree at most six in X.

## Eliminate the fourth without inverting c

Write F(X)=Σᵢ₌₀⁶ fᵢXⁱ, padding lost leading coefficients by zero. In the quadratic algebra with relation Y²+bY+ac=0, form

    Σᵢ₌₀⁶ fᵢ c⁶⁻ⁱ Yⁱ = r+sY,     N(G,U) = r²−brs+acs².

This is a straight-line computation over the original integer coefficient ring: the coordinates of Y(r+sY) are (−acs,r−bs). On any true tableau, Y=cX solves the monic quadratic, even if c=0. Substituting it gives r+sY=c⁶F(X)=0. Multiplication by r+s(−b−Y) gives N=0. Thus S and N vanish at the same U with no division by c. In a degenerate specialization the norm can vanish identically; it is not assumed to detect every abstract nonphysical pair.

## One complete section proves a nonzero original eliminant

Let R(G) be the resultant with respect to U of S and N, padded to degrees 36 and deg_U(N) over the original integer polynomial ring. A common finite root makes this determinant zero for every genuine diagonal, also if actual leading coefficients vanish. It suffices to establish that R is not the zero polynomial.

Specialize only these **integer polynomials** at G=3 modulo 1009. The [short certificate](section-exact.txt) gives deg S=36 with leading coefficient 174, deg N=404, and explicit polynomials A,B over the prime field satisfying

    A S + B (N mod S) = 1.

So S and N are coprime in this fibre. Because S retains its full leading degree, the padded resultant there is nonzero: if the second polynomial loses leading coefficients it contributes a power of 174 times the usual nonzero resultant. Resultants commute with the specialization, hence the original integer R is nonzero. Every actual diagonal annihilates this same R. No reduction map from the original coefficient field to the finite field was assumed.

## Replay and scope

With Python 3 and python-flint available, from this directory:

    sha256sum -c SHA256SUMS
    sha256sum -c INPUT-SHA256SUMS
    RK_RESEARCH_DIR="$(cd .. && pwd)" python3 -B section.py | cmp - section-exact.txt

The checker consumes all 19 rows of the native S tensor and the native integral word tables directly, checks the full 37 S coefficients and the displayed Bézout identity, and checks the whole U-degree-404 norm a second way using an exact three-donor division and a five-by-five determinant. It does not sample possible opening ratios, assume either pencil has full rank, or use the large valuation resultant grids. The individual physical inputs and the new arithmetic are distinguished from the unformalized composite resultant transfer.
