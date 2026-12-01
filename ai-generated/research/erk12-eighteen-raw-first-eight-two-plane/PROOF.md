# The two-plane classification in the all-eight-before-first wholly raw chart

Status: exact written mathematics, independently checked against small symbolic rank computations and exact Legendre-ratio receipts. Not yet a Lean theorem. In the width-18, order-12, wholly raw chart with exactly eight nonorigin zero weights all preceding the first nonzero living abscissa, the second genuinely different nonzero living abscissa has one of four algebraic ratios to the first. A positive numerical raw origin debit is therefore impossible in this subcase. No exclusion of width 18 or of all eight-before-first tableaux is claimed.

## The actual two-plane

Let the coefficient field have characteristic zero. The original strictly lower-triangular 18-stage tableau has order twelve, and F6 is supported on the original zero weights. Write E_j and F_j for its numerical rooted profile and pure homogeneous defect spaces in grade j (tree order at most j+1). The published rank ingress and no-living-spill results give dim F5=5 and dim F6=6. Midpoint polynomial separation yields dim E5=11 and dim E6=13 and unique scalar models of degrees at most five and six, respectively, modulo the corresponding F_j. The k-th power of the abscissa is the scalar model of the normalized clock tree in grade k.

Let i,j,k be the first physical occurrences of the first, second and third genuinely new nonzero living abscissae. Existence follows from the six distinct signed nonunit scores; the original physical choices are made by least eligible index, not inferred from an arbitrary three-row bundle. Write x=c_i, y=c_j/x, z=c_k/x. All eight original nonorigin zero weights are before i. Include the literal origin whether its own weight is zero or nonzero, so the selected raw-plus-origin coordinate space has width nine.

For l=5,6 let K_l be the kernel of the restriction of E_l to these nine coordinates. Its scalar-model map is injective: a zero model is in F_l, supported on raw rows, and vanishing on them forces the original vector to be zero. Scale the polynomial argument by x so the living evaluation for a model P is P(c_v/x). Each model in K_l is anchored P(0)=0 since the actual origin is among the nine coordinates. For l=5 the first advance is paid at every living row: the actual value of A times its vector at physical row v is x (JP)(c_v/x), with J the formal primitive having constant zero. This follows by the graded primitive defect and the original whole F6 rawness; it does not replace actual raw evaluations by their scalar models.

At the first receiver, every predecessor contributes zero: the origin and all raw coordinates are zero by definition of the kernel, and each earlier living clock is zero. Thus (JP)(1)=0. If the vector is also zero at the first two living labels then P(1)=P(y)=0, and the same strict argument at the first three receivers gives (JP)(1)=(JP)(y)=(JP)(z)=0. The primitive has double roots 0,1,y and the further distinct root z, and degree at most six, hence is zero. Thus original evaluation at i,j injects K5 into the two-dimensional scalar space of pairs. Since dim E5=11 and the restriction has at most rank nine, K5 is exactly two-dimensional and the raw-plus-origin restriction has rank nine. The larger E6 restriction still has rank nine and K6 is exactly four-dimensional.

Let S be the two-dimensional scalar image of K5. Multiplication by the original diagonal c/x and one advance A/x send K5 into K6 and induce X· and J on scalar models. The diagonal preserves zero raw coordinates; the advance does as well because all selected raw rows precede i, and every possible earlier living contributor has clock zero and hence anchored evaluation zero. The already-verified graded lift applies to actual A and actual C, not an abstract interpolant. Consequently
  S ⊆ {P∈K[X]: deg P≤5, P(0)=0, (JP)(1)=0},
  dim(S+XS+JS)≤4.

At the true second receiver j, for every P∈S the only possible nonzero prior evaluations are at original living old-clock x positions. All such evaluations equal P(1), regardless of how many original stages share x. Therefore
  (JP)(y) = α P(1),
  α = (1/x) times the sum of original A_{j,l} over l<j with b_l≠0 and c_l=x.
This is an individual original row computation using one fixed aggregate coefficient. It does not assume the first x-stage has the whole tap or that the other x-stages can be deleted individually. The coefficient α is common to every polynomial in S.

## Exact classification of the possible scalar planes

Put ℓ(P)=(JP)(1). Let P be a monic minimal-degree nonzero member of S, of degree d, and let Q be a monic second basis member of degree e>d. A polynomial whose primitive has zero nonzero-clock evaluation cannot be a single nonzero monomial; in particular d≥2. Write F=JP, G=JF. If e≥d+2, P,XP,Q,XQ have distinct leading degrees and span a four-dimensional space that must contain F. Since deg F=d+1<e, this would imply F∈span(P,XP). But F=(u+vX)P and anchored P imply u=0 by the lowest nonzero monomial, then P is a monomial by comparing every primitive coefficient, contradiction. Thus e=d+1 and d∈{2,3,4}. Put n=d+2.

If Q−XP is proportional to P, adjust Q by a multiple of P to have Q=XP below (β=0). Otherwise L=span(P,XP,Q,XQ) has dimension four. In this case F∈L, and the subspace of L of degree at most d+1 is span(P,XP,Q). Since F∉span(P,XP), adjust Q by a multiple of P and write uniquely
  Q=(1−β)XP + β(n−1)F,
with β≠0 and normalization preserving its leading coefficient one. By parts ℓ(F)=−ℓ(XP), since F(1)=0, so ℓ(Q)=0 reads
  [1−nβ] ℓ(XP)=0.

### First possibility: β=1/n

The plane is span(P,XP+F). The identity J(XP+F)=XF gives
  S+XS+JS=span(P,XP,F,X²P,XF).
Rank at most four yields a relation A(X)F'+B(X)F=0 with deg A≤2 and deg B≤1 and both nonzero. Over an algebraic closure the reduced numerator of F/F' is the product of all distinct linear factors of F: the logarithmic derivative has a simple pole with nonzero multiplicity residue at each root in characteristic zero. Thus F has at most two distinct roots. Since F(0)=F'(0)=0 and F(1)=0, it has precisely the two indicated roots, and
  F = const · X^a (X−1)^b, a≥2, b≥1, 3≤a+b≤5.
Conversely each of these six choices gives a plane: the displayed F satisfies the logarithmic derivative relation of coefficient degrees two and one, so exactly the required rank. The same form has ℓ(XP)=−(-1)^b a!b!/(a+b+1)! times its nonzero scale, hence this case does not also belong to the vanishing first-moment case.

At the true second receiver y, P and XP+F have equal values at 1, so their primitives must agree at y. This gives (y−1)F(y)=0, impossible for y distinct from 0 and 1. All six planes are eliminated without any real-order argument.

### Second possibility: ℓ(XP)=0 and β≠1/n

Here G has multiplicities a≥3 at 0 and b≥2 at 1 with degree n≤6. If β=0, P,XP,X²P,F are independent and JQ lies in their span by the rank bound. If β≠0, the allowed span can be written P,XP,F,XQ. In both situations comparison of leading coefficients of JQ and XQ yields
  JQ = ρP+σXP+τF+(1/n)XQ.
Use J(XP)=XF−G and F=G', P=G'' to obtain
  (nβ−1)G = A_2(X)G'' + B_1(X)G',
  A_2(X)=ρ+σX+(1−β)X²/n,
  B_1(X)=τ+[β(2n−1)/n−1]X.
At a repeated root of multiplicity t≥2, orders t−2 and t−1 in this identity force A_2 to vanish and B_1=−(t−1)A_2' there. Applying this at 0,1 gives
  A_2=γ X(X−1), B_1=γ[(a−1)−(a+b−2)X], γ=(1−β)/n.
If β=1, these conditions force A_2=B_1=0, contradicting its computed B_1 linear coefficient; hence γ≠0. Comparing the linear coefficients gives
  β=(h+2)/(n+h+1),  h=n−a−b∈{0,1}.
In particular β=0 is impossible. For h=0 the complete list is
  G∝X³(X−1)²,  X³(X−1)³,  X⁴(X−1)²,
with β=2/(n+1). For h=1 necessarily n=6, a=3, b=2, and G=const·X³(X−1)²(X−λ) with λ≠0,1. Evaluating the displayed differential identity at λ gives
  2A_2(λ)[a/λ+b/(λ−1)]+B_1(λ)=0,
or (a+b+2)λ=a+1. Thus λ=4/7 and β=3/8. Conversely the second-order identity holds for these four choices: both sides have the stated multiplicities at 0,1, the remaining root if present, and the leading coefficients agree because γ n(n−1)+n(β(2n−1)/n−1)=nβ−1. Thus they really are the four exceptional rank-limited planes.

At the second receiver, Q(1)=(1−β)P(1) and
  JQ(y)=(1−β)yG'(y)+(nβ−1)G(y).
Subtracting (1−β) times the required relation for P gives
  (1−β)(y−1)G'(y)+(nβ−1)G(y)=0.
For h=0 this reduces to (y−1)G'(y)+G(y)=0, so y=a/(n+1). If b=3, P(1)=0 and the required equation for P would force G'(y)=0, whereas the reduced relation and G(y)≠0 force it nonzero. Hence only y=1/2 and y=4/7 survive in h=0. For h=1 the equation is (y−1)G'(y)+2G(y)=0. The simple extra root λ=4/7 cannot itself solve it, and division by G(y) in the remaining permitted cases gives
  7 − 3/y + (y−1)/(y−4/7)=0,
equivalently 14y²−14y+3=0. These are necessary scalar ratios, not constructions of tableaux.

## Applying the positive origin-debit condition

By the published axis-free raw-origin selection, strict positive rank debit for G_raw∩E6 relative to F6∩G_raw forces b_0=0 and gives a normalized raw numerical vector v with v−L6(c)∈F6. At every actual nonzero-weight stage both terms v and the pure difference vanish, so the actual living abscissa is a root of the fixed shifted Legendre polynomial L6. There are exactly nine physical nonzero output weights because the eight nonorigin zero weights and the origin are all zero; these are physical counts, not counts of distinct labels. In the real case, all their clocks lie among the six interior Gauss nodes. The signed nonunit score floor supplies at least six distinct labels with nonzero signed pooled mass; as there are only six possible ones, exactly these six Gaussian labels occur with nonzero aggregate mass. Individual weights inside a Gaussian fibre need not share a sign. If desired, positivity of each aggregate follows separately from the degree-ten squared Lagrange polynomial moment, without constraining individual weights or taps.

For the two first genuinely distinct nonzero original abscissae the preceding scalar argument uses separately their actual first physical occurrences. Only the two actual clock values need to be Legendre roots for the ensuing exclusion; no assertion of an individual original coefficient or of a chosen ordering of the Gaussian nodes by physical index is needed.

For the fixed L(X)=924X^6−2772X^5+3150X^4−1680X^3+420X^2−42X+1, the ratio candidates above cannot occur for a pair of its nonzero roots. For rational ratios 1/2,4/7, the integer Sylvester resultants of L(X) with the denominator-cleared L(X/2), L(4X/7) are 44 and 51 modulo 101, using primitive denominator factors 16 and 16807 respectively. For variable r, the resultant of L(X), L(rX) modulo 101 has remainder −6r−39 on division by f(r)=14r²−14r+3, and
  (50r+29)(−6r−39)+7 f(r) ≡ 1 (mod 101).
There is no leading-degree loss for these nonzero ratios. The rational quadratic f is irreducible, so a characteristic-zero common root with the resultant would make f divide it over Q, hence modulo 101 after division using its invertible leading coefficient 14; the displayed Bézout identity excludes this. The receipt RECORD.py checks the determinant modular values; it also checks all 36 positive real Gaussian box ratios by exact rationals as a separate independent comparison. Thus the positive debit is impossible in the all-eight-before-first case; equivalently any survivor here has G_raw∩E6=F6∩G_raw. This uses no terminal axis or normalized prefix rank comparison beyond the stated original exact-eight and raw conditions.

## Scope

No alternative subcase with seven earlier raw sites and a future raw one is covered: A may then take the origin-plus-raw restriction kernel out of itself, so JS⊆K6 would need separate proof. This argument does not exclude all-eight-before-first in the zero-debit case; it supplies the finite list of actual first-clock ratios there. The arithmetic receipts and proofs are written/not yet Lean checked.
