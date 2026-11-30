# Only finitely many diagonals for nine distinct ordinary weights and constant reverse numerator

For a strict ten-stage order-eight SDIRK over a characteristic-zero field, suppose the first row is the sole nonzero quadratic defect and has zero individual ordinary weight, and the other nine individual weights are nonzero at nine pairwise distinct abscissas. If their actual [nine-site reverse numerator](../sdirk-eight-silent-one-nine-site-pade/README.md) T is constant, there are at most **14,305 possible values of the diagonal γ** in an algebraic closure of Q. This is an upper bound, not a count of existing tableaux, an exclusion of that many actual roots, or finiteness of tableaux at an exceptional γ. It makes even the free-fourth-shape part explicit, but does not treat nonconstant T, repeated clocks, or the whole ten-stage problem. The real strict SDIRK8 interval remains 10–11.

## A third pure direction that is known before solving for any rear weight

Write g=γ, w for the actual reverse row, h for the cubic defect N g₂ (g₂ the quadratic defect), C=diag(cᵢ). At the saturated ten-stage flag the space of pure-four columns is Ann(W₃), where W₃ is spanned by bᵀCʲ, j=0,1,2,3, and w,wC. Its restriction to the nine ordinary stages has dimension three: the sole coordinate in the restriction kernel is the first axis, already pure. See the [saturated support proof](../sdirk-eight-silent-one-eight-reverse-vanish/README.md#physical-support-without-a-distinct-active-clock-assumption). On these sites wᵢ=T/D′(cᵢ), with D the monic nine-node polynomial and T constant nonzero. Thus the vector of values of L=70ℓ₄ (ℓⱼ monic shifted Legendre) is pure: its four b moments vanish by ordinary precision seven; its w and wC moments vanish by cardinal interpolation since degrees 4,5 are below 8. The first coordinate is irrelevant to these six tests. The vectors h,Ch are already pure. In the genuine quintic sector their polynomials on the nine sites have degrees 5,6, while L has degree 4, so the three are independent. Consequently every actual pure-four read restricts to span{h,Ch,L(c)}, notably both τ=Ac³−c⁴/4 and α=Ah. This gives **two separate actual fifth equations**, not just a determinant eliminating τ against α.

The [degree-at-most-four](../sdirk-eight-nine-active-constant-quartic-excluded/README.md), [nonunit quintic](../sdirk-eight-nine-active-constant-nonunit-quintic-excluded/README.md), and [pure quintic](../sdirk-eight-nine-active-constant-pure-quintic-excluded/README.md) cases already have characteristic-zero exclusions. In the remaining mixed quintic the actual physical second and third clocks are both non-Gaussian by their [separate literal closure](../sdirk-eight-nine-active-constant-mixed-literal-gauss-excluded/README.md). No other avoidance of Gauss nodes is assumed here.

## The fourth shape, including the genuinely free alternative

Use physical front clocks gA,gB,gs in chronological order, and normalized front amplitudes a,b,H₄(s). Here 2v²=1, A=2+2v, B=2−2v or 3+4v, m=0 or (1+6v)/2, a=(A−1)/2, b=(B−1−m)/2, and H₄ is the [true normalized fourth cubic](../sdirk-eight-nine-active-constant-quartic-excluded/README.md#which-existing-physical-facts-carry-to-nine-active-rows). Write M=20ℓ₃, H=L(gA)L(gB), V=(B−A)H, and let Z₀=aL(gB)(B−Y)+bL(gA)(Y−A), Z₁=M(gA)L(gB)(B−Y)+M(gB)L(gA)(Y−A). The normalized profile h is
```
V h(Y)=Z₀(Y)L(gY)+e [V M(gY)−Z₁(Y)L(gY)] .
```
Set D₀=[V M(gs)−Z₁(s)L(gs)]/[(s−A)(s−B)], N=[V H₄(s)−Z₀(s)L(gs)]/[(s−A)(s−B)]. Both are exact polynomial quotients, with eD₀=N. All equations in this packet are built over the original ring Q(v)[g,s,u], with residue arithmetic used only after the degree bounds.

* If D₀=0, necessarily N=0 without deciding e. The first has the genuine g² factor. The cubic-in-s padded resultant Resₛ(D₀/g²,N), computed by the three-by-three Bézout matrix, has the true factor g⁶H³. These are nonzero at an actual tableau. After exact division the diagonal polynomial has original degree 21 and remains degree 21 at both proof places. This one degree-21 set is shared by the two rear geometries for the same front. No division by D₀ was used on this branch.
* If D₀≠0, e=N/D₀. The quintic requires σ=Z₀′D₀−Z₁′N≠0; since gH≠0 we also use σ₀=σ/(gH), of (g,s)-degree (6,2), up to a scalar. The formula for h is thus valid even if a nonliteral stage is Gauss or h vanishes there.

## Two physical fifth minors and a paid fourth pivot

Use the [three actual predecessor moments](../sdirk-eight-nine-active-constant-quartic-excluded/README.md#a-true-degree-five-gate-at-physical-five) at the normalized fifth clock y with amplitude h(y). They determine its three strict taps at A,B,s by the distinct-node Vandermonde, and its two reads τ,α. The fourth uses two predecessor clocks. For a column Z kill its h and Yh contributions at A,B with
```
r_Z(Y)=ab(B−A)Z(Y)−h(Y)[b(B−Y)Z(A)+a(Y−A)Z(B)] .
```
Here and below all clock columns/read normalizations differ from physical ones only by the same nonzero powers of g. For Z=L use L(gY). At physical four Δ_L=r_L(s)/[(s−A)(s−B)] cannot vanish: the two literal-value rows of h,Yh are independent. If the third direction L were also in their span on these three rows, both r_τ(s) and r_α(s) would vanish. After dividing each by the two true literal gaps, the latter are nonzero constants at the star head, and are quadratics with nonzero original two-by-two Bézout determinant at the arithmetic head.

At the actual fifth, r_L(s)r_Z(y)−r_Z(s)r_L(y)=0, separately Z=τ,α. Clear the true shape and Vandermonde denominators as in `front.py`. Both polynomial expressions exactly divide by (y−A)(y−B)(y−s)(s−A)²(s−B)², all actual gaps. They have degrees (y,g,s)=(3,23,5). The three-by-three Bézout determinant of the cubic pair, a padded resultant up to sign, is a genuine necessary condition even at a leading drop. Its original (g,s)-degree is (138,27). The exact product removed, up to nonzero constants, is
```
Δ_L³ D₀² σ² g¹² H⁴ .
```
Every division multiplies back in the original ring, not only after evaluating g. The paid front polynomial E(g,s) has degree (30,11). No per-weight equality or unidentified fifth has been substituted.

## Six physical pegs and two separately cleared rear projections

Set x=1−g, c=x−gu, d=x−g(2−u) or x−2gu, k=1+2u−u². The [actual rear ratio derivation](../sdirk-eight-nine-active-constant-nonunit-quintic-excluded/README.md#the-rear-fixes-the-diagonal-before-the-literal-head-is-used) gives normalized ratios w/b equal to 1,k,R/S, respectively, with (R,S)=(k,1) or (−kJ,H₃), H₃=−2+u+4u²−u³, J=2+3u−12u²+4u³. All denominators and k,R are nonzero. The actual affine line ρ passes through h(x/g),h(c/g)/k,Sh(d/g)/R. Its collinearity gives U after removing u(u−1)(u−2) or u². For the present nine-node unit-quintic reduction the monic quartic Q and common scale λ obey
```
h(Y)Q(gY)=λ L(gY)ρ(gY),  Y=A,B,s;
Q(x)=λL(x),    kQ(c)=λL(c),    RQ(d)=λS L(d).
```
These facts follow from the [global corrected cardinal identity](../sdirk-eight-nine-active-constant-mixed-literal-gauss-excluded/README.md#a-division-free-scalar-reduction-that-also-fixes-every-rear-row). In particular the rear equations need not divide by h. Form the six-row coefficient determinant, calibrating ρ once from x,c and separately from x,d; write p=c,d according to the choice. Source multiplication-back removes common factors k⁴D₀²(s−A)(s−B)(gs−x)(p−gA)(p−gB)(p−gs). At star remove u⁴(d−x)(d−c) from the c-calibration and u(d−x)⁴(d−c) from the d-calibration. At arithmetic remove u⁶ or u⁶J³. Also remove gH from U; from each determinant remove (x−gA)(x−gB)H³ times the appropriate g-power: 7/4 for the two star calibrations, 9/9 for arithmetic. The normalized original grades (u,g,s) are (2,11,3),(5,16,6) or (6,11,3),(8,16,6) for U and either of the determinants F_p.

A finite common u forces the padded original Πₚ=Resᵤ(U,Fₚ) to vanish. The max-weight matching on every nonzero term of its Sylvester determinant proves the bounds (g,s)≤(87,27) at star or (184,58) at arithmetic; the latter fourth cap is 58, not the coarse 60. Over the original ring the leading u coefficients of both entries are exactly divisible by σ₀. The highest Sylvester column is therefore divisible by σ₀, so the **original** Πₚ is divisible by σ₀ even without constructing its full integer coefficient array. At arithmetic divide by this physically nonzero polynomial, giving the true bounds (178,56). Both proof places retain all the stated degrees. No converse from a zero padded resultant to the existence of a finite compatible gap is used.

## Diagonal cap and reproduction

For each anchor, form the characteristic-zero polynomial Gₚ=Resₛ(Πₚ,E), using the paid Πₚ. It vanishes at every regular physical diagonal (finite common s implies this irrespective of specialization). Its g-degree is at most 87·11+30·27=1767 or 178·11+30·56=3638. At both 30119 and 30137, both v embeddings independently give **exactly** those full degrees to both outputs after coefficientwise reduction. In particular Gₚ≠0, there is no leading-coefficient loss, and the original gcd degree is bounded above by the modular gcd degree. Both original determinants can be normalized over the local valuation ring, since their defining input leading coefficients, the removed σ₀ and the prescribed divisions reduce to the indicated nonzero polynomials. Equivalently Gauss's content lemma over the split DVR permits σ₀ division before reduction, as its coefficient content is a unit; the displayed exact degree tests apply to the resulting whole polynomial. Each modular common divisor and the Bézout identity of the divided pair are checked explicitly.

| literal head | regular star rear | regular arithmetic rear | singular fourth, both rears together |
|:---|---:|---:|---:|
| star | 1767 | 3001 | 21 |
| arithmetic, per v | 1767 | 2970 | 21 |

On the star head every polynomial involved is either rational or v times a rational polynomial; the two v signs thus produce the same candidate set, as checked coefficientwise rather than assumed by reversing chronology. On the arithmetic head take both v signs. The sum bound is 1767+3001+21+2(1767+2970+21)=**14,305**. There need not be any actual tableau at any of these values.

Run `python -Bu certify.py` with python-flint 0.9.0 and SymPy. The [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8NineActiveConstantReverseFiniteDiagonal.lean) verifies 32 small fourth/front Bézout receipts from the two proof places at g=13 (degrees 27 or 56 against 11); `python -Bu stock.py LEAN EMPTY_DIRECTORY` verifies public imports. The larger full diagonal gcd degrees, original polynomial manipulations, and tableau lemmas are source-level calculations and arguments, not claimed as native Lean theorems. Independently, `python -Bu direct.py` sets g=11 at 20353 and g=23 at 28921, constructs both rear calibrations and reconstructs the actual nine-node polynomial from six linear rows on every surviving pair; it compares the cubic of missing nodes with the ordinary four-column fifth determinant using the literal predecessor taps. All 16 star or 42 arithmetic pairs fail, without using the new strengthened front resultant in that control.
