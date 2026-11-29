# The other literal-star fifth has a unique real mixed-quartic shape

In the real ten-stage strict order-eight SDIRK **one-defect, nine distinct nonfirst clocks, eight ordinary sites, one extra reverse-live ordinary silence, coprime genuinely quadratic T and genuinely mixed cubic/quartic S** chart, suppose the first four physical rows have the literal star head. If its fifth uses the *other* law (rather than the [excluded star-gap](../sdirk-eight-quadratic-coprime-mixed-quartic-star-gap-closed/README.md)), the normalized shape is uniquely determined up to common scale by just **t=1/γ−1 and q=sY**, where s,Y are the fourth and fifth normalized clocks. The four true head readings have rank four even when one of their amplitudes vanishes. This reduces the search; it does not exclude the remaining rank-four shapes or move the global real **10–11** interval.

## The exact physical fifth laws

Write x=t−4,
[
 n=x^4+30x^2-40x+105,qquad d=8x^4+20x^3+180x^2+100x+220.
]
The plus and minus literal clocks are A,B=2±√2, E(X)=(X−A)(X−B). In the normalized `Γ=t+1` clock the literal head amplitude is
(8H(X)=6-18X+9X^2-X^3).
Use the [actual two forward fifth taps and nonzero fourth graph pivot](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth), whose validity on this coprime mixed-quartic chart is justified in the [physical graph proof](../sdirk-eight-quadratic-coprime-mixed-quartic-star-gap-reflected-reconstruction/README.md#original-data-and-true-stage-guards). The implementation reconstructs their source, including all normalizations:

* 1120 Q₅=(2Y−3s+1)[n(s+Y)−d].
* Both actual residuals 1120 P_A, 1120 P_τ equal −[n(s+Y)−d].

On the second law, (n(s+Y)=d). Since the actual two fifth slopes cannot vanish together, the physical response is (h_5=H(Y)), without dividing by either particular slope. Also (h_4=H(s)), and (h_A=H(A),h_B=H(B)
e0). In any ordered field (3n=3x^4+10(3x−2)^2+275>0); there is no zero denominator. Let (sigma=s+Y=d/n).

## A real obstruction to losing rank

Let (C,L) be the normalized monic shifted cubic and quartic Legendre columns; the true head shape obeys (H(i)T(i)=aC(i)+bL(i)) at the four distinct i=A,B,s,Y. This is a linear map on the five coordinates (T₀,T₁,T₂,a,b). On ordinary nodes (h(i)
e0) by the true signed cofactor. Since at most one head node can be extra silent, at least three of these four H values are nonzero. The three columns H,XH,X²H are independent by the Vandermonde on those three pegs. If all five columns have rank below four, both C and L therefore admit **quadratic** interpolants (T_C,T_L) with (H(i)T_Z(i)=Z(i)). If any one H(i)=0, this would force C(i)=L(i)=0. Their exact resultant is a nonzero rational constant times ((t+1)^{12}), and (t+1=1/gamma
e0). Thus rank loss already fails on every actual zero-response head.

Otherwise normalize each Z=C,L on A,B by the affine polynomial ℓ_Z matching Z/H there and define
(D_Z(X)=(Z(X)-ell_Z(X)H(X))/E(X)).
Both degrees are at most two. A quadratic (T_Z) must be (ell_Z+k_Z E), hence (D_Z(s)=k_ZH(s),D_Z(Y)=k_ZH(Y)). Directly from the fifth law (d[X^2]D_L+n[X]D_L=0), so (D_L(s)=D_L(Y)). The **actual** fourth graph requires (D_L(s)
e0): the star's two corrected literal forward readings both have residual 1/4, while both would vanish at a zero Legendre pivot. Therefore (H(s)=H(Y)). Since the clocks are distinct, the cubic H identity gives
[
 q=sigma^2-9sigma+18 .
]
The C interpolant now gives (D_C(s)=D_C(Y)), or (d[X^2]D_C+n[X]D_C=0). Direct source expansion is a nonzero constant times
[
 f(x)=x^6+15x^4+40x^3+135x^2-600x-1175 .
]
But the squared real clock separation becomes
[
 [n(s-Y)]^2=-3d^2+36dn-72n^2=:Delta(x).
]
There is no ordered-field solution of (f(x)=0, Delta(x)ge0). The [portable ordered-ring proof](../../lean/RKCert/ReviewedNative/SDIRK8CoprimeQuarticAlternateStarRealRank.lean) checks a positive integer M and six positive integer weights with
(MDelta+720M+sum_i w_i h_i(x)^2=f(x)Q(x))
as an identity in every commutative ring. The right side would vanish; the left is strictly positive. No root approximation, choice of field place or postulated positivity of a stage weight is used. Independently the rational Sturm root count of f is 4−2=2, and the Sturm–Tarski sign sum of Δ on its roots is 2−4=−2. The ordered-field obstruction applies, in particular, to real coefficients. It is not claimed over arbitrary unordered fields.

## Compact reconstruction

In variables X,q,t take the polynomial node (K=E(X)(nX^2-dX+nq)). Reduce (H,XH,X^2H,-C,-L) modulo K through a common factor n³ (three fraction-free reduction steps from degree six). The four X coefficient rows form a 4×5 polynomial matrix. Its signed column minors have only the common nonconstant factor (n^{10}), already a genuine unit. Use **one common scale** by dividing all five signed minors by the same n¹⁰. The exact (q,t)-degree pairs are (2,14),(2,14),(1,14),(2,12),(2,11). Rank four proves that not all five values vanish, so these are bona fide projective coordinates of the actual shape everywhere on this real chart. The exact identity (HT-S=Kcdot M_1(X)), (M_1) affine in X, is also replayed directly. Swapping physical s,Y does not change the projective shape; future chronology still must handle their physical labels when required.

## Reproduction

These short scripts use python-flint 0.9.0 and the [star-head source](../sdirk-eight-quadratic-coprime-mixed-quartic-star-gap-reflected-reconstruction/README.md) and its documented upstream original taps. No large projection cache or finite field is needed.

    python -B -u real_rank.py
    python -B -u shape.py
    python -B -u ordered_certificate.py

The last command checks the Lean source byte-for-byte; RK8_EMIT=1 regenerates it. Its terminal theorem runs on stock Init Lean 4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1. Derivation of the four physical readings and the matrix reconstruction are source/math proofs, not asserted to be formalized all the way from Runge–Kutta axioms.
