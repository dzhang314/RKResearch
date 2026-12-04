# Parametrizing the real virtual-quartic adjoint condition

The [thirteen-row causal cut](../dirk14-thirteen-row-virtual-quartic-adjoint-cut/README.md) gives two polynomial divisibilities at four distinct real virtual abscissae. Their real solutions, under the stated nonvanishing assumptions, can be generated from two shape parameters and a single real scale. Thus these equations need not be imposed in a numerical search. This classifies the scalar divisibilities only, not tableaux or their possible order.

Use y=1−x, and let Kf(y)=∫₀ʸf(t)dt. The virtual quartic P has four distinct real roots, none at zero; its scalar multiple is immaterial. We seek a nonzero π of degree at most four with π(0)=0, and affine U,V satisfying

    P divides K(yP)−Uπ,          P divides Kπ−Vπ.                 (1)

As in the physical problem, keep only choices with K(yP) nonzero at every virtual root; (1) then makes U and π nonzero there as well. Both the proposed parametrization and the proof below work over the reals; nonreal and multiple-root quartics, P(0)=0 and vanishing virtual data are outside this statement.

## Construction

For parameters b,k∈ℝ put R₀=1 and

    Rⱼ=binom(3,j) ∏_{i=2}^{j+1}(1/i−b),   1≤j≤3;   R(w)=Σⱼ Rⱼwʲ.
    π₀(w)=w R(w),
    P₀(w)=−k+Σ_{j=1}³ [j/(4−j)−k]Rⱼwʲ +(1/5−b)R₃w⁴.

Let λ=−k−1/3, V₀=k+bw and U₀=λk+[(k+1)/6+λb]w. The following are exact polynomial identities in w,b,k, verified by coefficient comparison (and independently by symbolic expansion):

    Kπ₀=V₀π₀+wP₀,
    K(wP₀)=U₀π₀+(λw+w²/6)P₀.                                  (2)

Here K integrates in w. Choose any real T≠0 and use w=y/T. Multiplying either P or π by a nonzero constant is allowed; U rescales accordingly, and V transforms under the change of variable. Thus (2) supplies (1) exactly. For the required regular real application, exclude b∈{1/2,1/3,1/4,1/5}, k=0, degree drops, zero or repeated/nonreal roots and zeros of U₀π₀ on P₀. Check physical node locations, the scalar quadrature, pole, and all other chronology conditions separately; the parametrization by itself does not establish them.

## Why every regular real solution is here

First, Kπ=Vπ cannot give a solution of interest. The coefficient of the lowest nonzero power of π forces V(0)=0. Then comparison of nonzero coefficients forces π to be a single monomial yᵈ, up to scale, with 1≤d≤4. Write P=y⁴+p₃y³+p₂y²+p₁y+p₀ with p₀≠0. The other equation necessarily has the form

    K(yP)=(u₀+u₁y)yᵈ+(λy+y²/6)P.                              (3)

The constant term of the quotient vanishes and its quadratic coefficient is fixed by the leading term. If d≥2, the linear coefficient gives λ=0, and the y² coefficient rules out d≥3 since p₀≠0. If d=2, comparison of the y⁴ and y⁵ coefficients gives p₂=p₃=0; a quartic y⁴+p₁y+p₀ has at most two distinct real roots since its derivative is strictly increasing. If d=1, the two highest nontrivial comparisons give p₃=30λ and p₂=360λ². Four distinct real roots require 3p₃²−8p₂>0 (the sum over all pairs of squared differences), whereas these give −180λ²≤0. This disposes of all exact-eigenfunction cases.

Now Kπ−Vπ is nonzero and vanishes at 0. If its degree were at most four while P(0)≠0, divisibility by P would make it zero. Therefore π has degree four, V=v+b y with b≠1/5, and Kπ−Vπ is a nonzero multiple of yP. Rescale P so that it equals (Kπ−Vπ)/y, and rescale U accordingly. Put π=yΣ_{j=0}³rⱼyʲ with r₃≠0. Set r₋₁=r₄=0. Then pⱼ, the coefficient of yʲ in this rescaled P, is

    pⱼ=(1/(j+1)−b)r_{j−1}−v rⱼ,     0≤j≤4.

In particular p₀=−v r₀≠0. Write K(yP)=(u₀+u₁y)π+(λy+y²/6)P. Coefficient one gives u₀=λv. Comparing the next four coefficients and substituting the preceding formula gives, with A=u₁−λb,

    (1/(j+2)−1/6)pⱼ = [A+λ/(j+2)]rⱼ,     j=0,1,2,3.

At j=0 this yields λ=−2A−2v/3. Put T=6A−v. Then

    pⱼ=[jT/(4−j)−v]rⱼ             (0≤j≤3),
    T j rⱼ=(4−j)(1/(j+1)−b)r_{j−1}  (1≤j≤3).

If T=0, r₀≠0 forces b=1/2, then r₁=r₂=0. Thus P=p₄y⁴−v(r₀+r₃y³). Its derivative is y² times an affine polynomial, so it has at most two distinct real roots. This case is impossible. If T≠0, the recurrence and r₀r₃≠0 exclude b=1/2,1/3,1/4. Consequently rⱼTʲ/r₀ is precisely Rⱼ above, k=v/T is nonzero, and P(Tw)/(Tr₀)=P₀(w), π(Tw)/(Tr₀)=π₀(w). This proves coverage without dividing by a real quantity that may still vanish. In particular the exact constant-U case is included whenever it passes the regularity checks; the proof did not divide by the slope of U or V.

Run python symbolic.py for the two identities over ℚ[b,k,w] and python example.py to recover the parameters independently from the [actual changed positive rule](../dirk14-virtual-quartic-cut-real-order-twelve/README.md). The latter uses outward intervals and tests the scale change at all four actual virtual abscissae. No statement about the remaining physical or scalar chronology follows merely from (2).
