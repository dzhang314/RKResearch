# The noninvariant eigenrow chart forces a live unit-abscissa alignment

**Statement.** Over a characteristic-zero field, suppose a strict width-eighteen ERK tableau has ordinary order twelve, minimum pure sextic rank six, and a nonzero first reflected residual that is a clock eigenrow. If the actual grade-nine annihilator is not clock invariant, then some strict ordinary order-twelve tableau of the same width has zero first reflected residual. Hypotheses include the existing field order-twelve floor at width seventeen and ordinary order-eleven floor at width sixteen, not a weighted order floor. This closes the full eigenrow/noninvariant reduction at minimum sextic rank. It does not exclude the aligned chart or the non-eigenrow chart, or produce a new numerical stage bound. This is a written proof with an exact scalar check.

Suppose no same-width aligned tableau exists. Use the exact literal terminal-copy fold and notation of the [third-retained-weight theorem](../erk12-noninvariant-eigen-third-retained-live/README.md): B is the literal strict width-seventeen prefix, S copies a physical earlier position x into original position 18, w is the folded output, Y is the reflected clock diagonal, h is the discrepancy in AS−SB, and d is the first reduced residual. In particular, d=−b₁₈h as rows, and the fold has ordinary order eleven. All physical indices here are one-based; 15, 16, and 17 are the last three retained positions, not renamed clock nodes. The theorem gives w₁₅,w₁₆,w₁₇≠0, y=Y₁₇,₁₇≠0, and λ=Y₁₆,₁₆/y outside {0,1,2}. The ratio d₁₇/w₁₇ is −y and d₁₆/w₁₆ is yλ(λ−2), so both are nonzero. The exact original profiles lift from the prefix through rooted size eleven. The true grade-nine kernel is exactly ker(d), and its grade-eight annihilator is span(d,dY). These use the actual width and ranks, not a scalar comparison space.

## 1. The third retained clock cannot repeat either of the two later ones

Suppose 15 shares the reflected clock z≠0 of a retained j∈{16,17}. Any same-clock vector of the true reduced E₉ drops to E₇ under the two measured strict clock escapes (and further to E₆ under the next measured escape). Moreover, for a vector supported on stages 15 and later, B³ gives zero by strictness. On E₇, ordinary order eleven equates its cubic tap wᵀB³v to wᵀY³v/3!, as in the preceding theorem.

If d₁₅=0, the coordinate vector e₁₅ belongs to the true E₉ and is such an eigenvector. Its reflected cubic moment is w₁₅z³≠0, a contradiction. If d₁₅≠0, the column dⱼe₁₅−d₁₅eⱼ is a nonzero such eigenvector in E₉. Its cubic moment then gives w₁₅dⱼ=wⱼd₁₅. Thus also the mass-balanced column wⱼe₁₅−w₁₅eⱼ lies in the true E₉ at that single clock, and drops to E₆.

Its exact original copy pairs to zero against every original pure grade-five column, by the genuine order-twelve product payment. Both the mass-balanced column and the pure column are copied exactly, so the ordinary signed pairing is w₁₅wⱼ(f₁₅−fⱼ). Both weights are nonzero. The two original positions therefore agree on F₅, hence also on E₅ by their common clock and the polynomial-plus-pure decomposition. The whole-clock E₉→E₅ lift makes them agree on all of original E₉. Their nonzero contrast lies in the original grade-nine annihilator and is a clock eigenrow. It is independent of the contrast with original 18, which has a nonzero coordinate at 18 while the new one does not. These two contrast rows would span the true two-dimensional annihilator by clock eigenrows, contrary to noninvariance. Thus the three retained clock ratios are pairwise distinct.

## 2. The true residuals force the third retained stage to be inert and unit

With ν the third retained reflected clock ratio and k its scaled discrepancy, define

$$
\nu\coloneqq Y_{15,15}/y,\qquad k\coloneqq d_{15}/(w_{15}y),\qquad
\alpha\coloneqq w_{17}B_{17,15}/(w_{15}y),\qquad
\beta\coloneqq w_{16}B_{16,15}/(w_{15}y). \tag{1}
$$

The known clocks give ν≠1,λ. At physical 15, strictness leaves only the taps to 16 and 17. Let \(H(X)\coloneqq \tfrac13-(\lambda-1)(X-1)/(3(\lambda-2))\). The exact paid first and next two residuals, and the exact d-advance, give

$$
\begin{aligned}
\alpha+\beta &= \nu+k,\\
\alpha+\lambda\beta &= \nu^2/2+k/2,\\
\alpha+\lambda^2\beta &= \nu^3/3+kH(\nu),\\
-\alpha+\lambda(\lambda-2)\beta &= k(\nu-1)/(2-\lambda).
\end{aligned} \tag{2}
$$

The third line uses the fact that the original order-twelve paid residual r₂ lies in the copied E₈ annihilator. Its scale at clock ratio 1 is 1/3; at λ it is \((-\lambda^2+3\lambda-3)/(3(\lambda-2))\), giving the stated affine interpolation H, including at d₁₅=0. The fourth line is the actual paid relation dB=d(Y−yI)/(2−λ), after scaling. In particular (2) never divides by d₁₅.

Solving the first two equations, let F be 6(λ−2) times the third residual (left minus right) and G be 2(λ−2) times the fourth, with α,β so replaced. They are affine in k, with

$$
\begin{aligned}
[k]F &= -3\lambda^2+5\lambda+2(\lambda-1)\nu,\\
[k]G &= -\lambda^2+\lambda+2\nu,\\
([k]F)G-([k]G)F &= 4\nu(\lambda-2)(\lambda-\nu)^2(\nu-1).
\end{aligned} \tag{3}
$$

The last equality is an actual polynomial certificate; `check.py` verifies it directly, not by a generic numerical solve. As F=G=0 and λ≠2, ν≠λ,1, equation (3) implies ν=0. At ν=0 the fourth residual gives G=−kλ(λ−1), so k=0. The first two equations of (2) now give α=β=0, since λ≠1. Therefore the original-order weighted fold has nonzero w₁₅, reflected clock zero at 15, both retained taps B₁₆,₁₅=B₁₇,₁₅=0, and d₁₅=0, hence h₁₅=0.

Return to the actual eighteen physical coordinates. The original and folded abscissae on the retained rows coincide. The earlier duplicate representative x has the same nonunit clock as original 18, so x≠15. Consequently original b₁₅=w₁₅≠0. If x<15, strictness gives Aₓ,₁₅=0; otherwise x is 16 or 17, and that coefficient vanishes by the two retained tap identities. The actual equality h₁₅=A₁₈,₁₅−Aₓ,₁₅=0 then gives A₁₈,₁₅=0 too. The entire original column 15 is zero, not just a weighted sum of future taps. Move this live unit-abscissa stage to the final position, preserving the relative physical order of every other stage. Since its column is zero and it is now last, the simultaneously permuted tableau remains strict. True rooted conditions are permutation invariant. The native literal terminal absorption now gives zero first reflected residual at unchanged width and order. This contradicts the assumed absence of alignment.
