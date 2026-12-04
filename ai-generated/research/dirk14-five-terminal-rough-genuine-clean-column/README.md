# Five rough stages can precede a terminal clean stage without a clean-clock collision at nonsaturated grade eight

This is an exact **seven-column suffix**, not a twenty-stage tableau. Its point is to distinguish the surviving nonsaturated problem from the [saturated rank-sixteen exclusion](../dirk14-codimension-four-terminal-five-mark-obstruction/README.md). In forward physical order take a clean measured site, five distinct rough sites, and a clean measured terminal. Even with all seven usual complete adjoint constraints and the two additional order-fourteen scalar/marked equations on the clean column, the early clean site need not coincide with any of the subsequent clocks. No global size-eight rank, ordinary order, or forward row-sum condition is asserted.

Use normalized reverse clocks x, so the terminal is at zero; X=diag(x). Every local output weight can be set to one, with row rescaling for other nonzero individual weights. Write ℓ for the row of marks g (zero on the two measured sites), and d_j=bᵀXʲA−bᵀXʲ⁺¹/(j+1). The seven complete identities tested are d₀=d₁=0, d₂∈span(ℓ), d₃ and ℓA∈ℓP₁(X), and d₄ and ℓXA∈ℓP₂(X). The two extra identities on the measured column e are d₅e=0 and ℓX²Ae=0. Working in reverse stage order gives an upper triangular matrix, i.e. a lower triangular block in physical order.

## Construction

Let θ=67/50 and μ₀=1, μⱼ=jμⱼ₋₁/(θ+j) for j=1,…,5. Write μ for this polynomial moment functional through degree five. Choose x₁=1/10, x₂=1/2, x₄=1; with H=x(x−x₁)(x−x₂)(x−1), take x₃=μ[xH]/μ[H]=1267100/1322207. Set H₄=∏(x−xᵢ). There are four nonzero cardinal masses aᵢ giving μⱼ=∑aᵢxᵢʲ for j=1,…,5: the first four are a regular Vandermonde system and the fifth follows from μ[xH₄]=0. Set gᵢ=1/(aᵢH₄′(xᵢ)).

For the fifth rough clock take either real root w of

    22013602705269 w⁴ − 85134686892850 w³ + 122344629695625 w²
                     − 77438911125000 w + 18227406250000 = 0.

The code supplies h and the clean clock v as rational cubics in w. Set M₁=h and Mⱼ₊₁=wMⱼ+μⱼ for j=1,…,5. The fifth mark is fixed by g₅=w/[H₄(w)(h−∑ xᵢaᵢ/(xᵢ−w))], so Mⱼ=∑xᵢʲ/(gᵢH₅′(xᵢ)) using all five sites. The coefficients were found by solving the two polynomial moment conditions

* (Mⱼ₊₁/(j+1))ⱼ₌₁⁴ ∈ span{(Mⱼ), (μⱼ), (μⱼ₊₁)};
* (vʲ⁺¹/(j+1))ⱼ₌₁⁵ ∈ span{(vʲ), (Mⱼ), (μⱼ)}.

The first is the next cardinal compatibility after four rough sites; the second expresses exact primitive moments on the measured column using the two independent rough mass directions and its own diagonal. Neither criterion needs to be assumed sufficient: the replay constructs the actual seven columns and checks every labeled equation. It also verifies that the five nonzero marks lie on a quartic-over-affine graph with coprime numerator and denominator (use Q=x+1), as in the tilted scalar model.

The two clean clocks are approximately 1.13861127395 and 0.984310163832, each distinct from all five rough clocks of its own branch. This is local progress only: the global quadrature, marked moments, actual grade-eight rank, forward rows, and complete original tree conditions must still be met.

Run `python -B replay.py` with python-flint. The field calculations reduce modulo the irreducible quartic over the rationals; Arb isolates the real embeddings only for printing.
