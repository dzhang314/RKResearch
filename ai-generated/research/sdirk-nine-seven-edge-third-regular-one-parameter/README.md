# The remaining regular third-singleton prefix has one scalar parameter

Over a characteristic-zero field take a strict SDIRK tableau of ordinary order nine, width at most thirteen and exact active dependency depth seven. Suppose the ordinary cubic pure dimension is two, its ordinary singleton is at height k=3, and its first-pair parameter B=β is nonzero. For each of the eight possible shifted diagonals q in the original field K=ℚ(q), **one scalar w determines the unordered pairs of first and second shifts and the individual quadratic defects at all six stages through the singleton.** The two possible assignments within each pair are not identified. No fourth or fifth stages are reconstructed here and existence is not asserted.

Specifically the second product is P=n₃(w)/d₂(w), where n₃,d₂ have exact degrees 3 and 2 over K and are coprime in **the original K[w]**. Their coefficients in the original q-basis are in `parameter.json` (both levels ascending powers). There is no lost finite branch over a zero of d₂. This is a rational parameterization of a necessary early-clock shape, not a bound on the number of permitted w or a new stage bound. Secant rank drops, collisions between the first and second pairs, possible zero singleton defect, and all later order conditions still require their own tests.

## First goal: recover the true singleton without a weight or slope assumption

Use the normalizations of the [original coincidence exclusions](../sdirk-nine-seven-edge-third-singleton-clock-collisions-excluded/README.md). In particular N=A/γ−I, h=N1, Rⱼ=bᵀNʲ, e=2d for the ordinary quadratic defect, T=1/γ=7q+2, and the singleton shift is c=3q≠0. K=ℚ[q]/D₈ is the irreducible degree-eight diagonal field. The nonzero tall reading is λ=R₄,c F₃,c. Set D=2δ, the common second-stage doubled defect, not the diagonal polynomial. It differs from 0,1,B. The first physical pair is given by H₁=X²−2X+B−1 with e=B, the second by H₂=X²−sX+P with e=D. The source has h=0,e=1. They obey B−1≠0, P≠0. Write w for the remaining root of the monic second-height cubic (with multiplicity). Vieta gives

    s=6−w,  U=16+4wP,  V=(4−w)P−4(w²−6w+4),  D=U/16,  BV=U.

In particular U and V are units, since B,D≠0. There is no need to divide by w minus any occupied root. [Both true clock coincidences have been excluded](../sdirk-nine-seven-edge-third-singleton-clock-collisions-excluded/README.md); hence ξ=H₁(c) and ψ=H₂(c) are nonzero. No disjointness is assumed between H₁ and H₂.

For scalar polynomials write μ(f)=R₄ f(h); these are known normalized primitive moments at T. Let W₀,Wc be the two **individual R₄ readings** at the source and singleton. Put p₂=1+2c−c², E=e_c and J=μ[(X²−2X−1)H₂]. The true scalar cardinal H₁H₂ and the marked cardinal (e−B)H₂ have grades at most four. On R₄, supported on the six known rows, they give

    (B−1)P W₀ + ξψ Wc = μ(H₁H₂),
    (1−B)P W₀ + (E−B)ψ Wc = −B μ(H₂).

Adding eliminates W₀ and gives (E−p₂)ψ Wc=J. This includes J=0 or E=p₂, and does not compare individual weights at repeated first/second clocks. The actual third column is F₃,c=[B C₃(c)+k(c)E]/(6B), C₃=X³−6X²+3X+4, k(c)=(4+B)c−4B. The exact coefficient identity (B C₃(c)+k(c)p₂=-4cξ) and the live λ show

    L₀=6B λψ−k(c)J=−4c ξψ Wc ≠ 0,
    E=p₂−4cξ J/L₀.

Thus the specific denominator L₀ is paid by the *individual* singleton R₄ reading and the two already excluded clock collisions. No division by k(c), J, E or E−p₂ occurs.

## Second goal: solve the actual fourth-column constraint over K, including its zero-slope alternative

The [rooted fourth calibration](../sdirk-nine-seven-edge-third-source-equal-second-defects-excluded/README.md#first-goal-reduce-the-third-physical-row-to-one-value-of-β-in-the-original-degree-eight-field) derived before its D=1 specialization gives F₄=L₄(h)+a(h)d+(3/2)N²d. Here 24L₄=X⁴−12X³+30X²+4X−15 and a(X)=[(15−10X+X²)B+4X(X−6)]/(12B). This identity uses only the three nonzero initial clock/defect pivots and one genuine second F₂. Also d²−p(h)d=D N²d with 2p(h)=1+2h−h². Since F₄,c=0 by physical height, the true undivided equation is

    3E²+[4D a(c)−3p₂]E+8D L₄(c)=0.

To check its original factors put X₀=U−p₂V=Vξ, K₀=(c−4)U+4cV=Vk(c), L=6Uλψ−K₀J=VL₀, A=6p₂λψ+C₃(c)J, and Y=(15−10c+c²)U+4c(c−6)V−144p₂. Then E=UA/L by the exact coefficient identity above. Multiplication by the proved unit 48L²/U gives the original polynomial in K[w,P]

    F=144U A²+Y A L+24L₄(c)L².

Its exact bidegree is (6,3). Literal polynomial division by ψ X₀ has zero remainder in K[w,P], with both divisors already units on every physical solution. After normalization by a nonzero constant in K the quotient is d₂(w)P−n₃(w). Original Euclid in K[w] returns gcd(d₂,n₃)=1. Thus if d₂(w)=0 at a physical point, its actual linear equation demands n₃(w)=0 as well, impossible even in an extension field; no slope-zero or vertical component is discarded. No cancellation from a finite-field factorization is used.

With P fixed by this ratio, the two monic H₁,H₂ and the true E reconstructed above give the claimed six-stage data. An arbitrary parameter need not satisfy the necessary inequalities, the six-site quadrature, or later order conditions. The future two-site fourth and fifth tests have not been transferred here.

## Reproduction and independence

`python3 -Bu certify.py` performs the original arithmetic with SymPy 1.14 over the exact quotient of the irreducible D₈, verifies the zero remainder, the two true degrees, the full coefficient gcd, and the byte-identical array archive. The `--emit` option regenerates that archive. The standard-library `direct.py` avoids the fourth-column and singleton-pole formulas: using symmetric remainders at each true pair, it solves up to eight original scalar and marked R₄ equations for seven individual/pair readings and tests the independent actual undivided square. This checks all 10,609 pairs over one residue field and 2,620 pairs over a second, retaining rank and zero-singleton readings as distinct diagnostics. These controls are not the proof of an original coefficient gcd. `kernel.py` reproduces two small finite Bézout receipts and `stock.py LEAN EMPTY_DIRECTORY` checks fresh public imports. The rational reduction is an exact source proof rather than a native HasOrder theorem.
