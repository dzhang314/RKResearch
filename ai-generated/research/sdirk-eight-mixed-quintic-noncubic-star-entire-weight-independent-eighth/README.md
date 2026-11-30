# The entire noncubic-star mixed quintic is excluded at a silent eighth

Over any field of characteristic zero there is no strict ten-stage SDIRK tableau of order at least eight with all of the following properties:

* the first row is the sole nonzero quadratic defect and has zero ordinary and reverse weights;
* the nine later clocks are distinct, eight stages have nonzero ordinary weight, and physical eighth is the further ordinarily silent, actually reverse-live row;
* the calibrated shape T is genuinely quadratic and S is genuinely quintic, of mixed Legendre form (X−ρ)L₄+ηL₃ up to scale, η≠0;
* the literal opening is star and the **actual** physical fifth amplitude does not lie on the cubic through the earlier heads.

This includes coprime S,T as well as a common ordinary root at physical 6 or 7. The [cubic-star exclusion](../sdirk-eight-mixed-quintic-star-cubic-entire-weight-independent-eighth/README.md) covers the other fifth chronology, so the **whole literal-star opening** in this sector is empty. The arithmetic opening is not covered. No unrestricted real ten-stage impossibility or eleven-stage endpoint change follows; the real interval remains **10–11**.

## The physical inputs

Normalize a clock by the nonzero diagonal γ, put t=1/γ−1 and U=t+1, and let s,y denote the normalized fourth and fifth clocks. The star clocks are a,b=2±2v, 2v²=1, in either order. Write E=(X−a)(X−b)=X²−4X+2, H=(6−18X+9X²−X³)/8. The physical amplitudes at a,b,s are H on those clocks. The [genuine fourth](../sdirk-eight-quadratic-mixed-quintic-marked-fourth-weight-independent-eighth/README.md) and [fifth](../sdirk-eight-mixed-quintic-fifth-hole-weight-independent-eighth/README.md) are nonzero. The [original fifth graph](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth) and the [weight-independent star slope repair](../sdirk-eight-mixed-quintic-star-lost-fifth-slopes-weight-independent-eighth/README.md) give y=(3s−1)/2 on this noncubic branch. All six named ordinary sites a,b,s,y,c,t are distinct. The normalized terminal c=t−u, where φ(u)=u³−4u²−u+2=0, has **2h(c)=k h(t)**, k=1+2u−u². We use [these two genuine amplitude reads](../sdirk-eight-silent-eighth-entire-arithmetic-closed/TERMINAL-WEIGHT-ERRATUM.md#what-the-actual-reads-give), not an equality of original output weights.

Let L,C be the monic shifted Legendre quartic and cubic on [0,U]. Write l,l꜀ for the affine interpolants of L/H,C/H on a,b, D=(L−Hl)/E, w=(C−Hl꜀)/E, d=D(s)≠0. If d₂,d₁ are the quadratic and linear coefficients of D, put V=d₂(s+y)+d₁. The [incumbent noncubic pencil](../sdirk-eight-mixed-quintic-noncubic-star-fifth-pivots-weight-independent-eighth/README.md) gives the actual fifth with

    F=4d(5−s)/3+l(y) ≠ 0,
    hF=F H(y)+V E(y)(y−s)=F h₅ ≠ 0,
    C₀=4(5−s)D(y)/3+l(y) ≠ 0.

The last inequality is the cited fifth-pivot exclusion. At full characteristic-zero grades the proof does not assume any of these three is a unit after reduction. It never treats reduction of a physical nonzero to zero as a contradiction.

Scale the mixed-shape coefficient of C to one: S=P L+C, T=P l+l꜀+νE, where P is affine. The exact ordinary shape law S=T h at the four heads determines these polynomials in the single coordinate r=P(y). Specifically

    ν=(d C₀ r+w_y)/hF,       w_y=F w(y)−l꜀(y)V(y−s),
    P(s)=(ν H(s)−w(s))/d.

This includes all head pencils, not only a cross-product normalization of full rank. In the actual symbolic pencil S,T share a factor in their calibration scale, (y−s)d hF; the mass construction uses S,T divided by s−y. These are fixed nonzero scales of the physical shape. See the cited pencil for the [actual ordinary cofactor](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-tail-loss/README.md#actual-rank-two-tail-loss-and-signed-cofactor) D₈=λT²L+S R₃ (λ≠0), the four-head interpolant J of TL/h, the ordinary quartic complement K₄=(T²L−SJ)/[E(X−s)(X−y)] up to tracked scales, and the physical sixth polynomial Π₆. The inherited four r-parents G,Nₜ,N꜀,R₆ are the actual terminal amplitude gap, K₄(t), K₄(c), and the fixed quadratic Sylvester determinant of Π₆ with the quotient K₄/[(X−c)(X−t)]. The underlying division for that last polynomial is monic with the quotient retained even on generic trial sites. At a true tuple physical sixth is a common root. This remains necessary if a leading coefficient drops; no sixth amplitude or sixth tap is inverted. Their r-grades are 2,2,2,6.

## Six bivariate equations that retain all missing-clock and mass-rank cases

Let N₆=E(X−s)(X−y)(X−c)(X−t), and let the unknown monic missing-clock quadratic for 6,7 be X²+mX+n. For a trial polynomial A put W(A)(X)=I((A(X)−A(Y))/(X−Y)), where I(Yʲ)=Uʲ/(j+1). At a root e, W(D₈)(e)=bₑ D₈′(e) by actual degree-seven quadrature. Write T=T₀+rT₁. At a,b,s,y, the true signed-weight equation is

    h(e) [W(X²N₆)(e)+m W(XN₆)(e)+n W(N₆)(e)] = μT₀(e)+τT₁(e),    τ=μr .

These are four rows on (1,m,n,μ,τ). The code takes the two coefficient rows modulo E, the corrected evaluation at s divided by E(s), and the scaled corrected evaluation at y minus F times the preceding row, divided by y−s. The transformation relative to the four literal nodal rows has determinant F/[(b−a)E(s)E(y)(y−s)]. The five signed maximal minors divided by the exact source factor U² are (m₀,m₁,m₂,M,A). They are proportional to the true vector, with **all zero** allowed at rank loss. Nothing divides by a mass minor.

Use the shapes Ŝ=M S₀+A S₁, Ť=M T₀+A T₁, the similarly scaled physical-sixth polynomial, and B=m₀X²+m₁X+m₂. The following six bivariate equations in (t,s) hold, with the input sign and scale used in the scripts:

| Parent | Original necessity | (t,s)-grades after exact physical factors |
|---|---|---|
| M₀ | 2Ŝ(c)Ť(t)−kŜ(t)Ť(c)=0 | 56,28 |
| M꜀ | Ŝ(c)W(BN₆)(c)−Ť(c)²=0 | 48,24 |
| M₆ | B and the scaled Π₆ have a common sixth root | 114,54 |
| Lₜ | Resᵣ(G,Nₜ)=0 | 61,34 |
| L꜀ | Resᵣ(G,N꜀)=0 | 61,34 |
| Lₜ꜀ | Resᵣ(Nₜ,N꜀)=0 | 60,37 |

For the first three, respectively, the source removes U⁸ hF² d²; U⁸ hF² d³ E(c)(s−c)(y−c); and U⁸ hF⁴ d⁴. For the last three, the removed products are respectively hF⁴ d⁵ E(t)(s−t)(y−t), hF⁴ d⁵ E(c)(s−c)(y−c), and H(s)hF⁵d⁵. Every division multiplies back in the original coefficient ring. All six polynomials remain necessary if either missing clock is an ordinary hole or all mass minors vanish. The four signed minors alone do not prove that any trial tuple is a tableau.

## Exact heights, not bounded-prime experiments

Compute Resₛ(M₀,M꜀) and Resₛ(M꜀,Lₜ) in Q[u]/φ[t], with the fixed original fourth-clock grades shown above. After clearing scalar contents their t-degrees are **2,681** and **3,084**. They vanish at every physical tuple, including when some specialized leading coefficient vanishes, because for a common finite s the homogeneous Sylvester matrix is singular. Their field norms have degrees **8,043** and **9,252**. Their primitive rational gcd has degree **3,807**, with **17 irreducible factors**, all retained. In [the compact factor inventory](terminal-components.json), the third part of each factor key is the linear coefficient modulo 997; it disambiguates the two degree-414 factors. The manifest contains a digest of every complete integer factor and its actual selected residue images. The exact replay refactors the gcd, multiplies back, and confirms the inventory byte-for-byte.

The integer arithmetic kernel uses no heuristic reconstruction criterion. For integer cubic coefficients use the weighted coefficient norm Σ|aᵢⱼₖ|5ⁱ (i is the exponent of u). Reducing u³ to 4u²+u−2 is nonexpanding since 4·25+5+2≤125. Thus this norm is submultiplicative. For a height Resₛ(A,B), n=degₛ A,m=degₛ B, the row-sum bound from expanding the fixed Sylvester determinant is ‖A‖ᵐ‖B‖ⁿ, bounding **every individual integer coefficient** as well. At split primes we interpolate the three cubic coefficients from all three simple roots of φ. A 4,096-point finite Fourier grid in t strictly exceeds the two determinant degree caps 2,688 and 3,096. The scalar Sylvester routine keeps the declared grades: a simultaneous degree drop gives zero, whereas a single drop contributes the missing leading-coefficient power with its resultant sign. Scalar degree-loss fixtures are checked against FLINT. CRT stops only past **twice the proven bound**; contents are removed afterward. At three unrelated additional prime/parameter choices the full specialized height polynomials also match independent FLINT resultants up to their content. No transform executable or saved CRT state is required.

## Local original-field cuts, including the apparent quadratic-shape zero

For each irreducible h the proof chooses **two** explicit degree-one places of Q[t]/h, from 977, 2711 and 5023. At each such place h has full degree and is squarefree; the indicated t is a simple root. For all three possible u there, at least one genuine parent retains its **characteristic-zero** s-grade. Thus the actual s would be integral at an extension of this place. Its reduction must be a common root of every paid s-parent. The same full-grade check is applied to r or ν whenever a second residue equation is needed. The proof does not assume the tableau as a whole or its independent shape coefficients integral. It is enough to extend any chosen base valuation to a field of definition of a putative solution: once a leading unit is present a finite root is integral. Therefore one obstructed place for all compatible u excludes the whole original irreducible, not just a subset of its embeddings.

* The degrees 6,46,66,108,414,414,825 have no common s after the raw six parents. For the degree-4 factor of multiplicity 66 the original s-degrees drop: reduction modulo the actual h gives 24 and 21 for M₀,M꜀; there is still a leading unit and their gcd is one at both places. No root at infinity is discarded merely because the global grades were higher.
* For (degree,multiplicity)=(4,12),(8,12),(12,9),(12,48),(30,6),(39,3) the potential residue is paid **over Q[t]/h before reduction**. In order the nonzero original masks are s−y; gcd(E(y),F); gcd(H(s),hF); gcd(V,F); d; and a linear divisor of F. Divide a common factor of a mask and **all three u-coordinates jointly**, repeating only while exact and multiplying it back each time. No inverse in a potentially split cubic tensor algebra is taken. The exact per-parent powers and resulting grades are in the replay. For the last mask define P* by P*L+C=0 mod E (the two-head multiplication determinant is nonzero on h), let J*=(P*L+C)/E up to its common denominator, and take gcd(J*(s),F). Except for (12,48), M₀,M꜀ alone then suffice; for (12,48) M₆ is also used.
* On the other degree-30 factor (multiplicity 3) define the monic **linear** D*=gcd(J*(s),J*(y)) in the original terminal field. Split both ways. For D*(s)≠0 pay exactly this factor from M₀,M꜀. For D*(s)=0 the unique s belongs to Q[t]/h. Substitute it exactly in the original r pencil. Its quadratic leading coefficient λ=[X²]T is genuinely affine in r, and its monic associate divides all three coefficients of T. The physical λ is nonzero. Original division of G,Nₜ,N꜀,R₆ by respectively λ¹,λ¹,λ¹,λ² (monic associates in the implementation) gives nominal grades 1,1,1,4. They retain an integral pivot and have no common r. No claim that a rank loss forces the actual T to vanish is needed.
* On degree 81 the single possible s residue (for one suffix at each place) gives full original r-grades 2,2,2,6 and gcd one.
* On degree 198 a residue where hF vanishes does retain a spurious r in the P(y) calibration. **It is not discarded on that basis.** Use the alternative physical coordinate ν and substitute r=(hF ν−w_y)/(d C₀) into the four original r-parents, clearing the denominator to their full grades e=2,2,2,6. In the original polynomial ring the first parent has the factor (hF d)²; the next two have (hF d)²C₀; the last has (hF d)⁶C₀². All factors multiply back and are nonzero before specialization. The resulting parents have (t,ν,s) grades (23,2,10),(20,2,12),(20,2,12),(64,6,36). At each apparent s they retain their full ν-grades and have gcd one, so no ν at infinity is missed. This consciously uses the published fifth-pivot theorem rather than assuming its conclusion in a residue field.

## Cold verification and what Lean proves

Use python-flint 0.9.0. In this directory run:

    python -Bu certify.py
    python -Bu direct.py
    python stock.py /absolute/path/to/lean EMPTY_DIRECTORY

The first command additionally needs an ordinary C++17 compiler named `c++`, compiles the bundled arithmetic-only kernel in a temporary directory, reconstructs both heights from scratch, and uses no network or precomputed height cache. The direct command does not need the C++ kernel. Over all three cubic conjugates of 5023 it recovers the entire arrays of the six bivariate parents on 116 heights by integration of literal omitted-node products, direct cardinal 4×4 minors and reading actual predecessor moments at five test sixth clocks. At each selected noncolliding terminal place it also constructs the 16 input coefficients of both shape calibrations as polynomials in s by interpolation with holdouts. The decisive compensated and actual-stage tests use those values; one degree-198 section compares all 32 source coefficient polynomials in full. At two places above the degree-6 terminal factor a terminal clock meets a head after reduction: the six necessary parent arrays there are evaluated as polynomial limits, by full interpolation over neighboring trial heights, not by division by that zero gap. Both star orders are checked. The supplied original terminal factors and exact source compensation are shared, so this is a direct input and local branch control, not a second proof of rational factorization. It recomputes the same nine finite unit receipts.

The [module-first stock Lean source](../../lean/RKCert/ReviewedNative/SDIRK8GenuineMixedQuinticEntireNoncubicStarEighth.lean) certifies nine source-bound no-carry integer Bézout identities for the aggregated local determinants. Each gate incorporates the actual height root and leading guard and the nonzero residual resultant (including both branches at the degree-30 shape alignment). All nine theorems are publicly imported by a separate consumer. These Lean declarations certify arithmetic receipts, not the full derivation from RK order conditions.

The computation imports the [public fifth-pencil source](../sdirk-eight-mixed-quintic-noncubic-star-fifth-pivots-weight-independent-eighth/), [common cubic-field and height arithmetic](../sdirk-eight-mixed-quintic-star-cubic-entire-weight-independent-eighth/), and the [earlier finite-place receipt machinery](../sdirk-eight-mixed-quintic-two-ordinary-holes-weight-independent-eighth/), with their public transitive dependencies. No part uses an equal-original-terminal-weight hypothesis.
