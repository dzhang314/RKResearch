# The genuine mixed quintic cannot have a cubic-star fifth at silent eighth

There is no characteristic-zero strict ten-stage SDIRK tableau of order at least eight in the following chart:

* physical first is the sole row with nonzero quadratic defect and is ordinarily and reversely silent;
* the nine later clocks are distinct, eight stages have nonzero ordinary weight, and physical eighth is the further ordinarily silent, actually reverse-live row;
* T is genuinely quadratic and S=(X−ρ)L₄+ηL₃ is genuinely quintic with η≠0, up to common scale, with the shifted monic Legendre polynomials;
* the opening is the literal star and the **actual** fifth amplitude lies on the cubic through the earlier heads.

This closes the whole cubic-star fifth phase, including **coprime** S,T. Both orders of the two middle head clocks are included; there is no early Gauss, sign, or original endpoint-weight equality assumption. The [earlier one-hole exclusion](../sdirk-eight-mixed-quintic-star-cubic-ordinary-shared-eighth/README.md) is also covered. Other fifth chronologies, other supports, and the global real interval **10–11** are unchanged.

## A four-head shape with just one free coefficient, including all rank losses

Normalize a clock by γ≠0: X=cᵢ/γ, t=1/γ−1, U=t+1. The normalized terminal clocks at physical 9,10 are c=t−u,t, with φ(u)=u³−4u²−u+2=0, k=1+2u−u²≠0 and **2h(c)=k h(t)**. These are the [corrected physical reads](../sdirk-eight-silent-eighth-entire-arithmetic-closed/TERMINAL-WEIGHT-ERRATUM.md#what-the-actual-reads-give). The true ordinary signed law is bᵢhᵢD₈′(cᵢ)=μT(cᵢ), μ≠0; it does not identify the original b₉,b₁₀. At a shared ordinary zero the actual amplitude vanishes, and conversely an ordinary zero amplitude forces T and S to vanish there. The [fourth](../sdirk-eight-quadratic-mixed-quintic-marked-fourth-weight-independent-eighth/README.md) and [fifth](../sdirk-eight-mixed-quintic-fifth-hole-weight-independent-eighth/README.md) repairs ensure these two actual head amplitudes are nonzero. The star and corrected rear reads give nonzero amplitudes at 2,3,9,10.

Let a=2+2v,b=2−2v, 2v²=1, be the ordered star clocks; s,y are the normalized fourth and fifth. Put E=(X−a)(X−b)=X²−4X+2 and H=(6−18X+9X²−X³)/8. The four actual amplitudes at a,b,s,y are H at those clocks. In normalized coordinates let

    L=X⁴−2UX³+9U²X²/7−2U³X/7+U⁴/70,
    C=X³−3UX²/2+3U²X/5−U³/20.

For V=L,C define l(V)=2(X−3)V mod E, the affine interpolant of V/H at a,b. Write l=l(L), l꜀=l(C), D=(L−Hl)/E=d₂X²+d₁X+d₀, w=(C−Hl꜀)/E. The [fourth graph and true fifth symmetry](../sdirk-eight-mixed-quintic-single-hole-weight-independent-eighth/README.md#a-true-five-ordinary-node-parent-instead-of-the-old-endpoint-weight-comparison) give d=D(s)=D(y)≠0. As s≠y and d₁,d₂ have no common root, d₂≠0. Thus s+y=−d₁/d₂; write p=sy and Q=X²+(d₁/d₂)X+p. In particular d=d₀−d₂p, L=lH+dE+d₂EQ.

Scale S to give C coefficient one, legal by η≠0: S=P L+C, P linear, and T=P l+l꜀+νE by the first two literal reads. The other two read **dP≡νH−w mod Q**. This determines P exactly for every (t,p,ν), using only d≠0, not a shape determinant or a terminal weight. In the replay S,T both incorporate the same additional scale d d₂² to clear these original denominators. They are affine in ν, and the actual T still has nonzero quadratic leading coefficient. This parameterization also covers a head-shape rank loss in a different choice of homogeneous coordinates.

## Six necessary bivariate polynomials from two different calculations

**Cofactor and actual sixth.** Use only the [ordinary signed cofactor before terminal differentiation](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-tail-loss/README.md#actual-rank-two-tail-loss-and-signed-cofactor), D₈=λT²L+S R₃, λ≠0, deg R₃≤3, with D₈ monic on the eight ordinary sites. At a,b,s,y, interpolate the cubic J with values T(e)L(e)/H(e); it equals the negative rescaling of R₃. One need not take square roots: J=T l+E J₁, where dT≡HJ₁ mod Q and J₁ is affine. Its multiplication determinant H(s)H(y) is a physical unit. Pseudo-remainders are multiplied back in the original ring. The polynomial

    K₄(X)=[H(s)H(y)/d]·[T²L−S J]/[E Q]

is an ordinary nodal complement of the four heads at a true solution, up to a nonzero scale. The raw Q[u,t,p,ν]-polynomial construction cancels the exact factor d₂⁵d; it does not cancel a reduced clock gap. The genuine parents G=2S(c)T(t)−k S(t)T(c), Nₜ=K₄(t), N꜀=K₄(c) have (t,ν,p)-grades (31,2,2),(28,2,3),(28,2,3). They vanish at every physical tuple. Define K₂ by monic division of K₄ by (X−c)(X−t), keeping the quotient even at general trial parameters; at a true tuple K₂ is proportional to the nodal quadratic of the two missing ordinary stages 6,7.

The [actual sixth predecessor law](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-early-gauss/README.md#separate-reusable-sixth-identity-for-cubic-prior-heads) holds only for sixth, not a presumed seventh. Put Jₛ=(S−H T)/(EQ), deg Jₛ≤1, and E₆=(8X−56)d−9l. At physical sixth, E₆h₆=M₆ and E₆H−M₆=9d₂EQ. Cancel only the genuine four-head gap EQ(c₆/γ)≠0, obtaining

    Π₆=[E₆ Jₛ+9d₂T]/(d₂d).

The division is checked exactly. Π₆ is quadratic in X, affine in ν, and independent of p in this parameterization. The actual sixth is a common root of Π₆,K₂. Their fixed quadratic Sylvester resultant R₆ in X is accordingly a fourth necessary ν-parent, even if a specialized leading coefficient vanishes. No sixth amplitude, coefficient of E₆, or leading nodal coefficient is inverted.

**Ordinary cardinal masses.** Let W(V)=Iₜ((V(X)−V(Y))/(X−Y)), Iₜ(Yʲ)=Uʲ/(j+1), and let D₆=E·d₂Q·(X−c)(X−t). The unknown monic missing quadratic is X²+mX+n. Write S=S₀+νS₁,T=T₀+νT₁ and τ=μν, with the signed scale μ absorbing all fixed normalizations. At each of the four heads e the ordinary signed law and true degree-seven quadrature give

    H(e)·[W(X²D₆)(e)+m W(XD₆)(e)+n W(D₆)(e)] = μT₀(e)+τT₁(e).

Here W(D₈)(e)=Iₜ(D₈/(X−e))=bₑD₈′(e) for the eight-node D₈ after normalization. Its value is an actual integral, not an assigned mass. Form the four linear rows on (1,m,n,μ,τ) by taking the two remainder coefficients first modulo E, then modulo Q. The five signed 4×4 minors give (m₀,m₁,m₂,M,V), proportional to this vector **also at rank loss**, when all the minors are zero. The projective minor removals are exactly U² and Resₓ(E,d₂Q), both physical units; the original products are verified. The literal four-row change of basis, when needed for the independent check, multiplies this signed vector by d₂/[(b−a)(y−s)U²Res(E,d₂Q)] relative to direct nodal evaluation.

Let Ŝ=M S₀+V S₁, Ť=M T₀+V T₁ and B(X)=m₀X²+m₁X+m₂. The ordinary rear gives Ŝ(e)W(BD₆)(e)=Ť(e)² at c,t. The amplitude gap similarly gives 2Ŝ(c)Ť(t)−kŜ(t)Ť(c)=0. The actual sixth gives Resₓ(B,MΠ₆,₀+VΠ₆,₁)=0. All these homogeneous necessary statements are still true at zero projective minors; no original mass or monic pivot is divided.

In order, the six retained bivariate parents and their (t,p) degrees are:

| Parent | Construction | Grades |
|---|---|---|
| A | Actual amplitude gap from the mass minors | 72,8 |
| B꜀ | Actual cardinal at c from the mass minors | 60,6 |
| V₆ | Actual missing quadratic against the mass-scaled sixth quadratic | 122,12 |
| Lₜ | Resᵥ(G,Nₜ), ν variable | 81,8 |
| L꜀ | Resᵥ(G,N꜀) | 81,8 |
| Lₜ꜀ | Resᵥ(Nₜ,N꜀) | 76,8 |

Before these grades the exact removals for A, B꜀, V₆ are U⁸d₂⁴, U⁸d₂⁴ d·(d₂Q(c))E(c), U⁸d₂⁸. The unused symmetric cardinal at t is checked similarly. For Lₜ,L꜀ remove d₂⁴d E(j)(d₂Q(j)) at the indicated j; for Lₜ꜀ remove d₂²d H*, H*=d₂³H(s)H(y). All are original quotient-and-multiply-back divisions of physical units. At the cubic coefficient extension Q(u), division by a denominator involving u is checked using its adjugate/complement and rational polynomial norm, not by division in a reduced fiber.

## Original terminal heights; selection of a place does not assume a tableau reduces

Any physical p makes both Resₚ(A,B꜀) and Resₚ(B꜀,Lₜ) vanish. Their **exact original t-degrees** in Q(u) are 909 and 962. To compute them economically, use canonical degree≤2 coefficient representatives in u. The fixed determinants have u-degree≤2(8+6)=28 in both cases. Interpolation at 29 integers where both p-grades are preserved, plus a distinct exact holdout, reconstructs the actual determinant before reducing by φ; no physical clock or gap is set to such an integer. Only fixed numerical contents are cleared. The exact cubic scalar norms have degrees 2727,2886; their primitive gcd has degree **1413**. Its eleven irreducible integer factors, including multiplicities and leading coefficients, are in rational-height-components.json, and are multiplied back. The quartic of multiplicity 144 equals the monic d₂ and is removed on the physical guard. A finite common root kills every required fixed Sylvester by its homogeneous evaluation vector, even on a leading-degree drop.

At each rational prime 5023 and 16033, φ has three simple roots and 2v²=1 splits. All original rational denominators and integer height leading coefficients are units. For each suffix root take the joint gcd of six true height resultants among the bivariate parents. If an irreducible original component h has a residual irreducible factor missing from the **union over all three suffixes**, h is impossible: a place of Q[t]/h at that factor extends over the actual algebraic suffix, and at least one necessary original height evaluates to a unit for every suffix. Separability and degree preservation of each reduced h are checked; the computed original degree-909/962 height images also agree coefficientwise up to their nonzero normalization with the reduced determinants. This check removes seven height factors counting the forbidden d₂ quartic. The four remaining irreducibles have degrees 81,27 (integer leading 205),9 (leading 10),12.

For each remaining irreducible h, choose a **linear** place of Q[t]/h, possible at both primes, and test **all three** suffixes there. A characteristic-zero solution on h extends this chosen valuation: a single residue obstruction for all suffixes is enough to eliminate the entire original irreducible, including every real embedding. On every such fiber at least one actual bivariate parent retains its full p-grade. Hence the physical p would be integral and its reduction is a joint root; no tableau coefficient, y, s, ν, or original mass is assumed integral. Include also Resᵥ(G,R₆), with both ν-grades preserved before taking this fixed determinant in the representative residual t field. The 81-degree component already has empty p-gcd everywhere tested. In each of the other three there is one p-residue before the following original-field tests.

* **Degree 9.** In (Q[t]/h)[p] take the ordinary algebraic norms in u of A,B꜀,V₆. Divide them by all exact common factors with the true nonzero d. The original powers are respectively 6,3,6. The paid p-parents exclude the previously surviving residue. No reduction of d to zero has been used as a contradiction.
* **Degree 12.** Do the same with H*=d₂³H(s)H(y), a physical nonzero. The successive gcd degrees for the three original norms are (2,2,2), (2,1), (2,2,2); the remaining p-grades are 18,15,30. All p-residues are excluded. The procedure does not presume that the entire cubic H* divides each norm.
* **Degree 27.** The three 2×2 coefficient minors of the polynomial columns T₀,T₁ in powers of X have an exact **linear** common p-divisor in (Q[t]/h)[p], denoted C*(p). Split into **both** alternatives. If C*≠0, divide just this factor from each of the three original norms; its powers are 3,3,6. No p remains. If C*=0, the unique p=p₀(t) is an exact element of Q[t]/h. The actual λ(ν)=[X²]T is then affine of full degree and physically nonzero because T is genuinely quadratic. Each coefficient of T is divisible by its monic version in this field. After this exact substitution the genuine G,Nₜ,N꜀,R₆ have powers λ¹,λ¹,λ¹,λ² in each canonical u-coordinate **jointly**; dividing and multiplying back every coordinate gives nominal remaining ν-grades 1,1,1,4. These have full leading units for all three suffixes at both selected places and joint gcd one. Thus ν would have to be integral there but cannot reduce to any value.

All norm divisions above take place in the original irreducible terminal field, not a finite field. The norm is the determinant of multiplication by a+b u+c u² in the cubic algebra, so remains a necessary polynomial even if adjoining a terminal height splits that algebra. Every scalar denominator of a paid p- or ν-polynomial used locally is checked to be a unit at the selected prime. The initial components that need a missing-root witness and each retained component have their actual chosen leading-unit/quotient resultant assembled in the finite receipts. No equality of the two original terminal weights occurs in any step.

## Replays and formal scope

Run `python -Bu certify.py` and `python -Bu direct.py` from this directory with python-flint 0.9.0. The direct control at **all three** suffix conjugates of 16033 reconstructs every coefficient of all six bivariate parents from 124 sampled heights, genuine split s,y pairs and interpolation holdouts. It computes J on the four literal head values and cardinal weights by directly integrating the four omitted-node products. To rebuild the physical sixth polynomial it calculates the original moments of degree zero, one, two and three, with the actual A′h and fourth-order defect graph, at five trial sixth clocks. It does not evaluate the closed formula for E₆,Jₛ or call the symbolic cofactor/mass pencils for this reconstruction. For the local checks it further reconstructs the raw sixth/ν resultant and all four ν-parents from 26 split products at each selected height. It checks the shared original-field compensation against these directly reconstructed parents; both star orderings occur across the suffix places. The original field factors and compensated division algorithm are shared with the main run; an arbitrary finite-field collision is not substituted for them.

The [module-first, publicly importable stock Lean file](../../lean/RKCert/ReviewedNative/SDIRK8GenuineMixedQuinticEntireCubicStarEighth.lean) checks six source-bound packed polynomial Bézout identities, one per suffix at each place. The bounded digit guard makes the arithmetic coefficientwise without carries. These gates do not formalize the entire RK tableau implication. Run `python stock.py LEAN EMPTY_DIRECTORY` for the module and a separate downstream consumer.
