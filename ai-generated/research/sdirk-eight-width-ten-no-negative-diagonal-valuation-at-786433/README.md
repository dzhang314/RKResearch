# No negative diagonal valuation at 786433 for a width-ten order-eight strict SDIRK

If an ordinary strict SDIRK has order at least eight and at most ten stages over a characteristic-zero field, then at every place above p=786433 its diagonal γ has **nonnegative** valuation. This packet excludes negative valuations, independently of the finite-unit fibre calculation (it shares the same original polynomial inputs and a few arithmetic utilities). Combining it with [the proved unit obstruction](../sdirk-eight-width-ten-no-unit-diagonal-at-786433/README.md), **every conjugate of γ has strictly positive valuation**. Consequently the primitive integer minimal polynomial of degree d reduces to a nonzero multiple of Xᵈ: the leading coefficient is a p-unit and p divides every lower coefficient. For a reduced rational γ=A/B, this means p∣A and p∤B. This does not exclude positive valuation, prove that any admissible γ exists, or narrow the unrestricted 10–11 real stage interval.

## Which boundary is under discussion

Assume v(γ)<0 and put t=1/γ, so t is a nonzero element of the maximal ideal in an algebraic valued extension of ℚₚ. Set σ=u+v, π=uv from the two physical openings (v as an opening here is not the valuation). Use the [true integral tensors](../sdirk-eight-width-ten-six-projective-residue-obstructions/README.md) S,G,H₋,H₊ and the stated individual clock/even fourth wedges; all divisions used to derive them are already paid at the original tableau. Replace each F by t^degγ(F)F(1/t,σ,π). These are actual integral polynomials in t. The initial S at t=0, up to an integer unit at p, is

    π¹² (σ−π−1)³ (2σ−4π−1)³.

The S,G binary leading forms of degrees 18,15 at t=0 have no common projective zero modulo p, including the separate endpoint. Therefore proper reduction of the projective pair forces σ and π to be integral. Restrict G at t=0 to the three displayed lines: on P=(σ=r,π=0) its finite factors have degrees and multiplicities (1,5),(2,2),(3,2), with polynomials r, 4r²+r−2, 2r³−8r²+r+2. On A=(σ=1+r,π=r) the factors are r−1 and an irreducible degree-14 polynomial, both simple. On B=(σ=(1+4r)/2,π=r) there is one degree-15 factor; the t-leading E₀₁⁺ restricted to B is coprime to it at p, so no residue point survives on B. Every factor on its line retains degree, with separable, mutually disjoint reductions after its displayed multiplicity is taken out. Original coefficient and reduction computations are in base.py; no enumeration of rational roots alone is used. These line intersections account for 12·15+3·15+3·15=270 with multiplicity. We only use coverage of the support.

For a residue root of any listed factor choose an exact algebraic lift r₀ in the same completed algebraic closure. Separability supplies a lift of each chosen residue, and all p-adic embeddings of each field are accounted for by factoring its defining polynomial modulo p; the inspected leading coefficients and all denominators used by the tests are units there.

## The local valuation test (arbitrary ramification)

Use displacement variables (t,y,z) centred at a lifted point. For a true solution with all three displacements in the maximal ideal, divide the vector by a nonzero coordinate of smallest valuation and reduce. The result is a nonzero projective point where every first nonzero **original** homogeneous Taylor block vanishes: lower blocks are identically zero in the stated characteristic-zero field, and denominators are units at the proof place. Where a block gives a linear relation with unit z-coefficient, eliminate z. At t nonzero in projective direction, ordinary polynomial gcd in y/t over each full residue extension finds all slopes; at t=0 check the omitted projective endpoint by a polynomial retaining its full homogeneous degree. No common direction finishes that local branch.

If all possible directions have t nonzero and exact candidate slopes (a,b) account for all residue directions, y/t,z/t are integral and have residues a,b. Substitute y=t(a+Y), z=t(b+Z); now t,Y,Z again have positive valuations. An equation initially vanishing to total order e becomes an integral equation after exact division by tᵉ, irrespective of the value group: each original monomial's substituted t exponent is at least e and t≠0. Repeat the genuine Taylor tests in the new chart. For each claimed single slope the original gcd is explicitly a power of a linear polynomial; its residue includes all possible roots at every prime factor, the two direction coordinates have unit denominators there, and t=0 was excluded. No Hensel inference from a multiple residue slope is made. It is enough to choose an exact reference direction with the same reduction and carry the full Taylor equations after recentering.

Truncation in jets.py never guesses a vanishing coefficient: for original Taylor precision D, a missing term has total degree ≥D+1; after the displayed substitution and division by tᵉ it still has total degree ≥D+1−e. The code updates the precision to D−e and reads only orders within it, stopping with an error if an alleged initial block is unavailable. The first calculation uses integer binomial expansion in the original number field; the literal control instead composes complete integer coefficient slices before taking normalized univariate derivatives. The same finite-field gcd/elimination logic is applied to both independently generated inputs.

## A centres

Set π=r₀+z, σ=1+r₀+z+y. At r₀=1 the only successive directions (y/t,z/t) are (0,−1), (−1/4,0), and (−1/8,3/8) in the recentered variables; the next projective tangent is empty. At the degree-14 factor the first field-valued common slope is linear and the second cone empty. Both the degree-1 and degree-13 places of that degree-14 field at p are checked. In each case the first-order G relation and all other initial orders are rebuilt rather than assumed to persist across a blow-up.

## The P quadratic and cubic centres

Let r₀ be a root of one of the two nonzero P factors and use y=π,z=σ−r₀. The original first degrees of S,G,E₀₁⁺,E₀₁⁻,E₀₂⁺,E₀₂⁻ are respectively 12,2,16,16,16,16. The S-block depends only on (t,y) with unit y¹² coefficient; for t=0 this forces y=0, where the G-block has unit z² coefficient. Thus t is a unit direction. In the affine direction chart, factor S(y,1) as a univariate polynomial; in each complete candidate-root algebra take the common gcd of the remaining z equations, splitting every nonunit pivot into both components. For every residue embedding of r₀ the eight surviving joint directions have

    y/t = r₀ d,   d²+d+1/k=0,   k=3 or 5.

Here y/t denotes the first slope prior to recentering. The union of these two squarefree quadratics is explicitly tested; existence of a split residue alone is not used to discard another one. At each slope there are two G roots in z/t. directions.py displays them as affine expressions in y/t, r₀, r₀² and checks them in the characteristic-zero composite field. For each k that field is built with the primitive element r₀+d: the full original resultant has irreducible degree 4 or 6 and squarefree, degree-preserving reduction; a linear gcd recovers r₀, hence d. The two G formulas have distinct reductions and their quadratic leading coefficient is a unit at every place. Accordingly every required residue direction can be matched to an exact field-valued reference, even in a larger ramified extension. After the one substitution each of the four resulting sheets in each P geometry has an empty projective tangent across **all** embeddings.

## The double-zero P centre

At (σ,π)→(0,0) the first linear chart alone is insufficient. Across the full original S polynomial each (t,π)-monomial has degree at least 12; the t⁰π¹² coefficient at σ=0 is a unit. Thus π/t is integral: if v(π)<v(t), dividing S by π¹² and reducing would leave that unit alone. Write y=π/t and z=σ. For each F perform the exact valuation normalization

    t^(−m)·t^degγ(F) F(1/t,z,t y),   m=min(degγ(F)−i+k)

over the actual nonzero terms γⁱσʲπᵏ. When t=z=0 the resulting S specializes to a nonzero unit times y¹², so y too has positive valuation. In these variables the first homogeneous G block is a unit times (4t y−z²)(t+z)³. If t=0 in a projective tangent, this forces z=0, and then S forces y=0 by its unit y¹² coefficient. Hence y/t=γ²π and z/t=γσ are both integral. Put e,d for these two residual slopes. Necessarily d=−1 or e=d²/4. Substitute each alternative in every first block; in both cases the entire univariate gcd is one over ℚ and modulo p. In particular the spatial wedge matters on d=−1, and coincident initial shifts have not been silently removed.

## Consequence for the original polynomial, and replay

The homogeneous-product argument of the [unit theorem](../sdirk-eight-width-ten-no-unit-diagonal-at-786433/README.md) deals with all multiplicities: transport the tableau to every conjugate, scale each projective linear factor to be integral and primitive, and reduce their product. The remaining scalar is a unit because the minimal polynomial is primitive. Here positive valuation of every root means that **each** resulting normalized linear factor is proportional to X rather than Z, giving the stated Xᵈ. No positive-valuation branch is treated by this packet.

    OPENBLAS_NUM_THREADS=1 python3 -Bu driver.py
    OPENBLAS_NUM_THREADS=1 python3 -Bu driver.py --literal
    python3 -Bu kernel.py
    python3 -Bu stock.py /absolute/lean /tmp/isolated-nonnegative-valuation-stock

Use Python 3, python-flint 0.9.0, NumPy and the pinned sibling sources. Allow roughly 3–7 minutes per Python source route. The stock module verifies only the line multiplicity bookkeeping and two rational slope-clearing arithmetic facts, not the high-dimensional RK source or the valued-field proof.
