# Four genuine fourth-site duplicates contradict the fifth-stage moments

Assume a strict SDIRK tableau of ordinary order nine over a characteristic-zero field has width at most thirteen, exact active depth seven, ordinary cubic rank two, ordinary singleton height three, and B=β≠0. **The degree-7, degree-8 and both degree-17 factors in the [necessary w cover](../sdirk-nine-seven-edge-third-fifth-required-pole/README.md) are impossible.** These are the original factor labels 6,3,5,4 respectively. On one exact fourth direction a true fourth stage repeats the (shift, doubled ordinary quadratic defect) of a source, third, first, or second stage. That duplicate, not a numerical rank pattern, is the upper rank bound used in the proof. The other direction is checked separately. Ordinary individual weights can vanish or differ at repeated sites; they are never equated. The conclusion here is for these four factors. Other singleton/depth/rank cases and the full 13–14 interval are not settled.

## Step 1: Locate the exact duplicated pair, before reducing any root

Use the [original fourth pencil](../sdirk-nine-seven-edge-third-regular-fourth-pencil/README.md) on the base diagonal field K=ℚ(q). The complete denominators for its selected minor, null columns and Klein leading reciprocal are units on each designated factor F(w), as proven by full-degree reductions and coprime denominator checks at both (65537,3669) and (786433,744278). Every F is monic. Write its true bivector z and its monic quadratic τ²−στ+π; all z components are linear in τ. Both original early parents are used with their original physical pole guards.

For an earlier singleton with known (h,e), define in the quadratic algebra
$$
 L=z_{01}h^2-z_{02}h+z_{12},\qquad M=z_{01}e-z_{03}h+z_{13}.
$$
On z₀₁≠0, their simultaneous vanishing says exactly that the fourth clock quadratic and fourth defect interpolation include that earlier point. Use the source at degree 7, third singleton at degree 8.

For an earlier pair with constant e and monic clock equation h²−ah+c=0 put Y=z₁₃+ez₀₁ and use
$$
 L=Y^2-aYz_{03}+cz_{03}^2,\qquad M=z_{01}Y^2-z_{02}Yz_{03}+z_{12}z_{03}^2.
$$
On z₀₁z₀₃≠0 put h=Y/z₀₃. The first polynomial makes it an actual earlier root, the second an actual fourth clock; by construction it has the same actual e there. This covers either ordering, and does not assert the other earlier root also matches. Use the first pair at degree-17 factor 5, the second at degree-17 factor 4.

Reduce L=A+Cτ and M=U+Vτ. The original checker divides the full numerator of Norm(L) by F with zero remainder. It separately divides the numerator of CU−AV by F with zero remainder (zero polynomials are allowed). The clearing denominators are nonzero on every root; moreover C and σ²−4π are units there. The necessary z₀₁ and, for the two pair cases, z₀₃ are likewise units on the selected ray, by checking numerators of C·zⱼ(−A/C) against **every** reduction of F. Consequently τ₀=−A/C is an exact simple quadratic root at every original F-root, and M(τ₀)=0. This earns the exact duplicate, without inferring it from a modular coincidence. The mate τ₁=σ−τ₀ has distinct reduction even in an arbitrary ramified extension.

## Step 2: The two zero-on-prefix quartics are genuine, not new equations acquired in a residue

Choose either whole place; Hensel embeds the original q field, and any actual w satisfying F is integral because F is monic. The full, squarefree factorizations of F̄ are multiplied back and every residue orbit is visited. Every required head inverse is checked at the same place. On every orbit the entire true fourth pencil has exactly two simple directions. Both give integral fourth clock sum/product and defect slope/intercept; one has rank eight on the nine grade-four modes of the eight known sites, and rules out a fifth plane by a unit 6×6 minor as in the [projective pivot proof](../sdirk-nine-seven-edge-third-fifth-projective-pivots-excluded/README.md). The exact duplicate reduces to the other ray because it has evaluation rank at most seven and the two rays are distinct.

On the duplicate ray, the eight-site evaluation of the nine modes 1,h,h²,h³,h⁴,e,he,h²e,e² has rank at most seven **in characteristic zero**: two literal points agree. Within each same-height pair the pair-remainder representation is equivalent to the two literal evaluations since those two actual shifts differ. A unit residue minor of rank seven proves equality. Choose that 7×7 minor; the original nonpivot columns/rows are then uniquely expressible through the pivot entries wherever appropriate. In particular both basis polynomials of the two-dimensional evaluation kernel computed by treating its nonpivot coordinates as free lift integrally from the same minor. No new mod-prime null vector is used without this original upper rank bound.

Thus two genuine quartics f₁,f₂ vanish on the full known prefix. Each Wⱼ=R₂(φfⱼ), φ=(1,h,h²,e), lies in the fifth two-plane. Both are computable from paid grade≤8 moments; specifically their fourth coordinates are zero by the true defect moment. Their coordinates 0 and 1 have unit 2×2 determinant at all covered residues. The Wⱼ therefore span the entire actual fifth plane, whose z₀₁ is a unit. Its normalized Plücker coordinates determine its integral monic clock quadratic and its two defects as in the original fourth reconstruction. Both defects are zero here, since the span is in the e=0 coordinate hyperplane. No individual fifth reading is divided by.

## Step 3: The original duplicate makes the final quadrature augmentation impossible

Use all sixteen monomials hⁱeʲ with i+2j≤6. R₂ has support through height five, hence there are ten known physical sites; R₂ applied to each monomial equals its actual prescribed scalar moment or zero for positive e degree. Across these ten sites the evaluation rows have rank at most nine over the original field because of the exact fourth duplicate. Their span, equivalently the span of the within-height paired remainder coefficient rows, contains the target vector if the true ten individual R₂ readings exist. This upper bound does not ask them to reduce integrally: if two points coincide their linear contributions simply use the **sum** of the two actual readings, not equality of the readings or deletion of a tableau stage.

The replay instead finds an integral 10×10 unit minor after adjoining that target vector at every duplicate ray (unaugmented rank nine, augmented rank ten in the residue). This forces rank at least ten in characteristic zero, a contradiction. The independent literal calculation does not use these augmented minors: it splits the actual ten clocks, pools only the single duplicate to obtain nine rows, and finds a polynomial of grade≤6 vanishing on all nine but with nonzero R₂ model moment. The finite mate is separately checked by its rank-three four-coordinate quotient. All proof-place data are prime-level exact, not real root samples.

## Reproduction and verification scope

From this directory run `python3 -Bu certify.py` (original norm/cross divisions plus both complete places), `python3 -Bu direct.py` (independent literal extension-field computations), and `python3 -Bu kernel.py` (eight finite groups of determinant-unit receipts). All take seconds with python-flint 0.9. `stock.py LEAN EMPTY_DIR` builds the public module and a fresh importer. Shared arithmetic routines are pinned from the projective and nonfinite proofs, but the mathematical contradiction here does not assume the degree-3/13 exclusion. This is not an end-to-end native HasOrder theorem.
