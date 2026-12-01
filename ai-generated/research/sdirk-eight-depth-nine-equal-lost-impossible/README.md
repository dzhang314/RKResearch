# No all-dirty equal-ratio depth-nine tableau on the repeated (7,6) carrier component

No ordinary order-≥8 Runge–Kutta tableau of width at most ten over a characteristic-zero field can have all of the following: lower triangular A with common nonzero diagonal g, exact active depth nine, all individual original quadratic defects nonzero, matching ordinary and signed-reverse initial ratios u, and D(g,u)=0 for the **repeated bidegree-(7,6) carrier factor**. This excludes the full component, including its intersections with the other factor and any further calibration rank loss. It does **not** exclude the remaining (28,24) carrier component away from D, unequal ratios, or the full width-ten possibility. The unrestricted real stage interval remains 10–11.

The [separate complete candidate theorem](../sdirk-eight-depth-nine-equal-lost-eight-candidates/README.md) showed g must solve one of six irreducible original rational polynomials and supplied ten necessary masks covering all physical cases. A mask is a list of original polynomials in (g,u), **all** of which must vanish at the same pair for that case. We retain its three occupied-fourth-clock masks, singular sum/product solve, both coincident-fourth cases, both distinct-fourth cases and both special parity/scale masks. The eight real candidate values were projections, not asserted lifts. Here all their putative lifts are eliminated, together with the two nonreal embeddings of the cubic.

## Checking the opposite elimination order over the original integers

For each of the six diagonal factors f set U₀(u)=Res_g(f(g),D(g,u)). Every actual pair over a root of f must satisfy U₀(u)=0. The resultant has degree 6 deg(f) in every case; no choice of an embedding is made. Remove from its primitive normalization only the *exact* maximal powers of u,u−1,u−2. This is allowed in the actual field: the first shift is nonzero on a consecutive true edge and the [depth-nine no-vertical theorem](../sdirk-eight-depth-nine-no-vertical-ends/README.md) excludes the other two axes. Call the remainder U. There is no division by an original or reversed output weight, uncertain fourth difference, or carrier cofactor at these exceptional diagonals.

| f(g) | deg U₀ | powers removed of u,u−1,u−2 | deg U |
|---|---:|---|---:|
|4g−1|6|1,0,0|5|
|6g−1|6|2,0,1|3|
|12g−1|6|1,0,0|5|
|210g³−1|18|0,3,0|15|
|8g²−8g+1|12|0,0,2|10|
|24g²−12g+1|12|0,2,0|10|

For each original condition H in a mask form the full integer polynomial V_H(u)=Res_g(f(g),H(g,u)), taking only its primitive normalization. A common pair requires U(u)=V_H(u)=0 for **every H in that mask**. The common-root implication for the original nominal Sylvester resultants holds even at a degree drop: the two specialized homogenized polynomials share their finite root. Full exact Euclidean gcds in ℤ[u] up to nonzero scalars are **1 in all 6×10 cases**. This is strong enough to rule out even mixtures of projected conjugates. It neither treats a gcd of separate g-projections as a common pair nor infers infeasibility from reducing a selected real number at a convenient prime.

## Independent direct original-field check and portable controls

The independent program works instead in each exact number field F=ℚ[g]/(f). It specializes D and the raw mask conditions as polynomials in F[u]. D retains degree six. After dividing its actual 0,1,2 linear factors there, the surviving ordinary-ratio degrees are 5,3,5,5,5,5 in the table order. Direct rational quotient-field Euclid gives gcd 1 with the complete mask on every row and every case, **without** taking Res_g. The irreducible quotient field is shared by all conjugate embeddings, so this proves the exclusion in particular for both real roots of each quadratic. No higher row reconstruction is needed when even the genuine common scalar ratio cannot exist.

For independently checkable finite receipts, take a recorded integer combination of the V_H for each mask, reducing only after the original resultants. At both 1009 and 1013 each U retains its full table degree, and the product of all ten mask combinations is explicitly a unit modulo U. Therefore no root of the whole U shares any required mask; this is a degree-preserving check on original integer polynomials after elimination, not an attempt to specialize an unknown physical diagonal. The [stock Init module](../../lean/RKCert/ReviewedNative/SDIRK8DepthNineEqualLostImpossible.lean) checks all 120 coefficientwise multiplications and the twelve Bézout inverses. The characteristic-zero original proofs above are independent of these stock controls.

With python-flint 0.9.0 run `python3 -Bu certify.py`, `python3 -Bu kernel.py`, and separately `python3 -Bu direct.py`. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` builds the module and a separate public consumer. See [controls.json](controls.json) for original norm hashes and two complete sets of finite unit data. The physical geometry and projection transfer are source proofs; only the stated finite polynomial arithmetic is claimed inside the stock kernel.
