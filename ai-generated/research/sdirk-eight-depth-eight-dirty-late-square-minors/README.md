# Physical six- and seven-site square minors on the complete long prefix

Assume a characteristic-zero field, common nonzero diagonal g, ordinary RK order ≥8, width ≤10, true active depth eight, one true forward doubled height 1, 6 or 7, and all individual ordinary quadratic defects nonzero. We derive one necessary three-by-three determinant for six long labels and four for seven. In particular **one specified primitive integral F₆₃(g,v,x) of tridegree (63,31,8) must vanish**, for every collision of any labels and every zero mass of either observer. This is not a theorem of nonexistence. The independent [five-site square](../sdirk-eight-depth-eight-dirty-long-five-site-square/README.md) used a different physical row and a different support size.

## Two degrees of freedom in the true late-square numerator

Use the [physical long-prefix calibration](../sdirk-eight-depth-eight-long-prefix-mass-calibration/README.md): H starts at long height 3, f(Y)z−H=κg²d, and q=A_d=3B_d≠0. The measure μ_j is the individual long-clock measure of the true opposite row 8!(N³ z_short)* or 8!(N² z_short)*, supported in the first j=6 or 7 long sites respectively. Write their weights as w_i (possibly zero), ordinary long clocks as y_i and Z_i=q y_i. Both original orientations are allowed. All-dirty ensures the [individual original output weights are live](../sdirk-eight-all-dirty-clock-census/README.md); in the signed-long orientation use the genuine original square transport as in the [five-site proof](../sdirk-eight-depth-eight-dirty-long-five-site-square/README.md). Thus D_i=κg² d_i/z_i satisfies the correct scalar pure signed/ordinary moments. This is not a normalization by an arbitrary observer w_i.

Let k(Z) be monic over the first three scaled sites and L(Z) monic over the remaining n=j−3 late sites, both counted with multiplicities. Set u_i=D_i−f(y_i). This is zero on the first three actual sites because H vanishes there. The complete ordinary numerator A(Z)=∑w_i k(Z)L(Z)/(Z−Z_i) is known as a polynomial. Its first j−1 moments are the previously paid μ_j(Y^e) multiplied by q^e; the last moment is exactly q^(j−3)m_j, by the earlier two polynomial missing-mass formulas. No leading coefficient in a candidate coordinate is needed.

The three late numerators are
```
C(Z)=∑late w_i L(Z)/(Z−Z_i),
U(Z)=∑late w_i u_i L(Z)/(Z−Z_i),
S(Z)=∑late w_i u_i² L(Z)/(Z−Z_i).
```
The first n pure linear moments of D_i vanish: degree budgets are 3+2+2 and 2+2+3 for the two rows. With D_i=f(y_i) on the early three this gives
```
U(Z)=−μ_j[ f(Y) (L(Z)−L(qY))/(Z−qY) ].
```
This right-hand side is a polynomial divided difference, requiring no gap between actual sites or formal variables. For the highest coefficient of S, the squared and mixed pure moments give [Z^(n−1)]S=μ_j(f²) for both j. At seven sites the extra degree-one squared moment is also paid (2+4+1=7), giving [Z²]S=q μ₇(Y f²)+[Z³]L·μ₇(f²). Thus in **both sizes** the only unknown coefficients of S are its constant and linear terms. Call the known high part S_top.

Directly A≡kC modulo monic L. Further C S−U² is divisible by L: expand in pairs of distinct physical labels i<j, each summand w_i w_j (u_i−u_j)² L²/[(Z−Z_i)(Z−Z_j)] is a polynomial multiple of L. When the two numerical clocks coincide, L contains the required repeated factor because the labels are still distinct. An early site shared with a late one does not affect the first congruence. We obtain the actual linear compatibility
```
Remainder(kU²−A S_top,L) ∈ span{ Remainder(A,L), Remainder(ZA,L) }.
```
All operations are monic polynomial remainders, with **no inverse of A, of any weight, or of any clock difference**. Zero rank can weaken the resulting determinants but cannot remove a physical solution.

## Original factors and the exact zero premises

In ascending coefficient rows, divide the three columns by the *original exact factors* q^(3,3,2) at six sites or q^(3,4,4) at seven. The replay checks every original remainder; q is physically a unit by the [two true long-clock maps](../sdirk-eight-depth-eight-two-live-clock-maps/README.md). All three-by-three minors must vanish, without assuming a nonzero coefficient minor. The subsequent primitive integer factorizations remove only strict g, η=1+2v−v², κ=4v−η(2−v), the same q and nonzero rational scalars. The [ordinary-long](../sdirk-eight-depth-eight-clean-long-impossible/README.md) and [signed-long](../sdirk-eight-depth-eight-clean-signed-long-impossible/README.md) results cover η=0. For κ, the physical signed or ordinary non-normalized second-feed law is (U/g)κ=2 z₂ v(3v−2), where z₂ is 1 or the individual original long-level-2 b. It is nonzero in the all-dirty case. Also v≠0, and κ(2/3)=4/27≠0. Thus κ≠0 on all three actual all-dirty geometries. This is not an appeal to a clean-only lost-feed theorem for an unrelated dirty case.

Ignoring scalar contents, the same known part for the six-site minor and three of the seven-site minors is g³ηκq; the seven-site (0,2,3) minor has q² instead. The six-site residual is the **product** of three factors of tridegrees (7,3,1),(17,9,2),(64,31,6). None of the three has been individually canceled. The four seven-site residuals at rows (0,1,2), (0,1,3), (0,2,3), (1,2,3) have degrees respectively (98,49,14),(87,43,12),(63,31,8),(63,31,8). The two low residuals have the same degree, not the same proof role. All four separately vanish, since each named determinant has only one residual factor. The F₆₃ used in the companion projection is strictly the **last**, rows (1,2,3). [full-exact.txt](full-exact.txt) gives every original degree, rational scale, monomial count and coefficient-stream digest.

Run `python3 -Bu certify.py`, `python3 -Bu direct.py` and `python3 -Bu kernel.py` with Python-FLINT 0.9.0; allow roughly 30–60 seconds for each first two scripts. The second computation reconstructs individual ordinary weights, solves each late weighted defect by its zero moments, reconstructs each column by Lagrange interpolation at the actual sites, and compares all **thirty** original determinant values on the six complete reference factors at g=3,p=1009. These nondegenerate numerical controls do not exclude any collision or zero observer mass in the algebraic proof. `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` verifies the [portable 30-check certificate](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightDirtyLateSquareMinors.lean) and public consumer. This checks the finite comparisons, not an end-to-end native tableau theorem.
