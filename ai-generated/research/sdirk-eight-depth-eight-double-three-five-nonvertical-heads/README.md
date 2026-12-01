# At depth eight, neither end step ratio is 1 or 2 when true height 3 or 5 is double

Over any characteristic-zero field suppose a lower triangular tableau of ordinary order ≥8 has at most ten stages and common nonzero diagonal g. At exact active dependency depth eight with the unique forward doubled height **3 or 5**, neither of the actual two normalized initial step ratios is 1 or 2. The other end uses the **unnormalized signed** experiment. Consequently both of the genuine end accelerators have nonzero quadratic leading coefficient in the scalar model. This excludes the four low-degree-profile faces in these two layouts, not the generic ratios, other layouts, or depth eight itself. The real stage interval stays 10–11.

The [two-ended acceleration](../sdirk-eight-depth-eight-two-ended-accelerated-quadratics/README.md) gives two fixed covers. Call the direction with double **label 3** short and that with double **label 5** long, with ratios u and v respectively. Either may be the signed experiment, with starting column the original b rather than all ones. No identification of all fixed labels with true reverse heights, nor any division by an interior output weight, is needed. The first three fixed labels at each end are singletons with true local clocks g,g(1+s),g(1+2s) where s is that end's actual ratio. Write V_s for its grade-two accelerator starting at fixed label ≥3. Its scalar profile is 2P_s, whose quadratic coefficient is (s−1)²(s−2). Let W(w)=8! times the actual pairing with V_u at input, V_v at output (opposite clocks reflected), and the operator word w in short input-to-output order. The paid grade-seven read W(NNN)=0 is unconditional. Let
```
D=W(NIN),    A=W(NCN),     B=W(NNC).
```
Because short labels 4 and 5 are singletons, their true clocks a,b satisfy Da=A, Db=B by the literal one-mark zeros. No assumption D≠0 has been made.

## A short ratio 1 or 2

The [five-slot short flag](../sdirk-eight-depth-eight-double-three-five-finite-diagonals/README.md) gives the full homogeneous binary determinant Θ₃(g,u)=0, including all vanishing maps and extrema. In the long five-slot flag the four singleton marks a,b,c,d are at long labels 3,4,6,7. The final two are not independent unknowns: their actual clocks are c=1−g(1+2u) and d=1−g(1+u). The raw a|c bilinear is E+Fa=0; replace the first physical mark by the homogeneous pair (−E,F). This is F times its true pair, even if F=0. Insert it into the genuine a|cd trilinear to obtain C(g,u,v)=0. We do not assert a further independent equation from the a|c versus a|d determinant: on these actual last two clock values that determinant is identically zero.

For u=1 and 2 the original (g,v)-bidegrees of W(NNN),C are respectively (6,3),(21,12) and (7,3),(21,12). A true finite v annihilates their v-resultant even if either leading coefficient vanishes there: the homogeneous Sylvester matrix annihilates the vector of monomials of its actual finite pair (v,1). The original univariate resultant has degrees 118 or 127, and the corresponding Θ₃(g,u) degrees are 162 or 204. Their complete gcd in ℚ[g] is g³⁷ or g⁵⁵ up to nonzero rational constants. Strictness excludes either face. Neither a norm nor an individual physical slope was divided.

## A long ratio 1 or 2: earn the true repeated clock

In the short five-slot flag the marks a,b,c,d are at 4,5,6,7. Use the true homogeneous pair (A,D)=D(a,1) for the first, and the known c=1−g(1+2v), d=1−g(1+v) at the last two. The genuine short a|cd gives C(g,u,v)=0, even when that first pair is (0,0). Now fix v=1 or 2. The (g,u)-bidegrees of W,C are respectively (6,3),(17,9) or (7,3),(18,9). Their full resultant in u is
```
v=1: nonzero integer · g³⁰ d54(g),     v=2: nonzero integer · g⁴⁵ d48(g),
```
where d54,d48 are primitive irreducibles of degrees 54,48 and are nonzero at g=0. A finite common u again forces the full resultant to vanish, including zero specialized leading coefficients. Only g≠0 is removed.

On each entire remaining **original** number field K=ℚ[g]/d, the complete K[u] gcd of W and C is monic linear, not merely nonempty at a residue. It is coprime in K[u] to D. Thus a true pair has D≠0. In the same original field that same monic linear polynomial divides
```
(D−B)−2gD    (v=1),          (D−B)−gD    (v=2).
```
The actual long label-3 clock 1−b is therefore 2g or g respectively. It is literally equal to the long label-1 or label-0 clock; there is no argument that a modular collision must lift, and the repeated clock cannot belong to a different root of W. The long label-4 clock 1−a is represented by (D−A,D).

The short physical column N V_u has grade three and begins at short label ≥4, hence as a row in the long direction its support lies among the five physical sites with long labels 0,…,4. All their true clocks are killed by the single quartic
```
P(Y)=(Y−g)(Y−g(1+v))(Y−g(1+2v))(D Y−D+A).
```
This uses the true repeated label 3 just earned. Therefore the actual scalar pairing of this row with P(C_long)z_long is zero, total grade 3+4=7. This is an ordinary feature paired with a signed word in one orientation, and the reverse in the other; it does not require any signed-row square. Its original polynomial H has (g,u)-bidegree (11,6) in both vertical cases. The original u-resultants of W and H have degrees 59,65 respectively and are coprime to d54,d48 in ℚ[g]. This excludes both original long-ratio faces at every embedding.

## Replays

`python3 -Bu certify.py` (python-flint 0.9.0, normally seconds) checks exact integral tensors and univariate resultants, original field Euclid/clock coincidence, and all unit gcds. `python3 -Bu direct.py` independently constructs the true one-sided covariances and two-ended profiles from literal rooted factorials. It reconstructs each full original resultant by 136,148,106,118 consecutive integer diagonal specializations on the four respective faces, with both eliminated degrees checked at every point. These counts exceed the original g-degree bounds by the standard determinant degree bound; complete normalized integer coefficient hashes match. The short binary determinant is independently rebuilt by four physical clock evaluations and a 3-by-3 Bézoutian. `python3 -Bu kernel.py` checks lossless transport into the [stock Init arithmetic module](../../lean/RKCert/ReviewedNative/SDIRK8DepthEightThreeFiveRatioFaces.lean); `python3 -Bu stock.py LEAN EMPTY_DIRECTORY` builds it and an external public consumer. Both cofactors preserve degree mod 1013 on every face and the complete coefficientwise Bézout identities pass (base 10⁹ with no carries). These are arithmetic controls only; the physical tableau implication is the preceding source proof. No specialization of a physical tableau is used.
