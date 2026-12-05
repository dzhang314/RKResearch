# A finite system with at most 5,972 original inlet quadruples

**Theorem.** In the real nineteen-stage full-spread one-adjoint-escape ERK12 chart with head lengths \((2,3)\), at most **5,972 distinct inlet quadruples** \((z,r,t,x)=(c_6/c_3,c_8/c_3,c_3,c_{10}/c_3)\) are possible. More strongly, the sum of the degrees of the distinct Galois orbits of *guarded solutions* of the necessary four-polynomial system below is at most 5,972. Thus each such inlet field has degree at most 5,972 over \(\mathbb Q\). This is a bound on actual coordinate tuples, not just the degree of a coordinate projection. It neither lists those tuples nor says that any extend to tableaux. The [unique-grid theorem](../erk12-late-surplus-two-three-unique-normalized-grid/README.md) gives at most one unordered clean grid per inlet, but a grid is not an ordered tableau. The unrestricted stage bound is unchanged.

## Keep the raw scale rather than eliminating it twice

The [degree-18 necessary shape](../erk12-late-surplus-two-three-scale-free-charge-shape/README.md) took moments at an unspecified scale; its explicit normalized \(z\)-projection has degree at most 95,760. Here that scale is **the same \(t\)** already present in the original measured inlet equations \(A_2(z,r,x)=f_r(z,r,t)=Z_q(z,r,t,x)=0\). Let \(U_2,\ldots,U_6\) be the five true integer coefficient numerators from the shape theorem and \(w_2,w_3,w_4,w_5=1,3,8,20\). Clear the fixed rational denominators by their least common multiple \(L\), and define
\[
 h_j\coloneqq L\sum_{i=2}^6\frac{i!j!}{(i+j+1)!w_j}\,U_i\,t^{6-i}\quad(2\le j\le5).
\]
Since these are evaluations of the original normalized reflected moments at \(1/t\), they form a geometric progression. All three minors \(q_0=h_2h_4-h_3^2,\ q_1=h_2h_5-h_3h_4,\ q_2=h_3h_5-h_4^2\) vanish. We need only a *single* polynomial cutting the inlet curve. Choose its linear combination to cancel the terms in \(t^0 U_6^2\) and \(t^1 U_5U_6\). The known rational moment coefficients give
\[
                       G\coloneqq(-q_0+8q_1-88q_2)/t^2.
\]
Division is exact in the integer polynomial ring, and the physical scale is nonzero. In variables \((z,r,t,x)\), the multidegrees of \((A_2,f_r,Z_q,G)\) are respectively \((8,4,0,2),(4,4,5,0),(5,3,5,3),(18,10,6,4)\). The multihomogeneous Bézout bound alone is 7,528 once isolatedness is justified. We sharpen it using the monomials that actually occur.

## The guarded solutions are isolated over the complex numbers

Keep the following Zariski-open conditions, all true for a physical chart: \(z,r,t,x\) are nonzero, \(z\ne2\), the formal-root factor \(G_2(z,r)\ne0\) by the [original exclusion](../erk12-late-surplus-two-three-formal-root-exclusion/README.md), and for this \(z,r\) neither \(f_r\) in \(t\) nor \(A_2\) in \(x\) is the zero polynomial. The last two properties are proved on the actual clock guards in [the inlet proof, §4](../erk12-late-surplus-two-three-finite-inlet/README.md#4-why-algebraicity-here-gives-actual-finiteness). No excluded component is subtracted from a generic count.

Every solution passing these guards projects to the original irreducible curve \(M_{135}(z,r)=0\) by the exact padded inlet resultant. A single \((z,r)\) has only finitely many lifts since \(f_r,A_2\) are nonzero univariate polynomials there. A hypothetical positive-dimensional component meeting the guards must therefore dominate the curve. Use the [simple integral inlet place](../erk12-late-surplus-two-three-finite-inlet/README.md#2-a-one-place-check-of-the-generic-point-of-m_135) at \(1009,(z,r)=(6,187)\). The irreducible function field embeds in an algebraic closure of \(\mathbb Q_{1009}\) by lifting a transcendental \(z\) in the residue class of 6. Both original scale equations \(f_r,R_3\) retain their full degree and have linear residue gcd, forcing every algebraic scale above the generic point to be integral with residue 1004. The same argument for \(A_2,Z_q\) forces integral \(x\) with residue 230. But the new polynomial gives **\(G(6,187,1004,230)=141\pmod {1009}\)**, impossible on the component. In particular this is not a numerical guess based on one real inlet or a claim that all actual isolated inlets reduce to this place. Open guards also imply that an isolated guarded point is isolated in the full four-polynomial zero set: a component passing through it would have nonempty open intersection with the guards.

If a complex component dominates a curve only after adjoining algebraic constants, its generic point can still be tested here. In this instance no geometric irreducibility hypothesis was used: the ideal of \(M_{135}\) over \(\mathbb Q\) is prime, and the conjugate union of a positive-dimensional component over \(\overline{\mathbb Q}\) would dominate that rational prime. The coordinate field at such a generic point is algebraic over the rational function field of \(M_{135}\), to which the same integral embedding extends.

## The mixed volume counts the right objects

By the [isolated-root bound of Bernstein, in Huber and Sturmfels](https://doi.org/10.1007/BF02770870), the number of isolated solutions of four polynomials in the complex torus is at most the mixed volume of their Newton polytopes. Put those polytopes in the displayed order; they have 16, 12, 23 and 58 vertices. Number the fifteen nonempty Minkowski sums by the subset mask with \(A_2\) as least significant bit. Their exact lattice-normalized four-dimensional volumes are
```
0, 0, 15150, 1966, 38028, 22424, 148300, 78004,
243780, 236268, 643226, 425570, 992592, 909764, 1935960.
```
The alternating sum divided by \(4!\) is **5,972**. All four coordinates of a guarded point are nonzero, so the torus bound applies directly. The guards and equations are rational, hence the distinct conjugates of one point, and the disjoint conjugate orbits of all points, are counted without choosing real embeddings. The bound also implies a nonzero squarefree rational polynomial of degree at most 5,972 containing all guarded \(z\) values; it does not provide that polynomial as an expanded list of coefficients.

Run `python3 check.py` with SymPy, python-flint, NumPy and SciPy. Qhull is only a source of *candidate* faces. The replay checks supporting planes in exact integer arithmetic, certifies all facets by recursively verifying that every ridge meets two known facets, checks that the original support is contained in the resulting hull, and computes the volume by exact simplex determinants. Facet adjacency of a convex polytope is connected, so a complete ridge pairing cannot omit a neighboring facet. Dot products use explicit checked 64-bit bounds, and determinants use Python integers. This is a mathematical proof with exact arithmetic replay, not a native Lean theorem.
