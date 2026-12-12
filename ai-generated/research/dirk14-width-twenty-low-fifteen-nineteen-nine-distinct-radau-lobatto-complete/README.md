# The nine-node Radau and Lobatto grids are excluded in the rank-four mask

In the [rank-four mask chart](../dirk14-width-twenty-low-fifteen-nineteen-rank-four-mask-fourth-obstruction/README.md) of normalized real width-twenty DIRK14 with ranks \((e_6,e_7,e_{11},e_{12})=(12,15,19,20)\), neither the left Gauss–Radau nine-node grid nor the nine-node Gauss–Lobatto grid can occur as the nine distinct ordinary weighted clocks. These are exclusions of actual scalar grids with an ordinary weight at zero, unlike the Gauss-eight degeneration with a zero formal origin weight. No last-row clock assumption is made.

Use \(L_j\) for shifted Legendre and \(J_j=(L_{j+1}+L_j)/(2x)\). The proper hull \(W\), after removing the weighted clock zero from the full hull \(xW\), is respectively
\[
                     W=J_8,\qquad W=(x-1)L_8'(x).
\tag{1}
\]
The Radau grid with the left endpoint integrates degree sixteen, by orthogonality of \(J_8\) against \(x\,dx\). The Lobatto grid includes both endpoints and integrates degree fifteen: for a quotient polynomial \(p\) of degree at most six, integration by parts gives \(\int_0^1 x(x-1)L_8'p=0\) because the boundary term vanishes and the derivative of \(x(x-1)p\) has degree at most seven. These exactness assertions use interpolation after division by the full hull. The ordinary weights are nonzero: the squared cardinals work for Radau, and for Lobatto a product of squared factors at the other interior nodes with the appropriate endpoint factors gives a nonnegative degree-at-most-fifteen test supported at the single target node. In the interior use both endpoint factors with sign \(x(1-x)\); at an endpoint use just the factor vanishing at the other endpoint.

The parent structural proof imposes a nonzero-head kernel of the four-debut coefficient matrix, hence its fourth determinant must vanish in the actual ordered proper role. It uses the normalized proper values
\[
          Q_r(x)\coloneqq \frac{W(x)}{\operatorname{lc}(W)(x-r)},
              \qquad v_r\coloneqq \frac{r}{\mathcal J(xQ_r)(1)} .
\tag{2}
\]
In particular one can compute \(v_r\) by synthetic division with the monic hull and the single root \(r\). All omitted proper roots enter only through the hull coefficients. This will let us reduce the Radau role without finding a prime where every root is linear.

## 1. Radau: one four-root residue representative is enough

The exact factor patterns of \(J_8\) modulo \(41,43,53\), respectively, are \((8)\), \((1,2,5)\), \((1,7)\). The leading coefficients are units and these reductions are squarefree. The first gives irreducibility over \(\mathbb Q\), hence a transitive group on eight roots. The third gives a 7-cycle. A transitive imprimitive group of degree eight would have two or four blocks of size four or two. The 7-cycle cannot permute those blocks nontrivially, and its moving orbit would not fit in a block. Thus the group is primitive. The fifth power of the element of cycle type \((1,2,5)\) is a transposition. The graph formed by its conjugate transpositions is connected by primitivity (its connected components are blocks); those transpositions generate \(S_8\). In particular the group is transitive on ordered tuples of four distinct roots.

Modulo \(241\) there are four distinct simple prime-field roots \(54,64,113,154\), and modulo \(431\) there are \(201,265,423,427\). Although the full hull does not split over either prime field, it is squarefree. At any place of the splitting field above either prime, the integral roots reduce to its eight distinct roots in the residue field, so each of the four specified roots has a preimage. By \(S_8\), precompose this place with an automorphism sending the actual ordered four-role tuple to the selected preimages. This does not permute the real tableau or rely on real order being preserved by algebraic automorphisms. It sets the residue images of the four actual clock variables and no others.

The exact arithmetic tests all \(24\) orders of those four residue roots at each prime, checking (2) and the fourth determinant. In fact one checked ordering would suffice by the orbit argument. The remaining four roots, which need not be in the prime field, do not occur separately in either the scalar or marked calibration; they enter (2) only through the polynomial quotient. Thus all checked denominators are units and the actual characteristic-zero determinant cannot vanish. This excludes the Radau grid.

## 2. Lobatto: enumerate the entire split set

At \(1033\) and \(1249\) the proper Lobatto hull in (1) splits simply into eight nonzero roots, including one. The exact tests check (2) and all \(1680\) ordered fourth roles at each prime; every determinant is nonzero. Thus every possible actual proper-role tuple reduces to a checked role and is impossible. This proof allows the proper endpoint one as any role and does not use the position of the actual terminal raw.

As exact arithmetic consequences for rational monic proper hulls, the Radau argument also excludes the simultaneous Radau reductions at \(41,43,53\) and either of its four-root primes, and the Lobatto argument excludes a Lobatto reduction at either of its two split primes. These statements require the monic coefficients to be integral at the listed primes and concern the same original rank chart. They do not assert exclusion in any real neighborhood.

## Replay

The adapter reuses the pinned fourth-obstruction engine with the hulls (1) and the coefficient formula (2). The factor-type check uses independent factorization or explicit factors with finite polynomial powers. The two determinant modes use coefficient and Hermite evaluations as in the parent, and compute the monic quotient synthetically or by exact polynomial division. This is a written fixed-grid exclusion with exact arithmetic, not Lean-native and not an unrestricted new stage bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
