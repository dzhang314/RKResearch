# A sharp finite rooted-tree coordinate system for full-chain explicit RK tableaux

An explicit Runge–Kutta tableau has many elementary weights and comparatively few entries. When its stability polynomial has maximal degree, one simple family of trees already determines all entries. The number of selected weights is exactly the number of tableau parameters.

**Theorem.** Let \(R\) be a nonzero commutative unital ring, \(s\ge1\), and \((A,\mathbf b)\) an \(s\)-stage explicit RK tableau. Suppose the coefficient of \(z^s\) in its stability polynomial is a unit in \(R\). Then the elementary weights of the following \(s(s+1)/2\) trees determine the tableau uniquely:

- The \(s\) chains of orders \(1,\ldots,s\).
- For each pair of integers \(1\le j\le i\le s-1\), the rooted sum of chains of orders \(i+1,j+1\), extended by \(s-1-i\) unary roots. Its order is \(s+j\).

In particular, if two such tableaux have equal elementary weights through order \(2s-1\), they are equal. Over a field the hypothesis is precisely that the stability polynomial has degree \(s\). The cutoff \(2s-1\) is sharp for every \(s\ge2\), even over \(\mathbb Q\) with a nonnegative stage matrix, strictly positive weights, and a common stability polynomial equal to the truncated exponential.

The same selected elementary weights are an exact parameterization of the full-unit-chain stratum over arbitrary commutative rings: they can be assigned freely except for the unit constraints described below. This is an identification result, not an assertion that such tableaux satisfy high nonlinear order.

## 1. Recover every chain coordinate with one pairing

Index the physical stages by \(0,\ldots,s-1\). Define the unnormalized chain weight vectors and their elementary weights by
\[
 \mathbf e_j\coloneqq A^j\mathbf 1,\qquad
 r_{j+1}\coloneqq\mathbf b^T\!\mathbf e_j,
 \qquad 0\le j<s.
 \tag{1}
\]
These are weight vectors of chains with \(j+1\) vertices; \(r_{j+1}\) is the coefficient of \(z^{j+1}\) in the stability polynomial. Strict lower triangularity implies \((\mathbf e_j)_k=0\) for \(k<j\). Also,
\[
 \mathbf b^T\! A^{s-1-i}
 \quad\text{vanishes after physical stage }i.
 \tag{2}
\]
These are unconditional support statements for all explicit tableaux, regardless of order conditions or invertibility of their coefficients.

The selected weight for \(1\le j\le i\le s-1\) is
\[
 g_{ij}\coloneqq\mathbf b^T\! A^{s-1-i}(\mathbf e_i\odot\mathbf e_j),
 \tag{3}
\]
where \(\odot\) denotes componentwise multiplication. This is the elementary weight of the indicated rooted sum of chains with successive extensions. Equations (1),(2) imply that the scalar product in (3) has **only one possible nonzero term**, at physical stage \(i\). The same is true of \(\mathbf b^T\! A^{s-1-i}\mathbf e_i=r_s\). Hence
\[
                         \boxed{g_{ij}=r_s(\mathbf e_j)_i.}
 \tag{4}
\]
No division, field structure, or additional order conditions were used in deriving (4).

This is the key step. The long outer chain in the linear functional truncates its support to the left, while one chain at the root of the input truncates support to the right. Their intersection consists of exactly the desired physical stage. The other chain supplies its coordinate. Thus each entry of the chain-weight matrix is extracted by one known elementary weight.

## 2. Reconstruct the tableau, over a ring

Let
\[
                  E\coloneqq(\mathbf e_0\ \mathbf e_1\ \cdots\ \mathbf e_{s-1}).
 \tag{5}
\]
It is lower triangular, with first column \(\mathbf1\). Its diagonal entries are the products of consecutive subdiagonal coefficients (the empty product at index zero is one). The tallest elementary weight is
\[
              r_s=b_{s-1}\prod_{k=1}^{s-1}a_{k,k-1}.
 \tag{6}
\]
Since this is a unit, every factor in the product is a unit, and every diagonal entry of \(E\) is a unit. The inverse of \(E\) exists by triangular elimination over the ring, even in the presence of zero divisors. Equation (4) reconstructs the remaining nontrivial entries exactly as \(E_{ij}=r_s^{-1}g_{ij}\), for \(1\le j\le i<s\).

Let \(J\) be the shift matrix having ones on its first subdiagonal and zero elsewhere, and let \(\mathbf r\) denote the column vector \((r_1,\ldots,r_s)^T\). The definitions and explicit nilpotence give \(AE=EJ\) and \(\mathbf b^T E=\mathbf r^T\). Therefore
\[
                       \boxed{A=EJE^{-1},\qquad \mathbf b^T=\mathbf r^T E^{-1}.}
 \tag{7}
\]
This concludes the uniqueness proof. It uses neither a determinant of a large order-condition system nor a choice of roots of polynomials.

### Every admissible coordinate tuple occurs

The parameterization is exact, not merely injective. Start with arbitrary \(r_1,\ldots,r_s\in R\) and \(g_{ij}\in R\) for \(1\le j\le i<s\), requiring only
\[
                       r_s\in R^\times,\qquad g_{ii}\in R^\times\ (1\le i<s).
 \tag{8}
\]
Construct \(E\) by (4), with first column one and all entries above the diagonal zero. The unit guards make it invertible. Define \(A,\mathbf b\) by (7). Since \(E,E^{-1}\) are lower triangular and \(J\) strictly lower, \(A\) is strictly lower triangular. By construction \(A^j\mathbf1\) is the \(j\)-th column of \(E\), and its output weight is \(r_{j+1}\). Applying (4) proves that the reconstructed one-fork weights are precisely the given \(g_{ij}\).

Thus the coordinate map and its inverse are rational formulas with denominators only from the stipulated units. Over a field this is an isomorphism of open algebraic coordinate domains. The number of coordinates, \(s+s(s-1)/2\), equals the number of independent entries of an explicit tableau. There are no additional compatibility constraints among these selected weights beyond the unit guards. All other elementary weights can be computed by reconstructing the tableau or the corresponding algebra multiplication (Section 4).

As a further consequence, equality of elementary weights through order \(s+m\), for \(0\le m<s\), fixes the first \(m+1\) chain-weight columns, since (3) has order \(s+j\). In particular, for \(s\ge2\), equality through \(2s-2\) fixes all but the last column of \(E\), whose sole potentially nonzero entry is its last diagonal. Any remaining ambiguity in an \(s\)-stage full-unit-chain tableau is therefore at most one unit scalar. The next grade resolves it.

## 3. The cutoff is sharp, even for positive rational examples

For \(s\ge3\), take the first \(s-1\) rows of \(A\) to have only the adjacent subdiagonal entries one. In the last row set
\[
                    a_{s-1,s-3}=1-x,\qquad a_{s-1,s-2}=x,
 \tag{9}
\]
with \(0<x<1\); all other entries in that row are zero. At \(s=2\) use simply \(a_{1,0}=x\). Direct induction gives
\[
 \mathbf e_j=(\underbrace{0,\ldots,0}_{j},1,\ldots,1)^T\quad (0\le j\le s-2),
 \qquad
 \mathbf e_{s-1}=x(0,\ldots,0,1)^T.
 \tag{10}
\]
Consequently the multiplication in this chain basis is
\[
 \mathbf e_j\odot\mathbf e_k=\mathbf e_{\max(j,k)}
   \quad\text{unless }j=k=s-1,qquad
 \mathbf e_{s-1}\odot\mathbf e_{s-1}=x\mathbf e_{s-1}.
 \tag{11}
\]
Choose the same nonzero leading stability coefficient \(r_s\) and the other stability coefficients \(r_1,\ldots,r_{s-1}\) for every \(x\), and use the weights
\[
 b_i=r_{i+1}-r_{i+2}\ (0\le i\le s-3),\qquad
 b_{s-1}=r_s/x,\qquad b_{s-2}=r_{s-1}-r_s/x .
 \tag{12}
\]
The chain evaluations in (10) show directly that each stability coefficient is \(r_j\). In particular choosing \(r_j=1/j!\) and rational \(x\in(1/s,1)\) gives strictly positive output weights and a nonnegative stage matrix, with the common stability polynomial \(\sum_{j=0}^s z^j/j!\).

We now show that the elementary weights through order \(2s-2\) are independent of \(x\). In the basis (10), extension always has the same shift operator, and the only \(x\)-dependent multiplication coefficient is that of \(\mathbf e_{s-1}^2\). For every tree with \(n\) vertices its weight vector belongs to the span of \(\mathbf e_0,\ldots,\mathbf e_{\min(n-1,s-1)}\): this follows by induction, since extension raises the maximal index by at most one and (11) never raises the maximal index under multiplication. Thus in the root decomposition into extended child weight vectors, a factor with a nonzero \(\mathbf e_{s-1}\) coefficient requires a child of order at least \(s-1\). Two such factors require a total tree order at least \(1+2(s-1)=2s-1\). At lower orders there is at most one such factor, and the multiplication in (11) is independent of \(x\). Induction on the number of vertices therefore gives the same weight-vector coordinates for every tree through order \(2s-2\). Its elementary weight is also the same because the row of output coefficients in this basis is \(\mathbf r^T\), independent of \(x\).

At order \(2s-1\), take the rooted sum of two chains of order \(s\). Its weight vector is \(\mathbf e_{s-1}^2=x\mathbf e_{s-1}\) and its elementary weight is \(x r_s\), which differs for different choices of \(x\).

For example, the rational choices \(x=2/3,3/4\) give distinct tableaux satisfying the positive guards at every \(s\ge2\). This proves sharpness for the full-degree stratum. It does not contradict the earlier exponential tree-order lower bound for general tableaux without a full nonzero adjacent chain.

## 4. Algebraic interpretation

If the coefficient ring contains inverses of the needed factorials, use the normalized chain basis \(\mathbf k_j=j!\mathbf e_j\). Its integration operator and output row depend on the stability polynomial alone:
\[
 A\mathbf k_j=\frac{\mathbf k_{j+1}}{j+1}\ (j<s-1),\qquad
 A\mathbf k_{s-1}=0,\qquad \mathbf b^T\mathbf k_j=j!r_{j+1}.
 \tag{13}
\]
The identity is \(\mathbf k_0\). The remaining method-specific information is the multiplication tensor of componentwise multiplication transported to these coordinates. It is a unital associative commutative algebra with a complete descending flag of ideals spanned by the successively shortened suffixes of the chain basis. For an ordinary tableau it is isomorphic to the split coordinate algebra \(R^s\). For a confluent derivative-access tableau it can instead be a nonreduced algebra of local Taylor coefficients. The equal linear test polynomial fixes (13), not this nonlinear multiplication.

The reconstruction above exhibits the linear pairings with a rooted sum as natural scalar coordinates for the ordinary tableau. It is separate from the numerical question of whether this algebra basis is a better floating-point implementation; that question is tested in a sibling packet.

## Verification and scope

The exact replay reconstructs randomly chosen signed rational tableaux and tableaux over several composite modular rings with unit tall coefficients, and independently starts from arbitrary admissible coordinate tuples and recovers exactly those weights. It uses actual recursive rooted-tree weights for the measurements, rather than only evaluating (4). The sharp construction is checked by all basis multiplication products, positivity and the distinguished tree through stage counts 2 through 20, and by full enumeration of every rooted tree through the sharp cutoff for small stage counts. The written proof gives the result at all stage counts, including the unit-ring scope. No claim about tableaux with nonunit leading coefficient or degree below the stage count is made. No calibration to a numerical test distribution is involved.

### Native verification

Lean 4.36.0 accepts the module-style files `RKCert/NearOrder/FullChainIdentifiability.lean`, `FullChainReviewed.lean` and `FullChainAxiomCheck.lean`. This proves the unconditional extraction (4), the unit diagonal and row uniqueness lemma, equality from precisely the selected family, and equality from all weights through order \(2s-1\), in both the auxiliary and reviewed rooted-tree APIs over a commutative ring. The axiom audit of seven declarations reports only the standard axioms. The converse construction of the parameterization and sharp lower example are established by the written proofs and exact arithmetic replays above, not yet by a native theorem. See `lean-receipt.txt` and `axioms.txt`; other Lean versions were not tested here.
