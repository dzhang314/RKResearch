# Integral domains and uniqueness of smallest same-diagonal tableaux

Let \(R\) be a nonzero commutative ring and let \(\gamma\in R\). A
complete rooted-tree series is the function assigning to each rooted
tree \(t\) the scalar \(\mathbf b\cdot\boldsymbol{\Phi}_t(A)\). Only
triangular tableaux with prescribed common diagonal \(\gamma\) are
considered here.

**Theorem.** Every nonzero complete rooted-tree series that has such a
realization over \(R\) has a unique smallest realization up to stage
permutation if and only if \(R\) is an integral domain. The property
quantifies over all realizable series of the fixed diagonal, not over
the smallest realization of one particular series.

Suppose first that \(R\) is an integral domain. Regard a tableau over
\(R\) as a tableau over its fraction field. The [field-level canonical
reduction](PROOF.md) merges stages with identical complete profiles,
sums the matrix taps into each resulting class, sums the output
weights, and discards classes that cannot reach a nonzero output
weight. These operations use only entries of \(R\) and addition.
Equality of profiles and detection of zeros are unchanged in the
fraction field. Ordering the classes by their earliest members
preserves triangularity and the prescribed diagonal, so the
fraction-field minimum already has a realization over \(R\).
Conversely, a smaller realization over \(R\) would contradict its
minimality over the fraction field. Any two minimum realizations over
\(R\) are therefore permutation equivalent over the fraction field,
and the same coefficient identities hold in \(R\).

Now suppose that \(R\) has nonzero elements \(a,d\) with \(ad=0\).
Consider two tableaux with the same matrix and different output
weights:
\[
A\coloneqq
\begin{pmatrix}\gamma&0\\a&\gamma\end{pmatrix},
\qquad
\mathbf b\coloneqq(0,1),
\qquad
\mathbf b'\coloneqq(-d,1+d).
\]
Modulo the ideal \((a)\), the matrix is \(\gamma I\). Unary extension
and rooted sum therefore preserve the equality of the two stage
coordinates of every tree, starting from the leaf
\(\boldsymbol{\Phi}_\bullet(A)=\mathbf 1\). Their difference lies in
\((a)\) over \(R\), so multiplication by \(d\) annihilates it. Thus
\(\mathbf b\cdot\boldsymbol{\Phi}_t(A)=
\mathbf b'\cdot\boldsymbol{\Phi}_t(A)\) for every \(t\).
The common leaf weight is \(1\); a one-stage realization of this
series must therefore have weight \(1\). Its weight for
\([\bullet]\) would be \(\gamma\), whereas the common two-stage value
is \(\gamma+a\ne\gamma\). Both displayed realizations are smallest.
Swapping the stages does not preserve \(A\), since \(a\ne0\), and the
identity permutation does not match the output weights.

For example, take \(a=7,\ d=11,\ \gamma=0\) in \(\mathbb Z/77\mathbb Z\).
The two weight vectors are \((0,1)\) and \((66,12)\), and their
complete series has minimum width two but no unique minimum. Over
\(\mathbb Z/49\mathbb Z\), the same construction with \(a=d=7\) has
minimum width two, while its series over the only residue field,
\(\mathbb F_7\), has minimum width one. Thus the maximum of the
residue-field minimum widths need not recover the ring minimum.

For an integral domain, the same descent applies to the
[filtered context ranks](FILTERED-CONTEXT-RANKS.md): use rank over the
fraction field, or equivalently the largest size of a nonzero minor
over \(R\). These ranks recover the support counts of the canonical
tableau over \(R\). These statements concern complete series and give
no finite-order stage floor.

## Universal finite prefixes

For finite data, residue fields give an exact **existence** test. Fix
\(p\ge1\), let \(T\) be the rooted tree types of order at most \(p\),
and prescribe arbitrary raw elementary weights on \(T\), not just the
exact-flow weights.

**Theorem.** One finite triangular matrix with prescribed diagonal
\(\gamma\) realizes every such list by varying only the output vector
if and only if every residue field of \(R\) has at least \(p\) elements.
If \(R\) has \(p\) elements with pairwise unit differences, exactly
\(|T|\) stages suffice and are optimal for this fixed-matrix task.
This includes every semilocal ring meeting the residue-field test:
lift distinct elements simultaneously by the Chinese remainder theorem.
Taking \(\gamma=0\) gives ERK.

**Necessity.** In a residue field of size \(q<p\), the bush with
\(q\) leaves and the two-vertex chain have equal stage columns by
\(c_i^q=c_i\). Prescribing zero and one is impossible, even if the
matrix can vary. Reduction to any residue field also shows that
surjectivity onto all \(|T|\) outputs needs at least \(|T|\) stages.

**Construction.** Take nodes \(x_0=0,x_1,\ldots,x_{p-1}\) in \(R\)
(translate the nodes to start at zero). Write \(m_u(t)\) for the
multiplicity of \(u\) among the root branches of \(t\). Use one stage
per tree in increasing order of size. Put
\[
 A_{t,u}\coloneqq\gamma\delta_{t,u}+x_{m_u(t)},\qquad
 H_{t,v}\coloneqq\boldsymbol{\Phi}_v(A)_t .
\]
The following identity unifies the [integer construction](../rk-integer-tree-profile-library-correction/README.md)
and the [finite-field existence result](../rk-tree-stump-existence/README.md):
\[
 \det H=\prod_{t\in T}s(t),\qquad
 s(t)\coloneqq\prod_{u:\,m_u(t)>0}
       \left(s(u)^{m_u(t)}\prod_{j=0}^{m_u(t)-1}
                                  (x_{m_u(t)}-x_j)\right).
\]
The empty product is one. Pairwise unit differences make \(H\)
invertible, and the bushes show that this particular construction
requires them. At \(x_j=j\), the factors \(s(t)\) are the rooted
automorphism counts, recovering the exact \((p-1)!\) unit condition.
Over a field, distinct nodes suffice even in small characteristic.
For the integer nodes there is a shorter proof: each matrix entry
counts root-preserving parent-to-child maps. Grouping maps by their
image factors the matrix into a unit lower triangular subtree-count
matrix and an upper triangular surjection-count matrix. The latter
has diagonal \(\sigma(t)\), the rooted automorphism count.
This is the rooted-tree case of the
[standard homomorphism factorization](https://lovasz.web.elte.hu/bookxx/hombook-almost.final.pdf#page=85).

**Patching.** With only the residue-field hypothesis, lift distinct
nodes separately at each maximal ideal. The resulting determinants
avoid their respective ideals, hence generate the unit ideal. Choose
finitely many with \(\sum_i a_i\det H_i=1\). On the block diagonal
sum of their stage matrices, use the output row
\(a_i f^\top\operatorname{adj}(H_i)\) on block \(i\) for the desired
list \(f^\top\). The combined output is exactly \(f^\top\). This does
not assert \(|T|\) stages for arbitrary rings.

### Proof of the determinant

A common diagonal shift contracts subsets of source edges and adds
only smaller trees to a column, by the [edge contraction identity](../rk-integer-tree-profile-library-correction/README.md#2-a-prescribed-common-diagonal-gives-the-same-determinant).
Set \(\gamma=0\). Prove the polynomial identity over
\(\mathbb Q(x_1,\ldots,x_{p-1})\); it then specializes to every ring.
Break ties in tree size by comparing the multiplicity lists in the
already defined order of smaller trees, larger count first at the
first difference. We prove the formula for every leading principal
submatrix by induction on the prefix. The leaf case is immediate.

For a prefix ending at size \(n>1\), index variables \(X_u\) by trees
of size \(<n\). The prefix corresponds to the exponent lists
\(\alpha=m(t)\) in a lower set \(D\): deleting a branch reduces size.
Evaluate at \(X_u(t)=x_{m_u(t)}\). Replacing each monomial \(X^\alpha\)
by its monic Newton product
\[
 N_\alpha(X)\coloneqq\prod_u\prod_{j<\alpha_u}(X_u-x_j)
\]
adds only smaller monomials. Its value at row \(\beta\) vanishes
unless \(\beta\ge\alpha\) componentwise. Thus the monomial determinant
is the product of the node differences at the roots, over all rows.

The actual tree columns are the monomials in
\(Z_u=A\boldsymbol{\Phi}_u(A)\). For each child \(u\), add earlier
tree columns to \(\boldsymbol{\Phi}_u(A)\), with scalar coefficients
chosen to kill all earlier rows. By the preceding principal
determinants, the pivot at \(u\) is their consecutive ratio \(s(u)\).
Applying \(A\) gives the corrected variable
\[
 Y_u\coloneqq Z_u+\sum_{w<u}a_{wu}Z_w
     =s(u)X_u+\sum_{u<w}d_{wu}X_w .
\]
The first expression replaces \(Z^\alpha\) by \(Y^\alpha\) without
changing the determinant: replacing a child by an earlier one gives
an earlier tree, by size or by the chosen tie rule.

In the second expression the leading monomial of \(Y^\alpha\) is
\(X^\alpha\) with coefficient \(\prod_u s(u)^{\alpha_u}\). Every
other exponent list is lexicographically smaller, scanning the
children in order. If a list \(\beta\) is outside \(D\), then
\(N_\beta\) vanishes on every row since \(D\) is lower. Subtracting
this monic relation replaces \(X^\beta\) by componentwise smaller
terms until all lists belong to \(D\). All exponents here are at
most \(p-1\). Thus in lexicographic order the change from the
\(X\)-monomials is triangular with the stated leading coefficients.
These supply precisely the remaining child factors in the formula.
