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
For the integer nodes and a zero diagonal there is a shorter proof:
each matrix entry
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

## Which prefixes are attainable when not all are?

Use \(T,m_u(t),s(t)\) and the nodes above. The following one-variable
condition turns the determinant factors into **independent constraints**
on the prescribed list \(f\):
\[
 N_k(z)\coloneqq\prod_{j<k}(z-x_j),\qquad
 \Delta_k\coloneqq N_k(x_k),\qquad
 N_k(z)\in\Delta_kR \quad(z\in R,\ 0\le k<p).                 \tag{1}
\]
Neither nonzero nor invertible factors are required. Over a discrete
valuation ring this is the defining minimum-valuation property of a
[Bhargava \(P\)-ordering](https://collaborate.princeton.edu/en/publications/p-orderings-and-polynomial-functions-on-arbitrary-subsets-of-dede/).
In the formal tree module, use rooted sum as multiplication, with unit \(\bullet\);
write \([\,]\) for linear unary extension. Define
\[
 P_t\coloneqq\prod_u\prod_{j<m_u(t)}
             \bigl([P_u]-s(u)x_j\bullet\bigr).
\]
These form a basis: each is \(t\) plus strictly smaller terms. Extend
\(f\) and the stage evaluations linearly to this basis.

**Theorem.** Under (1), a prefix is attainable precisely when
\[
                        f(P_t)\in s(t)R\qquad(t\in T).       \tag{2}
\]
Necessity holds even for fully implicit matrices. One explicit matrix
with one stage per \(t\) in \(S\coloneqq\{t:s(t)\ne0\}\) suffices for
all compatible lists. This fixed-matrix width is optimal over local
rings and integral domains.

Indeed, inductively write the stage column of \(P_u\) as \(s(u)V_u\).
At each stage \(i\) the factors contributed by \(u\) to \(P_t\) are
\(s(u)^{m_u(t)}N_{m_u(t)}((AV_u)_i)\). By (1) their product over
\(u\) belongs to \(s(t)R\). In particular a zero factor \(s(t)\)
forces the entire \(P_t\) column to vanish on every tableau.

For sufficiency, choose \(h_{kn}\) satisfying
\(\Delta_k h_{kn}=N_k(x_n)\), taking \(0\) for \(n<k\) and \(1\)
for \(n=k\), even if \(\Delta_k=0\). Build directly on \(S\):
\[
 B_{v,t}\coloneqq\prod_{u\in S}h_{m_u(t),m_u(v)},\qquad
 X_{v,u}\coloneqq x_{m_u(v)},\qquad A\coloneqq XB^{-1}.
\]
Every child of a retained tree is retained, since its factor divides
the parent's. Thus \(B_{v,t}\) vanishes unless the branches of \(t\)
form a submultiset of those of \(v\). So \(B\) is unit lower triangular
by size and \(A\) strictly lower triangular. Induction gives
\[
 \boldsymbol{\Phi}_{P_t}(A)=s(t)B_{\cdot,t}\qquad(t\in S):
\]
for each child use \(AB_{\cdot,u}=X_{\cdot,u}\), then multiply the
defining identities for \(h\). No assertion about deleting physical
stages of a different matrix is needed. Solve \(\mathbf b^\top B=(d_t)\)
with \(s(t)d_t=f(P_t)\) on \(S\); omitted coordinates are already zero.

The output module in this basis is \(\bigoplus_{t\in S}s(t)R\).
Over a local ring each nonzero principal ideal contributes one
dimension modulo the maximal ideal times that module, by Nakayama's
lemma. Over a domain each summand is free of rank one. Either way a
surjection onto the module requires at least \(|S|\) stages.

**Specializations.** This gives a common proof of the
[integer congruences and finite-field tests](../rk-tree-prefix-integral-finite-field/README.md).

* For \(\mathbb Z\) or \(\mathbb Z/m\), take \(x_j=j\):
  \(N_k(z)=k!\binom zk\) on integer lifts, so \(s(t)=\sigma(t)\).
  For a finite product of local rings, take the maximum of the local
  widths: project for necessity, pad the local matrices and assemble
  componentwise for sufficiency.
* Over \(\mathbb F_q\), enumerate the field starting at zero and
  repeat. Then \(\Delta_k\) is a unit for \(k<q\), and \(N_k\)
  vanishes as a function for \(k\ge q\). Retained trees have every
  child multiplicity below \(q\). They are exactly the normal forms
  obtained bottom-up by replacing each positive multiplicity \(m\)
  of identical normalized children by \(1+((m-1)\bmod(q-1))\).
  All stages respect this reduction by \(z^q=z\); conversely (2)
  leaves arbitrary values on normal forms, since there are \(|S|\)
  independent parameters and \(|S|\) forms.
* For a discrete valuation ring with uniformizer \(\pi\) and residue
  field of size \(q\), represent the base-\(q\) digits of \(j\)
  by residue representatives (zero by zero), using powers of \(\pi\)
  in place of powers of \(q\) to form \(x_j\). Among \(x_0,\ldots,x_{k-1}\),
  every residue modulo \(\pi^r\) occurs at least \(\lfloor k/q^r\rfloor\)
  times, with equality for the residue of \(x_k\). Summing over \(r\ge1\)
  proves (1) and \(v(\Delta_k)=\sum_{r\ge1}\lfloor k/q^r\rfloor\).
  The same formula, capped at \(a\), works modulo \(\pi^a\) and in
  every finite local ring with principal maximal ideal \((\pi)\)
  of nilpotency index \(a\). Indeed successive division by \(\pi\)
  gives a unique expansion through \(a\) digits: a first differing
  digit at position \(i<a\) gives a unit times \(\pi^i\). Count the
  first \(a\) residue levels, since any exact repeat already forces
  the product to vanish.

**Clocks and diagonal.** For [independent clocks](../rk-colored-tree-profile-library-correction/README.md),
include the time leaf as one extra child kind in the products for
\(s,P,B\). Give it factor one, use the tree with one time leaf in
place of its unary extension, and set the clock at \(v\) to the node
indexed by its time-leaf multiplicity. There is no extra state column
in \(X\). The proof is unchanged. In either convention the same
criterion and widths hold with any prescribed common diagonal:
adding \(\gamma I\) induces the invertible edge contraction transform
on prefixes. This transform preserves the attainable module since its
inverse subtracts \(\gamma I\) on any realizing tableau. The independent
clock shift works likewise by deleting time leaves.

### First missing order over any local ring

Suppose \(R\) has maximal ideal \(\mathfrak m\) and residue field
\(\mathbb F_q\). At \(p=q+1\) no assumption (1) is needed. The **only**
condition is
\[
             f(\text{bush with }q\text{ leaves})-
             f([\bullet])\in\mathfrak m.
\]
Every compatible list needs at most \(|T|\) stages, but a single
matrix for all of them needs exactly \(|T|-1+\mu(\mathfrak m)\)
stages when \(\mathfrak m\) has a finite minimal number \(\mu\) of
generators. Otherwise no finite matrix works for all lists.

Necessity is reduction to the residue field. Lift its elements to
nodes \(x_0=0,\ldots,x_{q-1}\). Omit just the indicated bush. All
remaining multiplicities are below \(q\), so the construction with
\(XB^{-1}\) uses only unit \(\Delta_k\) and matches the remaining
weights arbitrarily. It includes the \(q\) pure bush rows of clocks
\(x_j\): their only possible tap is into the leaf stage, since the
leaf row of \(B^{-1}\) is the leaf coordinate row.

The remaining deficit \(d\) lies in \(\mathfrak m\). Append a pure
bush row with clock \(y\in\mathfrak m\), and subtract the Lagrange
combination of the \(q\) old pure rows at \(y\). All non-bush terms
vanish and the lower moments cancel. The sole change is
\(N_q(y)=y\prod_{j=1}^{q-1}(y-x_j)\), a unit times \(y\).
Use \(y=d\) and rescale, or append one such row per ideal generator
for a fixed library. Conversely, the attainable module is isomorphic
to \(R^{|T|-1}\oplus\mathfrak m\), giving the lower bound by finite
generation and reduction modulo \(\mathfrak m\) as above.

For example, over \(\mathbb F_q[e_1,\ldots,e_d]/(e_i e_j:1\le i,j\le d)\)
the fixed width is \(|T|-1+d\), unbounded even at fixed \(q\).
With independent time leaves there are two exceptional bushes, pure
state and pure time. Each must agree modulo \(\mathfrak m\) with its
own one-leaf version. The two corrections act separately by setting
the other clock to zero, giving fixed width
\(|T_{\rm col}|-2+2\mu(\mathfrak m)\) when the ideal is finitely generated.

These are written proofs. Exact replays checked the tree column identities
and output solves over finite fields, composite residue rings, and truncated
polynomial rings, with and without independent clocks and diagonal shifts.
