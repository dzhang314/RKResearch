# Runge–Kutta realization over rings: complete series and finite prefixes

A complete series may determine a unique smallest tableau. A finite
list raises two different questions: which lists are attainable, and
can one matrix realize them all by varying only its output weights?
The [profile module](#one-module-for-finite-prefixes) answers both.
The results here use written proofs, not Lean certificates.
The [Newton test](#which-prefixes-are-attainable-when-not-all-are)
makes its constraints explicit for many coefficient rings.

## Uniqueness for complete series

Let \(R\) be a nonzero commutative ring and let \(\gamma\in R\). A
complete rooted-tree series is the function assigning to each rooted
tree \(t\) the scalar \(\mathbf b\cdot\boldsymbol{\Phi}_t(A)\). Only
triangular tableaux with prescribed common diagonal \(\gamma\) are
considered in this section.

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

## One module for finite prefixes

For a single target the matrix may depend on the target. A **library**
instead fixes one finite matrix and varies only its output weights.
We first describe all attainable targets, then ask how many stages
a library for that set needs. These are raw elementary weights, not
minimum stage counts for an order of accuracy.

Write \(T_j\) for the rooted tree types of order at most \(j\), and
\(m_u(t)\) for the multiplicity of \(u\) among the root branches of
\(t\). Start with \(M_1=R\) and form
\[
 F_j(z)_t\coloneqq\prod_{u\in T_{j-1}}z_u^{m_u(t)},\qquad
 M_j\coloneqq\operatorname{span}_R\{F_j(z):z\in M_{j-1}\}
     \subseteq R^{T_j}\quad(j\ge2).
\]

**Realization.** \(M_p\) is exactly the set of attainable lists through
order \(p\), whether fully implicit matrices are allowed or only ERK.
Indeed each stage row of tree values has the form \(F_p(z)\): take
\(z\) to be the linear combination of the preceding-order profiles
with that matrix row as coefficients. This also works for implicit
dependencies since the induction is on order. Conversely, realize
\(z\) by an explicit tableau through order \(p-1\) and append its
output as a new stage row. Its profile is \(F_p(z)\). Direct sums and
output weights give the span; one stage starts the induction. In
particular \(M_p\) projects onto every \(M_j\) for \(1\le j\le p\)
by evaluating the same tableaux to different cutoffs.

**Finite generation.** A library for all attainable lists exists
exactly when \(M_p\) is finitely generated: take the direct sum of
realizations of its generators. This is equivalent to finite generation
of just the scalar moment module
\[
 E_{p-1}(R)\coloneqq
 \operatorname{span}_R\{(1,x,\ldots,x^{p-1}):x\in R\}.
\]
Projection to the bushes gives this module, since every clock is
possible. Conversely take finitely many nodes whose moment rows
generate it, collecting all nodes used in expressions for a finite
generating set. Every polynomial of degree at most \(p-1\), even with
module coefficients, has each value in the span of its values there.
Apply this one variable at a time to \(F_j(\sum_i a_i v_i)\), as a
polynomial in coefficients \(a_i\) of a finite generating set
\((v_i)\) for \(M_{j-1}\). The resulting finite grid generates \(M_j\).

### Exact width over a local ring

Suppose \(M_p\) is finitely generated and \(R\) is local with maximal
ideal \(\mathfrak m\) and residue field \(K\). The minimum library
width is
\[
                  d_p(\mathfrak m)\coloneqq
                   \dim_K(M_p/\mathfrak m M_p).
\]
This reduces the **module itself**, not its image in \(K^{T_p}\).
The lower bound is surjectivity. For the upper bound retain a minimal
explicit library through order \(p-1\) obtained by induction. Its
profiles at order \(p\) remain independent modulo \(\mathfrak m M_p\):
their projections are a basis one order lower. Every generator
\(F_p(z)\) is available in a new row using only the retained stages.
Choose enough such rows to complete the basis in the quotient;
Nakayama's lemma gives generation upstairs. The projected modules
are finitely generated and one stage starts the induction.

This local basis argument also works with a fixed cap on strict row
support for the **corresponding feasible profile module** when it is finitely
generated, using the
[multilinear slot expansion](../rk-shared-sparse-stage-libraries/README.md#1-the-key-multilinear-row-map):
substitute linear combinations of old rows in each predecessor slot
and expand. Every resulting candidate uses only old rows and respects
the cap. The unrestricted recursion \(F_j\) itself imposes no such cap.

**Semilocal extension.** If \(R\) has only finitely many maximal ideals,
a library for all attainable lists exists precisely when the maximal
ideals with residue field of size below \(p\) are finitely generated.
Its optimal width without a row cap is
\(\max_{\mathfrak m}d_p(\mathfrak m)\), not a sum of widths.
[Width proof](#semilocal-proofs) and [finite-generation test over arbitrary rings](#finite-generation-over-arbitrary-rings).

The unrestricted results also hold for any prescribed common diagonal,
by the invertible edge contraction transform below. Independent stage
clocks simply add a free variable to \(F_j\), raised to the number
of time leaves at the root. In that convention scale both the matrix
and the independent clocks in the semilocal proof.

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

## Semilocal proofs

### One matrix of maximum local width

If \(R\) has finitely many maximal ideals and \(M_p\) is finitely
generated, the minimum library width is
\(\max_{\mathfrak m}d_p(\mathfrak m)\), without a row cap.
The lower bound again follows by reduction. For the upper bound we
must combine the local libraries **without adding their widths**.

First, \(M_p(R)_{\mathfrak m}=M_p(R_{\mathfrak m})\).
Scaling \(A\) by \(s\) scales profiles by the diagonal operator
\(D_s\) with entries \(s^{|t|-1}\), so \(D_s\) preserves \(M_p(R)\).
If \(s\notin\mathfrak m\), its inverse preserves the localized module:
it is a polynomial in \(D_s\) there, since
\(\prod_{i=0}^{p-1}(D_s-s^i I)=0\) has unit constant coefficient.
Clearing a common denominator of a matrix over \(R_{\mathfrak m}\)
now gives the asserted equality, and converts its optimal local
library into an explicit matrix \(A_{\mathfrak m}\) over \(R\) whose
rows still generate after localization. Pad all matrices to the
maximum width by zero stages.

Put \(d=p-1>0\); order one is immediate. For a polynomial \(P\) of
degree at most \(d\) with values in \(M_p\), but possibly coefficients
only in \(R^{T_p}\), one has
\[
 P(\lambda^d)-P(0)\in\mathfrak m M_p\qquad(\lambda\in\mathfrak m).
\]
Indeed \(U_n=P(\lambda^n)-P(0)\) is a sum of geometric sequences of
ratios \(\lambda^j\), \(1\le j\le d\). Its recurrence polynomial
\(\prod_{j=1}^d(X-\lambda^j)\) expresses \(U_d\) in terms of
\(U_0,\ldots,U_{d-1}\in M_p\) with coefficients in \(\mathfrak m\).

Choose \(e_{\mathfrak m}\) congruent to one at \(\mathfrak m\) and
zero at every other maximal ideal by the Chinese remainder theorem.
Use \(A=\sum_{\mathfrak m}e_{\mathfrak m}^{d}A_{\mathfrak m}\).
At a given maximal ideal, remove the other summands one at a time
without changing any profile modulo \(\mathfrak m M_p\): apply the
recurrence to a stage profile of \(B+X A_{\mathfrak n}\), with \(B\)
the remaining sum and \(\lambda=e_{\mathfrak n}\). Its degree is at
most \(d\) by tree recursion. The surviving matrix is a unit scaling
locally. Thus the rows generate at every localization by Nakayama,
hence globally.

**Why use powers?** Take fractions with denominators prime to six
and \(p=3\). The attainable module is given by the single parity
condition on the bush with two leaves and the chain with one edge
(apply the Newton test with nodes \(0,1,2\)). For a four-stage matrix with just
subdiagonal entries \((a,b,c)\), the determinant in this module's
basis is \(abc[b(b-a)-a(c-a)]/2\), by evaluating the four columns in
the order leaf, one-edge chain, two-leaf bush, three-vertex chain.
For \(A=(1,1,3)\) and \(B=(1,2,1)\) this is \(-3\) and \(2\):
bases locally at two and three respectively. The plain blend
\(3A-2B\) gives \(14\), a nonunit, whereas \(9A+4B\) gives
\(-568633\), a unit.

## Finite generation over arbitrary rings

For a prime power \(q\), put \(I_q\coloneqq(x^q-x:x\in R)\).
A finite library for all attainable lists exists **if and only if**
\(I_q\) is finitely generated for every prime power \(q<p\).
Necessity follows by subtracting the first-power coordinate of
\(E_{p-1}\) from its \(q\)-th power coordinate: the image is \(I_q\).

**Choose finitely many residue grids.** For \(k\le p\), let \(V_k\)
be the ideal generated by the Vandermonde products on \(k\) elements
of \(R\). Every prime containing \(V_k\) has quotient of size below
\(k\), hence a field of some size \(q<k\). Consequently
\[
               \prod_{q<k} I_q \ \subseteq\ \sqrt{V_k},
\]
where products run over prime powers. The left ideal is finitely
generated by hypothesis. Express a power of each generator using
finitely many Vandermonde products. At every maximal ideal with
residue field of size at least \(k\), some selected product is a unit
locally: none of the \(I_q\) lies in that ideal, by the root bound.
For \(k=p\) this already gives generating nodes for \(E_{p-1}\) at
every such localization.

**Small residue fields.** Fix instead a residue size \(q<p\) and
one selected \(q\)-tuple that remains distinct there. Work in any
such localization. The fixed generators \(t_1,\ldots,t_h\) of \(I_q\)
generate its maximal ideal: \(x^q-x\) lies in the ideal and equals
\(x\) times a local unit for \(x\) in the original maximal ideal.
We produce finitely many nodes from \(R\), uniform over these
localizations, whose evaluations span those at every local element
through degree \(d\). The constant case is immediate.

For \(t\) in the local maximal ideal and any \(r\), evaluation at
\(t^d r\) is in the span of evaluations at \(1,t,\ldots,t^d\).
Indeed, in the monic basis \(Q_k(X)=\prod_{j<k}(X-t^j)\),
\(0\le k\le d\), column \(k\) vanishes before node \(t^k\), takes
\(t^{k(k-1)/2}\) times a unit there and is divisible by that power
at all later nodes and at \(t^d r\). Thus the node matrix factors
as an invertible lower triangular matrix times the diagonal of
these powers. No cancellation is required.

Modulo \((t_1^d,\ldots,t_h^d)\), take as representatives all
polynomials in the \(t_i\) of separate degrees below \(d\) with
coefficients from the \(q\)-tuple. Indeed, reduce coefficients by
residue one total degree at a time; degrees above \(h(d-1)\) vanish.
Starting at such a representative, add terms \(t_i^d r_i\).
For the degree-\(d\) moment row \(P(x)\), each increment
\(P(x+t_i^d r_i)-P(x)\) lies in the span of the increments
\(P(x+t_i^j)-P(x)\), \(0\le j\le d\), by the preceding argument.
These are polynomials of degree below \(d\) in \(x\). By induction
it suffices to evaluate them on a finite set, so retain those nodes,
their indicated translates, and the representatives. All are in \(R\).

Take \(d=p-1\) and unite the finitely many lists. The resulting rows
generate \(E_{p-1}\) at every maximal localization, hence globally.

For a semilocal ring this test says precisely that every maximal ideal
with residue field of size below \(p\) is finitely generated. Indeed
at a maximal localization \(I_q\) is either the unit ideal or the
local maximal ideal, the latter only at residue size at most \(q\)
and always at size \(q\). Finite generation is checked at finitely
many maximal ideals by collecting numerators of local generating
sets and testing the quotient locally.
