# A canonical integer universal tableau and its symmetry lattice

This construction uses no division in the stage matrix. It gives the
sharp universal prefix width over the integers and every nonzero
binomial ring, and an exact stage-count formula over every
integer residue ring. It is independent of the earlier local-ring
and unit-grid constructions, though it uses the same recursive
description of feasible prefixes.

Let \(T_p\) be the set of unordered rooted trees of order at most
\(p\), including the one-vertex tree. Write \(|t|\) for the order of \(t\). Arrange the stages in any order
nondecreasing in tree order, and use the same ordering for the tree
coordinates of a prefix. For trees \(t,u\), let \(m_t(u)\) be the
multiplicity of \(u\) among the branches at the root of \(t\). Write
\(u\preccurlyeq t\) if \(m_u(v)\leq m_t(v)\) for every \(v\).
Here this relation compares only the immediate branches at the root,
not arbitrary rooted subtrees.

Define the integer matrix
\[
 D_{tu}\coloneqq
 \begin{cases}
 (-1)^{\sum_v(m_t(v)-m_u(v))}
 \displaystyle\prod_v\binom{m_t(v)}{m_u(v)},&u\preccurlyeq t,\\[4pt]
 0,&\text{otherwise}.
 \end{cases}
 \tag{1}
\]
Both the sum and product have finite support.
The proposed stage matrix is
\[
 A_{tu}\coloneqq\sum_{v\in T_p}m_t(v)D_{vu}.
 \tag{2}
\]
It is strictly lower triangular: a nonzero summand requires \(v\)
to be a branch of \(t\) and \(|u|\leq |v|<|t|\).
The restriction of this matrix to smaller tree orders is exactly the
same construction at the smaller cutoff.

Let \(\sigma(t)\) be the usual rooted-tree symmetry factor, with
\(\sigma(\bullet)=1\) and
\[
 \sigma(t)=\prod_v m_t(v)!\,\sigma(v)^{m_t(v)}.
\]
Define the stage-weight matrix and its finite-difference transform by
\[
 W_{tw}\coloneqq(\boldsymbol{\Phi}_w(A))_t,
 \qquad B\coloneqq DW.
 \tag{3}
\]
The triangularity of \(D\) in tree order, with every diagonal entry
equal to 1, makes it integrally unimodular.

**Theorem.** The matrix \(B\) has the following properties:

1. \(B_{uw}=0\) when \(|u|>|w|\), or when
   \(|u|=|w|\) and \(u\ne w\).
2. \(B_{uu}=\sigma(u)\).
3. Every entry of row \(u\) is divisible by \(\sigma(u)\) in
   \(\mathbb Z\).

Consequently
\[
 B=\operatorname{diag}(\sigma(t):t\in T_p)G,
 \tag{4}
\]
where \(G\) is an integer unit upper triangular matrix.

## Proof of (4)

Introduce indeterminates \(X_v\) indexed by trees of order at most
\(p-1\), with weighted degree \(|v|\). For each tree \(w\) of order
at most \(p\), the polynomial
\[
 P_w(X)\coloneqq
 \prod_{x\text{ a branch of }w}
 \left(\sum_v X_v B_{vx}\right)
 \tag{5}
\]
has weighted degree at most \(|w|-1\). For the leaf the product is
1. These claims, together with the properties of \(B\), are proved
by simultaneous induction on the order of the column tree.

The definition (2) and recursion for Butcher weight vectors give
\[
 W_{tw}=P_w((m_t(v))_v).
\]
The finite difference with multi-index \((m_u(v))_v\), evaluated at
zero, is then exactly
\[
 B_{uw}=(\Delta^{m_u}P_w)(0).
\]
Indeed the signed binomial expansion of this difference is (1);
the smaller evaluation points are precisely the rooted trees
obtained by deleting branches of \(u\), all of which are in \(T_p\).

By the induction hypothesis \(B_{vx}=0\) for \(|v|>|x|\), so each
linear factor in (5) has weighted degree at most the order of its
branch. Their product has weighted degree at most \(|w|-1\). A
finite difference with larger weighted degree annihilates every
monomial, proving the strict-order zero. At equal order, the
finite difference can pick only the monomial with exponent vector
\(m_u\). By the equal-order diagonal hypothesis for the children,
the top weighted part of (5) is
\[
 \prod_v(\sigma(v)X_v)^{m_w(v)}.
\]
It gives zero unless \(m_u=m_w\), which is equivalent to \(u=w\).
In that case the difference contributes \(\prod_v m_u(v)!\), and
the diagonal entry is exactly \(\sigma(u)\).

For the divisibility assertion, the induction hypothesis shows
that the coefficient of every monomial \(X^\alpha\) in (5) is
divisible by \(\prod_v\sigma(v)^{\alpha_v}\). A monomial contributes
to \(\Delta^{m_u}\) only when \(\alpha_v\geq m_u(v)\) for every
\(v\). The ordinary integer identity
\[
 \Delta^j X^k\big|_{X=0}=j!\,{k\brace j}
\]
with Stirling numbers of the second kind then gives the additional
factor \(\prod_v m_u(v)!\). Every contributing monomial therefore
has the full factor \(\sigma(u)\), proving (4). This completes the
induction. \(\square\)

## Universal generation over the integers

The multivariate Newton expansion of any integer polynomial
\(P(X)\) of weighted degree at most \(p-1\) is
\[
 P(X)=\sum_{\alpha:\sum_v|v|\alpha_v\leq p-1}
   (\Delta^\alpha P)(0)\prod_v\binom{X_v}{\alpha_v}.
 \tag{6}
\]
The indicated lower set of exponent vectors is in bijection with
\(T_p\) by taking a root with the specified multiset of branches.
The coefficients \(\binom{a}{k}\) are integers for arbitrary
\(a\in\mathbb Z\), including negative integers.

Induct on the prefix cutoff. The row module through order zero is
zero. Suppose the preceding integer prefix module \(U_{p-1}\) is
spanned by the stage rows of (2), equivalently by the rows of their
unimodular finite-difference transform. Each \(z\in U_{p-1}\)
therefore has the form
\(z=\sum_{v\in T_{p-1}}a_v B_v\) for integer \(a_v\), where the
rows are restricted to the preceding cutoff. The root row generated
by \(z\) has coordinates \(P_w(a)\). Equation (6) expresses it
as an integer linear combination of rows of \(B\) through order
\(p\). The recursive span description of the feasible module now
proves that the actual stage rows generate \(U_p\).
Conversely every actual stage row is feasible.

The determinant of \(W\) is \(\prod_t\sigma(t)\), nonzero over the
integers. Thus the universal tableau has the minimum possible
number \(|T_p|\) of stages, and the feasible module is a free
lattice of that rank. More precisely, (4) gives a complete
coordinate-change description of the integral lattice:
\[
 \mathbb Z^{T_p}/U_p(\mathbb Z)
 \simeq\bigoplus_{t\in T_p}\mathbb Z/\sigma(t)\mathbb Z.
 \tag{7}
\]

The same proof works over every nonzero binomial ring (a
torsion-free commutative ring closed under the rational binomial
polynomials), interpreting (6) in its rationalization and then
using torsion-freeness. The symmetry factors are regular, so the
feasible module is free of rank \(|T_p|\). It also works over any
nonzero ring inverting \((p-1)!\), where the symmetry factors
are units and the entire unordered tree-coordinate module is
feasible. In each domain (2) is an integer stage matrix, and the
output coefficients may be chosen in the coefficient ring.

## Exact universal width over integer residue rings

For \(R=\mathbb Z/n\mathbb Z\), where \(n\geq2\), every finite tableau lifts to an
integer tableau before reduction modulo \(n\). Hence the feasible
module is the image of the integer feasible module under reduction,
and (4) immediately yields the R-module isomorphism
\[
 U_p(R)\simeq\bigoplus_{t\in T_p}\sigma(t)R.
 \tag{8}
\]
This is not the same as merely reducing the ordinary order
conditions. At a prime \(\ell\mid n\) the intrinsic residue
dimension of the summand \(\sigma(t)R\) is 1 exactly when
\(v_\ell(\sigma(t))<v_\ell(n)\), and is zero otherwise.

Combining (8) with the sharp semilocal width theorem therefore gives
the exact universal stage-count formula
\[
 \boxed{\max_{\ell\mid n,\ \ell\ \mathrm{prime}}
   \#\{t\in T_p:v_\ell(\sigma(t))<v_\ell(n)\}.}
 \tag{9}
\]
It applies to ERK, DIRK and any prescribed common diagonal. The
integer stage matrix itself has \(|T_p|\) stages and generates
the feasible module; the semilocal theorem achieves the smaller
width (9) when some symmetry factors vanish in residue summands.

For instance at a prime field \(\mathbb F_\ell\), (9) counts trees
whose symmetry factors are not divisible by \(\ell\). In this
case these are exactly the trees having fewer than \(\ell\)
identical branches at every root, recursively. This also agrees
with the normalized rooted-tree class count from the separate finite-field
classification.

## Verification scope

The above is a mathematical proof, not yet an end-to-end Lean
certificate. The [native algebraic core](LEAN.md) proves the scalar
and multivariate binomial transform, weighted extraction, divisibility,
explicit triangular stage formula for a lower-closed multiplicity
model, and abstract symmetry factorization on all three Lean pins. The independent exact replay checks the actual integer
tableaux, the triangularity and symmetry-factor divisibility, and
the root interpolation identity using arbitrary signed coefficients.
The closed residue width formula uses the already Lean-certified
semilocal theorem, but its symmetry-lattice input still needs
formalization. These are universal-prefix results, not classical
RK accuracy-order minima.
