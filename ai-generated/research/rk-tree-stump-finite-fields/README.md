# Finite-prefix recognition over arbitrary commutative rings

This extends the [finite-assignment universal-tableau theorem](../rk-tree-stump-existence/README.md#2-finite-assignments-a-universal-explicit-tableau),
which imposed a field-size hypothesis, to a complete recursive test over
arbitrary commutative rings, and an especially simple normal form over finite
fields. It concerns prescribed elementary weights, not the minimal stage
count of an individual assignment or the classical RK order barrier.
The proofs below are written, with independent exact replays; they are not
yet Lean-native certificates.

## 1. An exact row-module criterion over any ring

Let \(R\) be a unital commutative ring and let \(\mathcal T_p\) denote the
unordered rooted trees of order at most \(p\), for \(p\ge1\).
For \(z\in R^{\mathcal T_{p-1}}\), define the vector \(m_p(z)\) by
\[
  m_p(z)_{[u_1,\ldots,u_k]}\coloneqq
  \prod_{j=1}^k z_{u_j}.
  \tag{1}
\]
The empty product, corresponding to the leaf, is one. Every child of
a tree in \(\mathcal T_p\) belongs to \(\mathcal T_{p-1}\).
Define recursively
\[
  U_1\coloneqq R^{\mathcal T_1},\qquad
  U_p\coloneqq \operatorname{span}_R\{m_p(z):z\in U_{p-1}\}
  \quad(p\ge2).
  \tag{2}
\]

**Theorem.** A prescription \(f\in R^{\mathcal T_p}\) is realizable
by an unrestricted RK tableau if and only if \(f\in U_p\). The same
criterion holds for ERK, DIRK, and SDIRK with any prescribed diagonal
\(\gamma\in R\), including a nonzero nonunit where that definition is
desired.

**Necessity.** For any matrix \(A\), define the \(i\)-th stage row
\[
  w_i^{(p)}\coloneqq(\Phi_t(A)_i)_{t\in\mathcal T_p}.
  \tag{3}
\]
All stage rows through order one belong to \(U_1\). If the claim holds
through \(p-1\), the extension row \(\sum_j a_{ij}w_j^{(p-1)}\)
belongs to \(U_{p-1}\). By the rooted-tree recursion,
\(w_i^{(p)}=m_p(\sum_j a_{ij}w_j^{(p-1)})\), so it belongs to \(U_p\).
The output row is a linear combination of stage rows.

**Sufficiency.** The one-stage zero matrix with variable output realizes
every element of \(U_1\). Assuming sufficiency at order \(p-1\), write
\(f\) as a finite linear combination of \(m_p(z)\) with \(z\in U_{p-1}\).
For each such \(z\), take an explicit realization through \(p-1\).
The output row of that realization is exactly the new stage row's
extension data if its output coefficients are used as the new stage's
coefficients on the old stages. Appending the stage therefore realizes
\(m_p(z)\) as a single actual stage row. Use disjoint copies of these
finite explicit tableaux and the appended stages, and the indicated
linear combination as the final output. All dependencies are strictly
lower triangular. This proves the ERK assertion without finiteness,
division, or a field assumption.

For SDIRK, apply the simultaneous scalar shift of the extension operator
(see [FilteredShift.lean](../../lean/RKCert/ReviewedNative/FilteredShift.lean)).
The scalar shift transforms elementary weights of order at most \(p\)
by a linear map using only orders at most \(p\); translation by
\(-\gamma\) is its inverse. Starting with any realization of \(f\),
subtract \(\gamma I\), find an explicit realization of those shifted
weights, and add \(\gamma I\). The original weights through \(p\)
are recovered. The shift also proves that \(U_p\) is invariant under
every scalar translation.

**Universal stage matrices.** There exists a single finite explicit stage
matrix with variable output realizing all of \(U_p\) if and only if
\(U_p\) is finitely generated. Necessity is immediate from its finite
stage rows; for sufficiency take the block sum of an explicit realization
of each member of a finite generating set. This applies in particular to
every Noetherian ring. For finite rings, (2) is a terminating exact
membership algorithm: enumerate \(U_{p-1}\), generate the row module from
(1), and test membership. Such enumeration need not be computationally
efficient.

If \(R\) has \(p\) scalars with pairwise unit differences, no restrictions
remain: \(U_p=R^{\mathcal T_p}\). Indeed, assume the corresponding
statement for \(p-1\) and evaluate the distinct root monomials on the
product grid of the \(p\) scalars. All separate degrees are at most
\(p-1\), and the univariate Vandermonde matrices have unit determinant.
The multivariate evaluation matrices, obtained by tensoring, are
invertible. Their row span is the entire monomial coefficient module;
restricting to the distinct tree monomials preserves surjectivity.
Thus the condition on the field size in the earlier result is replaced
by pairwise unit differences. In particular, invertibility of
\((p-1)!\) suffices, by choosing \(0,1,\ldots,p-1\).
This assertion does not claim the field-optimal fixed-matrix width over
general rings.

## 2. Finite fields: a unique tree normal form

Let \(K=\mathbb F_q\). Define \(\nu_q(t)\) from the leaves toward the root:
first normalize all children; then, for each distinct normalized child,
replace a positive multiplicity \(m\) by
\[
  1+((m-1)\bmod(q-1)).
  \tag{4}
\]
Zero multiplicity remains zero. A normal tree is a fixed point of
\(\nu_q\). Normalization never increases order and is idempotent.
Normal trees correspond exactly to multisets of normal children with
each multiplicity at most \(q-1\).

**Theorem.** At every finite cutoff \(p\), an assignment \(f\) over
\(\mathbb F_q\) has an RK realization if and only if
\[
  f(t)=f(\nu_q(t)) \qquad (t\in\mathcal T_p).
  \tag{5}
\]
Moreover, if \(N_q(p)\) is the number of normal trees in
\(\mathcal T_p\), one fixed explicit stage matrix of \(N_q(p)\)
stages suffices for every such assignment by varying only the output.
This width is minimal among fixed matrices with variable output.
The same holds for strict SDIRK at any prescribed nonzero diagonal,
and hence also for DIRK.

**Necessity.** For all matrices, recursively equal child weights give equal
extension vectors. Every field element satisfies \(x^q=x\); hence positive
exponents differing by a multiple of \(q-1\) give equal powers, even
at zero. The root product now gives
\(\Phi_t(A)=\Phi_{\nu_q(t)}(A)\) coordinatewise.

**Sufficiency and optimal width.** Induct on \(p\). A single zero stage
has rank one on the leaf. Suppose the previously constructed stage
matrix has \(N_q(p-1)\) rows, and its evaluations on normal trees through
\(p-1\) form an invertible square matrix. In a new stage depending solely
on those rows, the extension values \(z_u\) on normal children can be
chosen independently. The possible new stage rows on the normal trees
through \(p\) evaluate distinct monomials in these \(z_u\), with each
exponent at most \(q-1\). On the full grid \(\mathbb F_q^{N_q(p-1)}\)
these monomials are linearly independent as functions by iterated
univariate interpolation; hence the candidate rows span the entire
normal-tree coordinate space.

Old rows remain independent by restriction to earlier normal trees.
Adjoin just enough candidate rows to complete a basis; the new stages
depend only on the old ones. Consequently the resulting explicit
stage matrix has exactly \(N_q(p)\) rows and invertible normal-tree
evaluation matrix. Solving the output system gives all assignments
satisfying (5). The dimension \(N_q(p)\) of that assignment space proves
optimality for a fixed stage matrix.

The grid enumeration in this argument is unnecessary. Index the
normal-tree monomials by their exponent vectors \(\alpha\), a lower set
under componentwise comparison: the weighted degree is at most \(p-1\),
with weights \(|u|\), and the coordinate bounds are \(q-1\).
Choose an enumeration \(a_0,\dots,a_{q-1}\) of the field and evaluate at
the points \((a_{\alpha_u})_u\) indexed by the same lower set. The Newton
polynomials \(\prod_u\prod_{j<\alpha_u}(z_u-a_j)\) form another basis of
the lower-set monomial space, by triangularity of their leading
monomials. Their evaluation matrix is triangular under any order
extending componentwise comparison, with nonzero diagonal.
Thus these finitely many grid points already span.

The diagonal shift preserves the admissible assignment space, as
above, and is a bijective linear transformation on it. Therefore adding
\(\gamma I\) to the same fixed explicit stage matrix gives a universal
SDIRK matrix of the same dimension, not just some SDIRK realization for
each individual assignment.

## 3. Reduced finite rings and nonreduced rings

For a finite product of finite fields \(R=\prod_j\mathbb F_{q_j}\),
condition (5) must hold in each component separately. It is sufficient:
construct the universal matrices componentwise, pad them to the common
width \(\max_j N_{q_j}(p)\) by zero-output stages (with the prescribed
diagonal if applicable), and use the product ring to combine their
entries. Any universal matrix over the product reduces to a universal
matrix in each factor, establishing the same maximum as the minimum
fixed-matrix width over the product. This covers all finite reduced rings
by their standard decomposition.

The general ring test is not in general a quotient by tree equalities.
For example over \(\mathbb Z/4\mathbb Z\), let \(u=[\bullet]\) and
\(v=u\#u\). Every abscissa \(x\) satisfies \(2(x^2-x)=0\), so
\[
  2(f(v)-f(u))=0.
  \tag{6}
\]
But \(x^2=x\) is false at \(x=2\), and the stage weights need not be equal.
The order-three row module over \(\mathbb Z/4\mathbb Z\) is precisely the
submodule defined by (6): the zero stage realizes the leaf row;
a stage of abscissa one and one of abscissa two contribute independent
chain/bushy moments subject only to parity (their difference after
subtracting twice the first row and adjusting the leaf coordinate generates
the even second defect); and a further stage of abscissa zero with nonzero
extension of the chain adjusts the three-vertex tall coordinate independently.
Equivalently the exact lattice calculation below shows the submodule has
index two, matching the index of (6).

## Replay and status

Run the following commands from this packet's directory:

    python3 -B replay.py | diff -u replay.expected.txt -
    python3 -B ring_replay.py | diff -u ring_replay.expected.txt -

The first uses exact finite field operations (including nonprime
fields) to build fixed tableaux, checks actual recursive stage weights
on original and normalized trees, and verifies invertibility for every
common diagonal, including zero. It checks 3,524,340 stage/tree pairs.

The second independently builds finite-ring row modules by integer
Hermite normal form, verifies every extension vector's membership,
and checks the actual resulting explicit matrices, every diagonal
translation, and all 5,648 arbitrary two-stage matrices over
\(\mathbb Z/4,\mathbb Z/6,\mathbb Z/8\). In particular all order-three
modules have index two. The finite enumerations validate instances;
the written proofs give the quantified statements. Neither implies any
change to classical order stage-count records.
