# A uniform Gram recurrence for Runge–Kutta order conditions

A fixed arithmetic circuit produces a sum of squares of every rooted-tree
order residual through order \(p\), even when the tableau coefficients
are left as parameters. It requires \(O(ps^3+p^2s^2)\) arithmetic operations
for \(s\) stages, with no divisions, pivots or tree enumeration.
Over an ordered field, its zero set is exactly the order conditions.
For a fixed \(A\), the circuit also gives a small rank test for whether
**any** output weights can attain order \(p\).

## Recurrence and proof

For a tree \(t\) with branches \(t_1,\ldots,t_k\), use the normalized weight
vector and its augmented version
\[
\mathbf v_t\coloneqq (t_1!\cdots t_k!)\boldsymbol\Phi_t(A),
\qquad
\mathbf w_t\coloneqq (\mathbf v_t,1).
\tag{1}
\]
For a leaf the empty product is one. Extension of a tree of size \(k\)
applies \(L_k\coloneqq\operatorname{diag}(kA,1)\) to its augmented vector.
Rooted sum is entrywise multiplication of the augmented vectors. Therefore
the order residual for a tree of size \(g+1\) is
\(((g+1)\mathbf b^\mathsf T,-1)\mathbf w_t\).

Use grade \(g=|t|-1\). Define
\[
G_g\coloneqq\sum_{\substack{t\ {\rm plane}\\ |t|=g+1}}
                  \mathbf w_t\mathbf w_t^\mathsf T .
\tag{2}
\]
Here *plane* means that the children at every vertex are ordered;
the tableau assigns the same weight vector under any permutation of
siblings. The recurrence is
\[
 G_0=\mathbf1\mathbf1^\mathsf T,\qquad
 E_k\coloneqq L_kG_{k-1}L_k^\mathsf T,\qquad
 G_g=\sum_{k=1}^g E_k\odot G_{g-k}.
\tag{3}
\]
Indeed, the first child of a nonleaf plane tree is uniquely a tree of size
\(k\). Its extension, rooted-summed with the tree consisting of the
remaining children under the original root, recovers the original tree.
Taking outer products converts each entrywise vector product into an
entrywise matrix product. Summing over the two independently chosen
trees gives (3).

The total loss is
\[
\sum_{g=0}^{p-1}
 ((g+1)\mathbf b^\mathsf T,-1)\,G_g\,((g+1)\mathbf b,-1)^\mathsf T.
\tag{4}
\]
Every ordinary rooted tree occurs with positive multiplicity. Hence (4)
vanishes exactly when all order conditions hold over an ordered field.
The recurrence computes each \(E_k\) once, with two dense matrix
multiplications, and uses \(O(p^2)\) entrywise products.
The polynomial identity holds over all commutative rings, but the zero
criterion need not. Over \(\mathbb F_5\), the one-stage tableau \(A=(2)\),
\(\mathbf b=(2)\) has order-one and order-two residuals \(1,2\), and their
squares add to zero.

## Eliminating the output weights for fixed \(A\)

Multiply the first \(s\) coordinates on each side of \(G_g\) by \(g+1\)
and add over \(g\). Write the result as
\[
H\coloneqq
\sum_{g=0}^{p-1}\operatorname{diag}(g+1,\ldots,g+1,1)\,
G_g\,\operatorname{diag}(g+1,\ldots,g+1,1)
=\begin{pmatrix}M&\mathbf h\\ \mathbf h^\mathsf T&N\end{pmatrix}.
\tag{5}
\]
Equation (4) is now \(\mathbf b^\mathsf T\!M\mathbf b
-2\mathbf h^\mathsf T\mathbf b+N\).
Since \(M\) is the Gram matrix of the normalized stage rows, every vector
in its kernel is orthogonal to those rows, and hence to their sum
\(\mathbf h\). Symmetry gives \(\mathbf h\in\operatorname{im} M\).
Every solution of \(M\mathbf b=\mathbf h\) minimizes (4), with value
\(N-\mathbf h^\mathsf T\mathbf b\). Equivalently, there exist order-\(p\)
weights if and only if \(\operatorname{rank}H=\operatorname{rank}M\):
the invertible change of variables
\((\mathbf v,z)\mapsto(\mathbf v-z\mathbf b,z)\) reduces the quadratic
form of \(H\) to that of \(M\) plus
\((N-\mathbf h^\mathsf T\mathbf b)z^2\). Neither nonsingularity of \(M\)
nor a sign assumption on the tableau entries is required.

## Replay and numerical caution

Run `node replay.js`. The integer implementation clears denominators
grade by grade. It agrees with direct plane-tree expansion through order
nine on four small examples. For the 55-stage rational midpoint
extrapolation tableau it certifies order 20 and a positive loss at 21,
without expanding all trees. The three-stage example also verifies the
fixed-\(A\) rank test: ranks \((3,3)\) through order four and \((3,4)\)
through order five, so changing only its output weights cannot attain
order five.

The experiment perturbs two output weights of the 15-stage rational
order-ten midpoint tableau by \(+\varepsilon,-\varepsilon\), without
changing their sum. These are normalized plane-tree weights, not the
weights in [Zhang's numerical search](https://doi.org/10.1007/s11075-024-01783-2).

| Perturbation | Exact loss (rounded) | Direct binary64 Gram evaluation |
|---|---:|---:|
| 0 | 0 | \(-1.36\,10^{-10}\) |
| \(2^{-20}\) | \(1.0440732\,10^{-4}\) | \(1.0440720\,10^{-4}\) |
| \(2^{-28}\) | \(1.5931\,10^{-9}\) | \(1.4796\,10^{-9}\) |
| \(2^{-36}\) | \(2.4309\,10^{-14}\) | \(-1.13\,10^{-10}\) |

The negative loss is roundoff, not evidence of a failed or successful
order condition. Do not replace literal residuals in a near-root
floating-point solve with a direct Gram evaluation. Exact arithmetic,
or a separately validated stable evaluation, is needed for that use.
This packet makes no numerical convergence, Lean certification, or stage
bound claim. The [filtered-span verifier](../rk-filtered-exact-order-verification)
instead chooses a tableau-dependent list of trees and works over fields
without an ordering, when the factorial denominators are units.
