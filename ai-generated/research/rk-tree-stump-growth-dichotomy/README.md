# Growth dichotomies for finite prefixes of minimal tree–stump algebras

For a fixed complete elementary-weight series with a finite-dimensional minimal tree–stump algebra \(B\) over a field \(K\), let \(s_{\mathcal C}(p)\) be the minimum number of stages of a tableau of class \(\mathcal C\) matching its weights on trees of order at most \(p\), or infinity if no such tableau exists. This is not the minimum number of stages for classical accuracy order \(p\).

The [complete-series criterion](../rk-tree-stump-existence/README.md) characterizes the finite realizations and the [finite-algebra lift](../rk-tree-stump-finite-algebra-lift/README.md) gives general upper bounds. We prove matching growth rates in some cases.

**Theorem.** Suppose \(B\ne0\) is finite-dimensional, and use strict SDIRK to mean a common nonzero diagonal (or a specified common nonzero diagonal).

- For unrestricted RK over an infinite perfect field, \(s_{\rm RK}(p)\) is eventually \(\dim B\) when \(B\) splits as \(K^{\dim B}\), and is \(\Theta_B(p)\) otherwise.
- For all four classes over **any** field, when \(B\) splits, \(s_{\mathcal C}(p)\) is eventually \(\dim B\) if the canonical tableau belongs to the class up to permutation, and \(\Theta_B(p)\) otherwise.
- For nonsplit \(B\) over an infinite perfect field, ERK, DIRK and strict SDIRK prefixes require \(\Omega_B(p)\) stages and admit \(O_B(p^2)\) stages. Over a finite field, no class realizes sufficiently long prefixes.

The lower bounds below hold over every field, including imperfect fields. Explicit constants can be taken from finite generating and separating families.

## 1. Bounded-grade expressions and observation

Use grade \(|t|-1\) for a tree, so rooted sum adds grades, extension adds one, and a stump has an additive grade increment. Fix a spanning list of tree evaluations in \(B\) of grades at most \(G\ge1\), and a spanning list of stump functionals on \(B\) of increments at most \(H\). The second list exists because minimality means that all stumps together separate points, and \(B\) is finite-dimensional. Each element of \(B\) can be represented by a fixed combination of trees of grade at most \(G\).

A finite linear combination of expressions made by rooted sums, extensions and one outer stump is itself a linear combination of elementary-weight conditions. If the total grade is at most \(p-1\), two realizations of the prefix must agree on this expression, including when its scalar coefficients depend on the candidate tableau.

When a full-series realization of the required class exists, it can be reduced to \(\dim B\) stages, preserving the class. At \(p-1\ge G+H\) the known finite tree–stump submatrix has rank \(\dim B\), so the prefix needs exactly that many stages.

## 2. Nonsplit algebras

If \(B\) is nonsplit, either its nilradical is nonzero or its reduced quotient has a field factor strictly larger than \(K\). In the first case take a nonzero square-zero element \(v\) (a highest surviving power of a nonzero nilpotent). In the second case, when there is no nilradical, take an element \(v\) supported on the nonsplit factor with value outside \(K\).

Represent \(v\) by trees of grade at most \(G\). Let \(\mathbf x\) be the corresponding vector in a candidate \(s\)-stage tableau. Form the monic squarefree polynomial
\[
P(Z)\coloneqq\prod_{a\in\{x_1,\ldots,x_s\}}(Z-a).
\tag{1}
\]
We have \(P(\mathbf x)=0\) coordinatewise but \(P(v)\ne0\). In the square-zero case, if zero is not a root then \(P(v)=P(0)1+P'(0)v\ne0\) because \(1,v\) are independent. If zero is a root then \(P'(0)\ne0\) since it is a simple root. In the reduced case no factor vanishes at the selected component in the extension field. The same argument covers the empty product if a zero-stage candidate is allowed.

Some stump from the fixed separating family is nonzero on \(P(v)\). Rooted-sum multiplication expresses the polynomial in (1) by trees of grade at most \(Gs\), and applying the stump costs at most \(H\). The tableau gives zero on this expression, contradicting agreement whenever \(Gs+H\le p-1\). Consequently
\[
\boxed{Gs_{\mathcal C}(p)+H>p-1}
\]
for any finite stage count of any class. This uses the squarefree annihilator of the represented weight vector, not a determinant or rank inequality alone.

Over a finite field of size \(q\), use instead \(P(Z)=Z^q-Z\), annihilating every vector at every width. It is nonzero on the chosen \(v\) for the same reasons: in the square-zero case it is \(-v\), and the only roots in an extension field are the elements of \(K\). Thus \(p-1\ge qG+H\) makes the prefix impossible at any width.

## 3. Triangular constraints when the algebra splits

Let \(B=K^d\) with coordinate idempotents \(e_i\). Write \(D\) for the extension operator in this basis and \(M_i\) for multiplication by \(e_i\). Represent each idempotent using trees of grade at most \(G\). In any candidate tableau, each represented multiplication operator is a diagonal matrix, even if the represented vectors are not idempotent.

For an off-diagonal edge \(j\to i\) with \(D_{ij}\ne0\), the operator \(M_i[D,M_j]\) sends \(e_j\) to \(D_{ij}e_i\). Here the commutator is \([D,M_j]=DM_j-M_jD\). Its candidate version is strictly lower triangular for every lower-triangular stage matrix: the commutator of a lower-triangular matrix with a diagonal matrix has zero diagonal, and left multiplication by a diagonal matrix preserves strict lower triangularity.

If the off-diagonal graph of \(D\) contains a directed cycle, follow it for exactly \(s\) edges in an \(s\)-stage candidate. The resulting product of strictly lower-triangular matrices is zero. In \(B\), starting at the first idempotent, it produces a nonzero multiple of the terminal idempotent. Select a stump that detects this terminal element. Each edge costs at most \(2G+1\) in grade, regardless of where the walk stops. Agreement is impossible if
\[
G+s(2G+1)+H\le p-1.
\tag{2}
\]
This proves a linear lower bound for DIRK and its subclasses. If there is no such cycle, a topological ordering makes the full canonical tableau lower triangular.

For ERK, a nonzero diagonal entry \(D_{ii}\) is an additional obstruction: repeat \(M_iD\), which multiplies \(e_i\) by \(D_{ii}\) but is strictly lower triangular in the candidate. For strict SDIRK with common diagonal \(\gamma\ne0\), use \(M_i(D-\gamma I)\) at any coordinate where \(D_{ii}\ne\gamma\). The candidate counterpart is strictly lower triangular. Repetition of either operator costs at most \(G+1\) per step; thus (2) holds with \(G+1\) in place of \(2G+1\). The bound is uniform in the candidate's choice of \(\gamma\). If no diagonal mismatches are possible because the canonical diagonals are all one common nonzero value, the remaining obstruction is exactly the off-diagonal cycle criterion.

## 4. Matching constructions in the split case and the SDIRK shift

For any split algebra \(B=K^d\), take \(p\) layers of \(d\) stages, with blocks \(D\) from the preceding layer and zero elsewhere, and put the output on the final layer. Starting from the unit leaf, layer \(j\) gives the correct tree evaluation for orders at most \(j\). This gives an ERK prefix with \(dp\) stages over **any** field, regardless of the graph of \(D\). Together with §3 it proves the split growth dichotomy.

A general diagonal-shift observation also extends the upper constructions to strict SDIRK. In any algebraic tree model, replacing its extension operator by the operator plus \(\gamma I\) transforms each tree evaluation into a linear combination, with coefficients in \(K\), of old evaluations of trees of no larger order. This follows recursively by replacing each branch extension by the sum of the old extension and \(\gamma\) times the branch, distributing products. The latter term joins the branch root to the current root without an extension, reducing the number of edges. Hence any two models agreeing through order \(p\) continue to agree through order \(p\) after the same shift.

Apply the ERK construction to the algebra model with extension \(D-\gamma I\), then add \(\gamma I\) to the stage matrix. The result has common diagonal \(\gamma\) and matches the desired prefix. For split \(B\), the same \(dp\) bound holds. For arbitrary \(B\) over an infinite perfect field, the finite-algebra lift gives \(O_B(p^2)\) stages; its bound can be made uniform in \(\gamma\) by choosing the full generating basis of \(B\) rather than the smaller extension image.

This completes the theorem: the nonsplit unrestricted lower bound matches the earlier linear upper construction; the split lower bounds match the layer construction. Nonsplit triangular classes still have a gap between linear and quadratic growth.

## Reproduction and scope

These are written proofs, not yet Lean-certified. The replay checks the squarefree annihilator for square-zero and quadratic-extension elements over prime fields, the cycle and diagonal operator identities, and the layer/diagonal-shift constructions by evaluating actual rooted-tree weights. It is a finite check of the ingredients, not an exhaustive proof of the general theorem.
