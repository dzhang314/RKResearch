# A universal integer tree-profile library and finite-radix correction

Status: mathematical proof and exact integer/rational replay, independently peer audited. This gives an explicit fixed matrix supporting **every** list of elementary weights through a given order, not just the exact-flow list. It makes the generic shared-stage library concrete over paid commutative rings. It also gives a uniform finite-radix approximation result for real lower triangular tableaux.

## 1. A library with exactly one stage per tree

Let \(p\ge1\), and let \(\mathcal T_{\le p}\) be the rooted trees with at most \(p\) vertices, ordered by increasing size, with \(N_p\) elements. Assign one stage to each tree type. Define an integer matrix by
\[
 A^{\rm lib}_{t,u}\coloneqq
 \text{the number of children of the root of }t
                 \text{ whose subtree is of type }u.
\tag{1}
\]
This matrix is strictly lower triangular, with nonnegative integral entries. The weight profile of the stage \(t\) at the input tree \(v\) is
\[
                  H_{t,v}\coloneqq
                          \Phi_v(A^{\rm lib})_t .
\tag{2}
\]
Thus \(H\) is a square integer matrix with rows indexed by stages and columns by input trees.

**Theorem.** Its determinant is
\[
                         \det H=\prod_{t\in\mathcal T_{\le p}}\sigma(t),
\tag{3}
\]
where \(\sigma(t)\) is the number of root-preserving automorphisms of \(t\). Over a nonzero commutative ring, \(H\) is invertible if and only if \((p-1)!\) is a unit. In that case the one fixed matrix (1) realizes every prescribed list of raw elementary weights through order \(p\) by choice of output weights.

**Proof.** Orient every tree edge from parent to child. The integer \(H_{t,v}\) counts root-preserving homomorphisms from \(v\) to \(t\): maps of vertices taking each parent-child edge to a parent-child edge. This follows by induction on \(v\). For each child of its root, choose a particular child occurrence of the root of \(t\), then choose a homomorphism of the source child subtree to that target subtree. The choices are independent across the occurrences of source children. Grouping the target children by type gives exactly the multiplicities (1) and the usual Butcher weight recursion. This counts repeated isomorphic branches with their full multiplicities, not as one occurrence.

Fix a representative of \(t\) with distinguished vertex and edge occurrences. For a subset \(F\) of its actual edges, let \(t_F\) be the rooted component containing the root after retaining only edges in \(F\), regarded as a rooted tree type. A root-preserving homomorphism uses only retained edges if and only if it maps into that component. Define a new row by inclusion-exclusion:
\[
       D_{t,v}\coloneqq
         \sum_{F\subseteq E(t)}
                          (-1)^{|E(t)|-|F|}H_{t_F,v}.
\tag{4}
\]
For a fixed homomorphism \(v\to t\), its contribution to this sum is one if it uses every target edge and zero otherwise: sum over subsets containing its actual image edge set. Thus \(D_{t,v}\) counts edge-surjective root-preserving homomorphisms. Inclusion-exclusion is over the distinguished **edges**, so it applies without change when any number of target subtrees are isomorphic.

Only the full subset \(F=E(t)\) has \(t_F=t\); deleting any edge of a connected tree removes at least one vertex from the root component. Hence (4) is a unit lower triangular row operation on \(H\), with integer coefficients when isomorphic pruned components are collected.

If \(|v|<|t|\), an edge-surjective homomorphism is impossible because there are fewer source edges. If \(|v|=|t|\), edge surjectivity implies vertex surjectivity: the root is fixed, and every nonroot target vertex is the child endpoint of some target edge. The map is then bijective on vertices and edges, hence an isomorphism of rooted trees. There are no such maps between distinct types, and there are exactly \(\sigma(t)\) when \(v=t\). Thus \(D\) is upper triangular with diagonal entries \(\sigma(t)\), proving (3).

Every \(\sigma(t)\) divides \((|t|-1)!\), since the automorphisms fix the root and permute the remaining vertices. All these numbers are units when \((p-1)!\) is a unit. Conversely the \(p\)-vertex bush has \(\sigma=(p-1)!\), so invertibility of \(H\) forces that factor to be a unit. This proves the precise guard. For any target row of elementary weights solve \(\mathbf b^\top H\) equal to that row; the triangular operations (4) followed by the upper triangular solve use only inverses of the automorphism counts. \(\square\)

The library is smallest possible among **fixed stage matrices capable of realizing every such target list**. Indeed, a surjective map from an \(s\)-stage output vector to \(N_p\) independent target coordinates requires \(s\ge N_p\) (over a nonzero commutative ring, reduce a surjection modulo any maximal ideal). This is not a minimum-stage claim for a particular order or for a particular repair. The existing shared-stage library theorem gives analogous spans for restricted row supports; (1) instead makes the unrestricted full-coordinate library explicit with its exact determinant.

## 2. A prescribed common diagonal gives the same determinant

For any matrix \(A\) and scalar \(\gamma\) in a commutative ring there is a useful tree identity:
\[
       \Phi_v(A+\gamma I)=
            \sum_{F\subseteq E(v)}\gamma^{|F|}
                                      \Phi_{v/F}(A).
\tag{5}
\]
Here \(v/F\) means the rooted tree obtained by contracting all the edges in the chosen subset, including the empty contraction. Edges are again occurrence edges.

To prove (5), expand the stage-index sum for the weight vector with its root index fixed. At each edge choose either the matrix entry from \(A\) or its \(\gamma\delta_{ij}\) part. The latter forces equality of the stage indices at the two endpoints and contributes \(\gamma\). After contracting all such edges, the remaining stage labels are precisely the labels of the quotient tree, with the ordinary \(A\)-edge factors. Thus each chosen subset gives exactly the corresponding summand of (5). This argument is coefficientwise and requires no division, even when \(\gamma\) is a nonunit.

In particular replacing (1) by \(A^{\rm lib}+\gamma I\) replaces its profile matrix \(H\) by a unit upper triangular column transformation: every nonempty contraction has smaller order. The determinant (3) is unchanged. More generally let
\[
                  A_{\rho,\gamma}^{\rm lib}
                           \coloneqq \rho A^{\rm lib}+\gamma I .
\tag{6}
\]
For a unit \(\rho\), the tree-profile matrix remains invertible under the same unit guard, since scaling the strict matrix multiplies its \(v\)-column by the unit \(\rho^{|v|-1}\), then (5) applies. Thus the fixed full-coordinate library has \(N_p\) stages with **any prescribed common diagonal**, including a nonzero or unit diagonal for strict SDIRK.

## 3. Repair a near-tableau over the finite-radix ring

Let \(R_B=\mathbb Z[1/B]\) with \(B\ge2\), and suppose \(p!\) is a unit in \(R_B\), equivalently \(p\) is smaller than the least prime not dividing \(B\). Let \((A,\mathbf b)\) be a real lower triangular RK tableau of order at least \(p\). The class can be explicit, varying-diagonal DIRK, or strict SDIRK.

**Corollary.** It can be approximated arbitrarily closely, after adding at most \(N_p-1\) stages, by tableaux over \(R_B\) satisfying all elementary weights through order \(p\) exactly. No existing stage has to be replaced by a different structure, and the common diagonal can be preserved as a common diagonal in the strict SDIRK case.

Choose approximations \((\widehat A,\widehat{\mathbf b})\) over \(R_B\) respecting the lower triangular structure and, if required, a common nonzero diagonal. They exist by density, with original structural zeros kept zero if desired. If the original common diagonal already belongs to the radix ring it can be kept at that exact value; otherwise approximate it by a common nonzero value. Let \(\gamma=\widehat a_{11}\). For the explicit case \(\gamma=0\). For any class requiring nonzero diagonal entries, take the approximations sufficiently fine that every such entry remains nonzero.

Use the scaled library (6) with any positive radix unit \(\rho\). Its first, leaf stage is a pure \(\gamma\)-diagonal stage, with weight-vector entries \(\gamma^{|v|-1}\) for every \(v\). The first stage of the approximating lower triangular tableau has exactly these same entries, since it too has no strict predecessors and diagonal \(\gamma\). Reuse this first stage as the library's leaf. Append only the \(N_p-1\) nonleaf library rows: each row refers to that shared first stage and to earlier appended library stages, with no other connections to the original stages. The old rows have no connections to any new stages. Thus all old stage profiles are unchanged and all library profiles are exactly those of (6), despite the merged first stage.

Compute the raw elementary-weight deficits
\[
        e_v\coloneqq
          \frac1{v!}-\widehat{\mathbf b}^{\top}
                                    \Phi_v(\widehat A),
                   \qquad |v|\le p .
\tag{7}
\]
These all lie in \(R_B\), because \(v!\) divides \(p!\). Let \(H_{\rho,\gamma}\) be the library profile matrix and choose its correction weights by
\[
                         \mathbf w^\top H_{\rho,\gamma}
                                       =\mathbf e^\top .
\tag{8}
\]
Its invertibility proved in Sections 1–2 gives \(\mathbf w\in R_B^{N_p}\) exactly. Add \(w_\bullet\) to the first old output weight, and use the other \(w_t\)'s for the appended stages. The equality of the shared first-stage profiles makes the output change exactly the left side of (8). All paid order conditions are now exact.

For fixed positive \(\rho\), the correction \(\mathbf w\) tends to zero as the coefficient approximations tend to the intended tableau: (7) tends to zero and the inverse in (8) is continuous as \(\gamma\) tends to the first original diagonal. The limit tableau is the original one padded by unused library stages; it has exactly the same elementary weights and local RK step map as the original (on the usual local stage branch for implicit methods). All elementary weights of each fixed tree therefore converge. If the original has exact order \(p\), any nonzero next-order residual persists for sufficiently good approximations. If \(p\) is the radix's maximal admissible order, exact order \(p\) holds automatically for every repair.

There is also a stronger padded-coefficient convergence statement. Let \(\rho_j\to0\) run through positive radix units, and choose the original approximations sufficiently fine that \(\|\mathbf e_j\|=o(\rho_j^{p-1})\). This is possible by density and continuity of the finitely many paid weight polynomials. The inverse of the profile matrix in (8) grows at most as \(O(\rho_j^{-(p-1)})\) as \(\gamma\) stays in a fixed bounded neighborhood: factor it into the fixed inverse of (2), the inverse column scales \(\rho_j^{-(|v|-1)}\), and the inverse of the unit triangular contraction transformation (5), whose entries are polynomial in bounded \(\gamma\). Hence the added output weights still tend to zero. The library's strict entries now also tend to zero. In the limit all added rows are pure first-diagonal rows (zero rows in ERK) with zero output weights. This gives approximation in the ordinary finite-dimensional padded tableau space, not just convergence of its outputs.

For \(\gamma=0\) and a fixed sufficiently small \(\rho\) the added stage clocks lie in \([0,1]\), since they are \(\rho\) times the root valencies of the tree types. No such guard is claimed for arbitrary old clocks, and the correction weights need not be nonnegative. At \(p=2\) the library contains only the leaf and its one-edge extension; with \(\rho=1,\gamma=0\), (8) reduces exactly to the earlier one-extra-stage dyadic order-two correction. The required counts of **extra** stages are \(N_p-1\), such as \(1,3,7,16,36\) at orders two through six. Beyond the binary order-two case no optimal repair-stage count is claimed.

These are ring-valued approximation results with arbitrarily long finite radix significands. They do not imply that the repair fits one fixed floating-point precision or that the resulting methods have good numerical conditioning.

## 4. Exact replay

The replay builds (1) through order eight (200 tree stages), enumerates the actual target edge subsets in (4), and checks the unit triangular row transform and every diagonal. Through order six it also independently counts complete homomorphism image-edge masks, including repeated child occurrences (1,743 pairs), and checks the exact integer determinants by Bareiss elimination. The contraction identity (5) is checked as a polynomial in \(\gamma\) by an independent actual stage recursion throughout the same orders (48,968 polynomial matrix entries).

The arbitrary raw profile solve is checked in four composite residue rings, including cases where \((p-1)!\) is a unit but \(p!\) is not; these are profile, not order-target, tests (306 coordinates). The finite-radix correction is exercised by deliberately perturbing a live edge and output weight of exact Euler-extrapolation tableaux, so every repair is nontrivial rather than an already-representable unchanged method. Fifteen repairs at orders two through six check 204 paid tree identities, the radix denominator guard, the merged origin, and a failed next chain. Each tested correction magnitude is bounded exactly by \(\rho^2\) on its chosen finer mesh, an illustration of the padded convergence argument rather than a claimed uniform numerical bound.

Finally, two order-two variable/common-diagonal controls and a fourth-order common-diagonal control check the merged pure-first-stage construction at two meshes each (24 paid identities). The last uses a rational common diagonal not initially in the chosen radix ring, so the diagonal is genuinely approximated. All checks are exact integer or rational operations, not numerical ODE experiments or native Lean proofs.
