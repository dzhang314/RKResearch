# Integer profile library with independent stage clocks

Status: mathematical addendum to the universal integer tree-profile library, with exact arithmetic replay, independently peer audited. It is an algebraic construction for repairing colored order conditions over a coefficient ring, not an empirical recommendation about independently storing or recomputing abscissae.

## 1. The colored determinant

Use the ordinary nonautonomous colored-tree convention: the root and all internal vertices are state-colored, while each nonroot leaf may be state- or time-colored. A time leaf has no descendants. Write \(|t|\) for the total number of vertices of both colors, \(t!\) for the ordinary factorial of the underlying uncolored tree, and \(\sigma_{\rm col}(t)\) for its color-preserving rooted automorphism count.

Let \(m_t\) be the number of time-leaf children of the root of \(t\); its other children are state-rooted colored subtrees. For a tableau with independent clock vector \(\widehat{\mathbf c}\), the weight recursion is
\[
 \Phi_t(A,\widehat{\mathbf c})
  =\widehat{\mathbf c}^{\odot m_t}
      \odot\prod_{u\text{ state-child of }t}^{\odot}
                          A\Phi_u(A,\widehat{\mathbf c}).
\tag{1}
\]
In particular the state leaf has weight \(\mathbf1\). The colored order conditions through \(p\) are \(t!\,\mathbf b^\top\Phi_t(A,\widehat{\mathbf c})=1\) for every such tree of size at most \(p\); all-state trees are included. This is the independently stored clock convention, not the internally consistent restriction \(\widehat{\mathbf c}=A\mathbf1\).

Order the colored tree types of size at most \(p\) by increasing size, with \(N_p^{\rm col}\) types. Assign one stage to each type, and define
\[
 \begin{split}
 A^{\rm lib}_{t,u}&\coloneqq\text{multiplicity of the state-child type }u
                                         \text{ at the root of }t,\\
 \widehat c^{\rm lib}_t&\coloneqq m_t .
 \end{split}
\tag{2}
\]
The stage matrix is strictly lower triangular and both objects have nonnegative integer entries. Then the square profile matrix
\[
                 H_{t,v}\coloneqq
                       \Phi_v(A^{\rm lib},\widehat{\mathbf c}^{\rm lib})_t
\tag{3}
\]
satisfies
\[
               \det H=\prod_{|t|\le p}\sigma_{\rm col}(t).
\tag{4}
\]

The proof is the same image-edge argument as for the uncolored library, but both edge colors must be retained. Equation (3) counts root- and color-preserving directed homomorphisms from \(v\) to \(t\). Inductively, each time-leaf occurrence of \(v\) chooses one of the \(m_t\) actual time leaves at the target root, and each state-child occurrence chooses a target state child and then a rooted homomorphism into its subtree. These independent choices give exactly (1)–(2).

Take a representative of \(t\) with distinguished vertices and edges, and for each subset \(F\) of its occurrence edges let \(t_F\) be the connected component of the root using the retained edges, with colors inherited. This is again an allowed colored tree: an internal state vertex that loses its children remains a state leaf, and time leaves never acquire children. The integer row transform
\[
           D_{t,v}\coloneqq
                \sum_{F\subseteq E(t)}
                    (-1)^{|E(t)|-|F|}H_{t_F,v}
\tag{5}
\]
counts the homomorphisms using every target edge, by inclusion-exclusion over their actual image edge sets. Repeated identical state subtrees and repeated time leaves are counted as separate occurrences in this sum.

Only the full edge subset retains the whole root component, so (5) is a unit lower triangular row transform. Edge surjectivity requires \(|v|\ge|t|\); at equal size it forces a rooted vertex bijection because every target nonroot vertex is the child endpoint of an edge. Thus it is a color-preserving isomorphism. The transform gives an upper triangular matrix with diagonal \(\sigma_{\rm col}(t)\), proving (4).

Since the root is fixed, every such automorphism count divides \((|t|-1)!\). The all-state bush of size \(p\) has automorphism count \((p-1)!\). Consequently this profile matrix is invertible over a nonzero commutative ring **if and only if** \((p-1)!\) is a unit. It realizes every raw colored target list through \(p\) by choice of output weights. There can be no smaller single fixed stage/clock library for all such targets, by the same surjection argument over a maximal residue field as for the uncolored library.

The cumulative stage counts \(N_p^{\rm col}\) at orders one through six are \(1,3,8,21,58,166\). These are universal-library sizes, not ordinary minimal-stage order bounds.

## 2. Shift the diagonal and the independent clock separately

For a colored source tree \(v\), partition its edges into \(E_y(v)\), whose children are state vertices, and \(E_t(v)\), whose children are time leaves. For subsets \(F\subseteq E_y(v)\), \(G\subseteq E_t(v)\), write \(v/(F,G)\) for the colored tree resulting from contracting the chosen state edges and deleting the time leaves of the chosen time edges. These operations retain a state root, and reduce the size by \(|F|+|G|\).

There is a denominator-free identity in every commutative ring:
\[
 \Phi_v(A+\gamma I,\widehat{\mathbf c}+\eta\mathbf1)
   =\sum_{\substack{F\subseteq E_y(v)\\G\subseteq E_t(v)}}
        \gamma^{|F|}\eta^{|G|}
                       \Phi_{v/(F,G)}(A,\widehat{\mathbf c}).
\tag{6}
\]
Indeed, expand the stage-index expression for (1), with stage indices only on state vertices and the root index fixed. Choosing the diagonal \(\gamma\delta_{ij}\) term on a state edge identifies its two stage indices, precisely contracting that edge. Choosing the constant \(\eta\) term for a time-leaf factor deletes that leaf. The remaining factors, with the state indices on contracted components identified, are exactly the indicated smaller colored-tree weight. This proves (6), including occurrence multiplicities.

Thus (6) produces a unit upper triangular column transform on the finite library, independently of \(\gamma,\eta\). Scaling both \(A\) and the independent clock vector by a scalar \(\rho\) multiplies the column for \(v\) by \(\rho^{|v|-1}\), since every state or time edge contributes one scaled factor. Hence the library
\[
 \begin{split}
    A_{\rho,\gamma}^{\rm lib}&\coloneqq
                              \rho A^{\rm lib}+\gamma I,\\
    \widehat{\mathbf c}_{\rho,\eta}^{\rm lib}&\coloneqq
                     \rho\widehat{\mathbf c}^{\rm lib}
                                      +\eta\mathbf1
 \end{split}
\tag{7}
\]
has an invertible profile matrix under the same unit guard whenever \(\rho\) is a unit. The two shifts are deliberately independent: adding a common diagonal does not force any change in the independently specified stage clocks.

## 3. Exact colored correction over a finite radix

Let \(R_B=\mathbb Z[1/B]\), and suppose \(p!\) is a unit in that ring. Let \((A,\mathbf b,\widehat{\mathbf c})\) be a real lower triangular tableau satisfying all colored order conditions through \(p\). Choose approximations \((\widetilde A,\widetilde{\mathbf b},\widetilde{\mathbf c})\) in \(R_B\), respecting the triangular structure and the common nonzero diagonal if required. Keep the independent clock approximations as given; they need not equal the approximate matrix's row sums.

Use the library (7), with \(\rho\) any positive radix unit,
\(\gamma\) equal to the approximate first diagonal entry, and \(\eta\) equal to the approximate first independent clock. Its leaf-indexed stage has no strict predecessors, diagonal \(\gamma\), clock \(\eta\). This gives every colored input profile at that stage the product of \(\gamma\) for each state edge and \(\eta\) for each time edge, directly by (1). The first stage of the approximating lower triangular method has exactly this same profile. Reuse it as the leaf-indexed library stage, appending only the \(N_p^{\rm col}-1\) other rows. All new strict connections are within the library; old stage profiles are unchanged.

Define the raw deficits of the colored elementary weights
\[
       e_v\coloneqq\frac1{v!}
          -\widetilde{\mathbf b}^{\top}
                        \Phi_v(\widetilde A,\widetilde{\mathbf c}),
                              \qquad |v|\le p .
\tag{8}
\]
Each belongs to \(R_B\) because the factorial divides \(p!\). Solve the finite invertible profile problem
\[
                          \mathbf w^\top H_{\rho,\gamma,\eta}
                                      =\mathbf e^\top
\tag{9}
\]
over the ring. Add the leaf correction to the first original output weight, and put the other corrections on the new stages. The equality of the shared pure-first-stage profiles makes all colored weights through \(p\) exact, not merely the autonomous subset.

The approximation and padded convergence proofs are unchanged from the uncolored library. For fixed \(\rho\), the deficits and correction weights tend to zero, while the new entries converge to those of an unused library at the limiting first diagonal and clock. If \(\rho\to0\) through units and the approximations satisfy \(\|\mathbf e\|=o(\rho^{p-1})\), the correction still tends to zero: the inverse profile matrix factors into the fixed inverse of (3), the inverse column scales bounded by \(O(\rho^{-(p-1)})\), and the inverse triangular shift (6), polynomial in bounded \(\gamma,\eta\). Then the added strict entries and independent clock offsets from the first stage also tend to zero. The limit is the original tableau padded by unused pure-first-diagonal rows with first clock and zero output weights.

This gives exact nonautonomous order at least \(p\) over the admissible finite radix. It gives exact order \(p\) for sufficiently close approximations if the original has exact order \(p\), and automatically at the radix's maximal admissible order (the all-state next chain already fails). The new independent clocks need not be internally consistent with their matrix rows, and the correction weights need not be nonnegative. If internal consistency is required, use the ordinary uncolored library and set every stored clock to the exact row sum instead. Neither result imposes one fixed mantissa length or recommends a particular floating-point clock-storage policy.


### Prescribing the first inadmissible grade

There is a useful coefficient-ring consequence of the slightly weaker library guard \((p-1)!\), common to the colored and uncolored constructions. Let \(\ell\) be the least prime not dividing \(B\). The maximal exact order is \(\ell-1\), but the library **through grade \(\ell\)** is still invertible, because \((\ell-1)!\) is a unit. Thus one can pay every lower-order elementary weight exactly and prescribe arbitrary raw values in \(R_B\), independently, for all trees of size \(\ell\). Their exact-flow targets are impossible individually (every such factorial contains the root-size factor \(\ell\)), yet there is no further relation among the possible raw values imposed by the lower order conditions when sufficiently many stages are allowed. Their attainable residuals can be arbitrarily small since \(R_B\) is dense.

The same correction argument applies to a nearby tableau using the library through \(\ell\): choose the raw targets on that grade in \(R_B\) approaching the intended real values, and use their deficits instead of \(1/v!\) in (8) on that grade. All the deficits then tend to zero. This protects the distinction between an unavoidable first failed grade and a quantitative lower bound on the magnitude of its residuals; the latter does not follow from the radix ceiling alone. As throughout, no fixed-mantissa claim is made.

## 4. A smaller adaptive order-two repair

For the three order-two conditions, a single adaptive extra stage suffices even with independent clocks. Let \(\mathbf d=A\mathbf1\) for the approximating tableau, and let \(e_0,e_d,e_c\) be the exact deficits of \(\mathbf b^\top\mathbf1=1\), \(\mathbf b^\top\mathbf d=1/2\), and \(\mathbf b^\top\widehat{\mathbf c}=1/2\), respectively. Put \(\gamma=a_{11}\), \(\eta=\widehat c_1\). Take any nonzero radix unit \(\rho\) as the new output weight, add \(e_0-\rho\) to \(b_1\), and give the new stage diagonal \(\gamma\), its only strict coefficient into the first stage, and its independent clock as follows:
\[
       a_{s+1,1}=\frac{e_d-e_0\gamma}{\rho},
        \qquad
       \widehat c_{s+1}=\eta+\frac{e_c-e_0\eta}{\rho}.
\tag{10}
\]
The row sum of the new stage is \(\gamma+a_{s+1,1}\), so the output sum changes by \(e_0\), the state clock moment by \(e_d\), and the independent time moment by \(e_c\). All three equations hold in the ring.

Letting \(\rho\to0\) through units with the original deficits \(o(\rho)\) makes the new strict coefficient and clock offset tend to zero, as well as both output corrections. This retains the common diagonal if required. It uses only one extra stage because the new coefficients are adapted to the deficits, not a fixed universal library for arbitrary targets. For binary explicit tableaux one extra stage is again uniformly optimal by the ordinary two-stage order-two obstruction (the state moment alone forces \(a_{21}\) to be a dyadic unit).

## 5. Exact replay

The companion script builds the colored library through order six, checking the occurrence-edge row transform and determinant diagonals. It independently counts 3,879 colored homomorphism/image-edge-mask pairs through order five, and checks 31,435 entries of the two-variable polynomial shift identity (6) against the actual recursion in \(\gamma,\eta\). It checks 232 arbitrary raw profile coordinates over composite residue rings with the unit guard, including examples where \(p!\) is not invertible.

Eight nontrivial finite-radix repairs verify 80 paid colored identities, including the independent first clock of the signed three-stage order-three example, classical RK4 with a separately perturbed clock, a common-diagonal order-two method, and a shifted colored common-diagonal order-three method. An additional eight adaptive one-stage repairs check all 24 low-order colored conditions. The replay also prescribes 84 raw targets at the first inadmissible grade in binary and radix six, verifying every lower paid weight and that each inadmissible exact target fails. The tests deliberately disturb an output weight and an independent clock before correction. No ODE solves or application counts are added, and no native Lean proof is claimed.
