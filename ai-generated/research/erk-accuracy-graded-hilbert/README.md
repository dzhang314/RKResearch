# Exact graded Hilbert-tensor principal-error norm

The earlier [Hilbert lower bound](../erk-accuracy-hilbert-tree-envelope/README.md) uses orthogonal vectors for all proper trees. Here we optimize their correlations instead. The resulting norm is the exact worst-case principal error for a natural **restricted** Euclidean derivative class. It admits a finite tree-Gram formulation at every order, and at principal grade six the whole problem reduces to a single four-by-four correlation matrix and a convex optimization. The sharper bound is not a better empirical score on the existing fifth-order panel.

## 1. Derivative class and Gram formulation

For principal grade $n$, let the signed conventional coefficients be $e_t=(\mathbf b^T\!\boldsymbol\Phi_t(A)-1/t!)/\sigma(t)$ for $|t|=n$. Use a finite-dimensional real Hilbert space decomposed orthogonally into spaces $V_r$, $1\le r\le n$. The vector field value is a unit vector in $V_1$. Require each derivative at the base point to factor through the symmetric Hilbert tensor power as a linear contraction. Require it to send inputs of grades $r_1,\ldots,r_k$ to $V_{1+\sum r_i}$, or to zero above grade $n$. Such jets are realized by polynomial vector fields. Their elementary differentials of order $r$ lie in $V_r$.

Write $M_n(\mathbf e)$ for the maximum norm of the principal error vector on this class. It is at most the [sharp Euclidean minimax](../erk-accuracy-euclidean-minimax/README.md) $\mathcal E_n$: the norm of a symmetric product of vectors does not exceed the product of their norms. The restriction is on the derivative tensors, not on the RK tableau.

For each $r<n$, let $G_r$ be the Gram matrix of the elementary differentials of order $r$. Set $G_1=(1)$. Partition the order $r$ trees by root arity $k$. For two trees $t=[t_1,\ldots,t_k]$ and $u=[u_1,\ldots,u_k]$ in that class, define

\[
 K_{r,k}(t,u)\coloneqq\frac1{k!}\sum_{\pi\in S_k}
   \prod_{i=1}^k \langle F_{t_i},F_{u_{\pi(i)}}\rangle,
 \tag{1}
\]

where a pairing of unequal orders is zero and each remaining pairing is taken from its corresponding $G_j$. This is the inner product of the two symmetrized input tensors, by expanding the symmetrizing average. In particular it depends only on proper-tree Gram matrices. Write $G_r[k,k]$ for the principal submatrix on root arity $k$.

**Theorem.** The following is an exact finite optimization for $M_n$:

\[
 \begin{aligned}
 M_n(\mathbf e)=\max_G\quad&
 \sum_{k=1}^{n-1}\sqrt{\mathbf e_k^T K_{n,k}\mathbf e_k},\\
 \text{subject to}\quad&
 G_1=(1),\qquad G_r\succeq0,\\
 &G_r[k,k]=K_{r,k}\quad(2\le r<n).
 \end{aligned}\tag{2}
\]

Here $\mathbf e_k$ restricts the coefficients to root arity $k$. All matrices are indexed by rooted trees and no workload-dependent choices enter the definition. The equality constraint expresses that the proper-tree contraction can be chosen isometric on the span of its relevant symmetric input tensors.

**Proof.** First use inequality $G_r[k,k]\preceq K_{r,k}$ in place of equality. This is necessary for the derivative contraction, by applying it to arbitrary linear combinations of the symmetric input tensors. It is sufficient as well. Realize each positive semidefinite $G_r$ by vectors in mutually orthogonal $V_r$. The rule taking each input tensor to the corresponding parent vector defines a linear contraction on its span: the Gram inequality guarantees both well-definedness and the required norm inequality. Extend by zero on the orthogonal complement. For fixed $k$ the spaces of input tensors of different total orders are orthogonal, and the outputs of different orders are orthogonal. The resulting direct sum is therefore a contraction.

At order $n$, the linear combination in each root-arity block has norm at most the square root of its input-tensor quadratic form in (2). Realize equality by choosing the derivative on that input span to take the normalized combined input tensor to a common unit vector in $V_n$, and to vanish on its orthogonal complement. The arities use independent derivatives and these input spans are orthogonal to those used at lower orders. Thus the upper bound in (2) is attained for each feasible lower-grade family.

Finally the inequalities may be replaced by equalities without decreasing the objective. Increasing $G_j$ in positive semidefinite order increases all $K_{r,k}$ in positive semidefinite order: realize the larger Gram by adding orthogonal vectors to the old vectors; projection to the old space induces a contraction on the symmetric tensor powers. Process $r$ in increasing order. Add the block-diagonal positive semidefinite matrix with blocks $K_{r,k}-G_r[k,k]$ to $G_r$. The new $G_r$ satisfies the equalities, remains positive semidefinite, and increases all later input Gram matrices. The objective cannot decrease. Every matrix entry is bounded by one in absolute value by induction and contraction, so the feasible set is compact. This proves (2). □

Consequently

\[
 H_n(\mathbf e)\le M_n(\mathbf e)\le\mathcal E_n(\mathbf e)
 \le\sum_{|t|=n}|e_t|.
 \tag{3}
\]

The first inequality takes all proper-tree vectors mutually orthogonal in the previous Hilbert construction; it is one feasible family in (2). Positive definiteness, homogeneity and the triangle inequality follow from the previous bound and the supremum over a fixed derivative class.

For a concrete strict improvement, use the [four-tree order-five example](../erk-accuracy-euclidean-minimax/README.md#1-a-sharp-separation-in-euclidean-spaces) with coefficients $1,1,1,-1$. The two order-three vectors have unit norm and arbitrary inner product $\rho\in[-1,1]$; unary extension preserves their Gram. The input tensors with one additional leaf have Gram one half of the order-three Gram, since the leaf is orthogonal to both vectors. Thus (2) reduces exactly to

\[
 \max_{-1\le\rho\le1}\left(\sqrt{2+2\rho}+\sqrt{1-\rho}\right)
 =\sqrt6,
 \tag{4}
\]

attained at $\rho=1/3$. The simpler Hilbert bound is $\sqrt2+1$, while the unrestricted Euclidean minimax is $2\sqrt2$. Both inequalities in (3) can therefore be strict.

## 2. Principal grade six: a four-by-four convex problem

The order-two Gram is $(1)$. At order four, the unary-root block has the order-three Gram, the two-child tree has squared norm $1/2$, and the bush has squared norm one. Thus all lower data through order four are specified by one positive semidefinite matrix $G_4$ with fixed diagonal $1,1/2,1,1$ in the order bush, mixed, extended bush, tall; $G_3$ is its unary-root principal submatrix.

The order-five Gram occurs in the grade-six objective only in the unary-root contribution. For each order-five root arity, the norm of its weighted vector sum is fixed by the relevant block $K_{5,k}$. Orient these independently constrained blocks so their weighted vector sums lie in the same direction. The largest unary-root contribution is then the sum of those norms. Every other grade-six root uses only vectors of order at most four, so the orientation does not affect its contribution. This eliminates $G_5$ exactly.

Every remaining input tensor inner product is affine in $G_4$. Indeed, the sum of the child orders is at most five, so there is at most one child of order at least three. Any pairing of unequal orders vanishes, and all remaining factors of lower order are fixed. After eliminating the top unary-root contribution, the objective therefore has the form

\[
 \max_{G_4\succeq0,\ \operatorname{diag}$G_4$=d}
 \sum_j\sqrt{a_j$G_4$},\qquad a_j\text{ affine}.
 \tag{5}
\]

This is a convex optimization (maximize a concave function over a convex set), equivalently a semidefinite program by introducing one variable per square root and imposing the corresponding two-by-two positive semidefinite constraint. Only six free entries of $G_4$ remain. No tensor or ODE dimension parameter must be fitted.

### Exact certificates

A rational positive definite candidate gives a lower bound by evaluating (5) and rounding every square root down. For an upper bound pick positive rational $r_j$ and use

\[
 \sqrt{a_j}\le\frac{a_j/r_j+r_j}{2}.
 \tag{6}
\]

The sum of the right sides has form $c+\operatorname{tr}(QG_4)$. For any diagonal $D$ such that $D-Q\succeq0$, positivity of the Gram gives the global bound $c+\sum_i D_{ii}d_i$. The replay constructs such a diagonal from the exact candidate and rational tangents, increasing a positive diagonal slack until Sylvester's criterion passes. It verifies both the primal and dual matrices by exact rational determinants and independently by positive-pivot LDL rank-one decompositions. Integer square roots give the lower bounds; the tangents give the upper bounds. The numerical optimizer only supplied the six rational candidate entries; it is not trusted by the certificate.

## 3. Empirical comparison

The ten published fifth-order tableaux and 74 ODE formulations are the same held-out panel used in the earlier Hilbert comparison. The signed defects are computed exactly from the source tableaux. The certified lower and upper values for (5) differ by less than $2\times10^{-8}$ relatively for all ten methods. No new ODE integrations were performed for this comparison. The reported skill is the previous no-fit weighted pairwise log-error-ratio SSE skill; it is not PCA variance explained.

| Score | Skill | Ranking concordance |
|---|---:|---:|
| Graded Hilbert norm (certified bracket) | 0.7416 | 0.8854 |
| Simpler Hilbert lower bound | 0.7847 | 0.8854 |
| Conventional L2 | 0.7772 | 0.8854 |
| Conventional L-infinity | 0.7883 | 0.8981 |
| Unscaled L2 | 0.8090 | 0.8981 |
| Unscaled L-infinity | 0.8063 | 0.9091 |

The sharper norm is 1.13–2.05 times the simpler bound depending on the method, and it performs worse on each of the three source strata. It does not replace the simpler existing measures. This is an informative negative result: making a worst-case derivative-class measure mathematically sharper does not necessarily improve prediction on an application collection.

## Reproduction and verification scope

The complete Gram characterization is a written mathematical proof. The actual ten numerical optimum brackets are exact rational certificates; the ODE comparison itself uses the archived empirical floating-point data. Run `python3 -B replay.py` from this directory, or pass the path to a checkout's `ai-generated/research` as the argument. It reuses the previous tree metadata and archived panel, and verifies `certificate-inputs.json`. The result is in `result.json`. No SciPy or optimization library is needed for replay. The source of the rational witnesses was a six-variable convex numerical search followed by rational rounding and exact verification.

The [generic Lean dual certificate](../../lean/RKCert/ReviewedNative/GradedHilbertDual.lean) formalizes the square-root lower and tangent inequalities, the trace bound via a positively weighted rank-one decomposition of the dual slack, and their combination for a square-root sum. All four declarations pass Lean 4.34.1, 4.36.0 and 4.37.1 with only the usual foundational axioms. The tensor Gram realization and concrete Sylvester determinant replays are not yet formalized in Lean.
