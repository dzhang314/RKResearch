# Signed principal-error contraction without enumerating rooted trees

**Scope.** The balanced confluent Hermite jet methods have principal residuals determined by two odd-order or five even-order terminal values and a heavy-child reduction. Given those values, the signed principal B-series error of an actual smooth autonomous ODE can be evaluated with a polynomial-in-order jet recurrence, without listing all rooted trees or their elementary differentials. This is a computational identity, not a universal agreement between absolute residual norms and errors on every test problem.

Fix \(n=p+1\), and put \(p=2r+1\) (odd) or \(p=2r+2\) (even). Let
\[
 R_t\coloneqq t!\,\mathbf b^T\boldsymbol\Phi_t(A)-1 .
 \tag{1}
\]
The established terminal profile has residual \(E_0\) for trees all of whose root children have orders at most \(r\). A unique root child \(u\) of size \(m\) with \(n-m\le r\) gives
\[
 R_t=-\frac m{n-m}R_{t'},
 \tag{2}
\]
where \(t'\) is \(u\) with \(n-m\) additional leaves attached to its root. The odd terminal unique child has order \(r+1\), with value \(E_c\). The even terminals have values \(E_{10}\) for unique child of order \(r+1\), \(E_{20}\) for unique child of order \(r+2\) having only small children, \(E_c\) for unique child of order \(r+2\) with a unary child of size \(r+1\), and \(E_{11}\) for two children of order \(r+1\).

Write \(F_t\) for the elementary differential at the chosen initial point \(\mathbf y\) of a smooth vector field \(\mathbf f\), and \(\sigma(t)\) for the standard rooted-tree symmetry coefficient. The method-minus-exact principal local error coefficient is
\[
 \sum_{|t|=n}\frac{R_t F_t}{\sigma(t)t!}.
 \tag{3}
\]
Here and below the Taylor coefficient is the coefficient of the power of the step, with no extra ordinary factorial.

## Recurrence

Let \(\mathbf y_k\) be the exact Taylor coefficients of the ODE solution through order \(n\), so
\[
 \mathbf y_k=\sum_{|t|=k}\frac{F_t}{\sigma(t)t!},\qquad
 Y_r(h)\coloneqq\mathbf y+\sum_{k=1}^r h^k\mathbf y_k .
 \tag{4}
\]
Only the coefficients through \(r+2\) are actually needed. Define coefficient vectors and linear maps
\[
 G_q\coloneqq[h^q]\mathbf f(Y_r(h)),\qquad
 J_q\coloneqq[h^q]D\mathbf f(Y_r(h)).
 \tag{5}
\]
One may compute a \(J_q\)-action by a first-order dual jet, avoiding storage of a dense derivative matrix.

For any tree \(u\) of order \(k\le n\), adjoin \(n-k\) leaves to its root and denote the resulting grade-\(n\) residual by \(\widehat R_u\). Define
\[
 \mathbf Z_k\coloneqq\sum_{|u|=k}
        \frac{\widehat R_u F_u}{\sigma(u)u!},\qquad 1\le k\le n.
 \tag{6}
\]
These vectors have a short causal recurrence. For odd \(p=2r+1\), set
\[
 \mathbf S_m\coloneqq
 \begin{cases}
  E_c\mathbf y_{r+1},&m=r+1,\\
  -m\mathbf Z_m/(n-m),&r+2\le m<n .
 \end{cases}
\]
For even \(p=2r+2\), set
\[
 \begin{aligned}
 \mathbf U&\coloneqq D\mathbf f(\mathbf y)\mathbf y_{r+1}/(r+2),\\
 \mathbf S_{r+1}&\coloneqq E_{10}\mathbf y_{r+1},\\
 \mathbf S_{r+2}&\coloneqq E_{20}(\mathbf y_{r+2}-\mathbf U)+E_c\mathbf U,\\
 \mathbf S_m&\coloneqq -m\mathbf Z_m/(n-m)\qquad (r+3\le m<n).
 \end{aligned}
 \tag{7}
\]
Then for both parities
\[
 k\mathbf Z_k=
    E_0G_{k-1}+
    \sum_{m=r+1}^{k-1}J_{k-1-m}\mathbf S_m+
    \begin{cases}
     \frac{E_{11}}2D^2\mathbf f(\mathbf y)[\mathbf y_{r+1},\mathbf y_{r+1}],
         &p\text{ even},\,k=n,\\
     0,&\text{otherwise}.
    \end{cases}
 \tag{8}
\]
In particular, the desired coefficient (3) is \(\mathbf Z_n\).

## Proof of (8)

Every tree of order \(k\) is formed from a multiset of root children with total order \(k-1\). Its factorial is \(k\) times the product of their factorials. Its symmetry coefficient is the product of their symmetry coefficients times the factorial of each multiplicity of identical children.

If all root children have orders at most \(r\), the padded tree is terminal \(E_0\). The Taylor expansion of \(\mathbf f(Y_r(h))\) aggregates precisely the elementary differentials of all these root-child multisets, with their factorial and symmetry weights except for the common root factor \(k\). Their contribution to \(k\mathbf Z_k\) is \(E_0G_{k-1}\).

If there is one large child \(u\), of order \(m>r\), every other child is small (apart from the even double-child case below). The large child has no multiplicity among those small children. For a fixed \(u\), the same Taylor expansion of \(D\mathbf f(Y_r(h))\) aggregates all possible small children, acting on \(F_u/(\sigma(u)u!)\). The padded parent's coefficient is \(J_{k-1-m}\) times the large-child elementary differential weighted by its padded-parent residual.

When \(m\ge n-r\), the reduction (2) changes this padded-parent residual to \(-m\widehat R_u/(n-m)\). Summing over all such \(u\) gives \(\mathbf S_m=-m\mathbf Z_m/(n-m)\). For the odd terminal \(m=r+1\), it instead gives \(E_c\mathbf y_{r+1}\). For the even terminal \(m=r+1\), it gives \(E_{10}\mathbf y_{r+1}\).

An even child of size \(r+2\) either has only small children or is a unary extension of a tree of order \(r+1\); no other large-child configuration fits. The latter class's exact Taylor sum is \(\mathbf U\) in (7), by the root-factor and derivative formula. Hence its two weighted subclasses give \(\mathbf S_{r+2}\) exactly as claimed.

Two large children can occur only in the even case at \(k=n\), and both then have size \(r+1\) with no other children. Their residual is \(E_{11}\). The ordered pair sum of their elementary differentials is counted with factor \(1/2\), exactly reproducing the unordered symmetry factors, including identical children. This gives the Hessian term. These are all possibilities, proving (8).

The recurrence uses \(O(p^2)\) coefficient actions, ranks no trees, and is linear in the terminal values. Running it on basis terminal profiles gives two or five vector-valued error directions, after which every guarded member of the same Hermite family can be evaluated by a short linear combination. The derivative-jet computation itself has its normal dependence on state dimension, polynomial multiplication, and evaluation complexity of \(\mathbf f\); the \(O(p^2)\) count is not a dimension-free wall-time bound.

The recurrence also applies to a nonautonomous smooth ODE after the standard time-coordinate augmentation, provided its tree conventions are those of that autonomous augmentation. A parameter-selected profile cannot be expected to dominate another profile on every ODE, because the resulting vector directions can cancel.

## Exact independent replay and provenance

The terminal identities used in this packet are proved in the sibling `erk-near-order-hermite-principal-profile` packet, whose manifest is pinned by `INPUTS.sha256`. The contraction theorem and symmetry argument, including repeated children and the autonomous time augmentation, were independently audited by the benchmark lane with no gap identified.

The accompanying dependency-free JavaScript replay compares the recurrence to exhaustive nonplane rooted-tree sums for a generic rational two-component quartic polynomial field. It computes exact derivatives independently of direct one-variable Taylor coefficients, checks the latter against all tree sums through grade 11, and compares all padded grades through \(p+1\) for \(p=5,\ldots,10\). Independent rational terminal values are used so the test does not depend on special cancellations. Mathematical proof above is valid all \(p\); these exact checks are supplementary. No Lean claim.
