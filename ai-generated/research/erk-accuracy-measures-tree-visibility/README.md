# Which Runge–Kutta errors can a problem see?

**Finding.** For the eight fifth-order tableaux in the [domain holdout](../erk-accuracy-measures-domain-holdout/README.md), one number conceals two different behaviors. The principal *chain* defect ranks final errors almost perfectly on the affine systems, but poorly on the nonlinear ones. The maximum relative principal defect over *all* trees does much better on the nonlinear systems. Report these two tableau numbers separately rather than averaging them. Neither the experiment nor the theory implies a universal ordering of methods.

## A measurement and a limitation

Let the method have order $p$, let $n=p+1$, and let $t$ run over the rooted trees of order $n$. Write

$$
d_t\coloneqq \mathbf b^{\mathsf T}\boldsymbol\Phi_t(A)-1/t!. \tag{1}
$$

Here $t!$ is the tree factorial and $\sigma(t)$ the order of its automorphism group. The principal local error is $h^n\sum_t d_t F_t/\sigma(t)$, with $F_t$ the elementary differential at the initial point.

**What is visible on polynomial vector fields?** If the vector field has degree at most $d$, a vertex with more than $d$ children makes its elementary differential zero. Conversely, the remaining order conditions are individually necessary for classical order on *all dimensions* of degree-at-most-$d$ polynomial vector fields. Here is a direct proof that also shows why a universal accuracy ranking fails.

Fix a tree $t$. Introduce a zero-initialized coordinate for each of its vertices. Give each coordinate derivative equal to the product of its child coordinates (the empty product is 1). If a vertex carries subtree $u$, induction gives its exact value at time $h$ as $h^{|u|}/u!$. In an RK step its vector of stage derivatives is exactly $h^{|u|-1}\boldsymbol\Phi_u(A)$: a child's stage values are $h^{|u|}A\boldsymbol\Phi_u(A)$, and the parent multiplies them componentwise. Thus the root's error is exactly $h^n d_t$, not an asymptotic estimate.

Use disjoint copies of the *proper* child subtrees for every chosen $t$ and one common output coordinate $y$. Give $y$ derivative equal to the sum, with arbitrary real coefficients $w_t$, of the products for the roots. Every proper subtree has order at most $p$ and is integrated exactly in the first step. The entire error vector has just one possibly nonzero coordinate, exactly $h^n\sum_t w_t d_t$, for every $h$. Its vector field has degree at most the largest vertex arity used. This also establishes the individual necessity claim by using just one tree.

**Consequence.** On this test family, method A has no larger one-step error than B for every choice of coefficients if and only if the vectors of visible defects satisfy $\mathbf d_A=\lambda\mathbf d_B$ with $|\lambda|\le1$. Indeed, $|\mathbf w^{\mathsf T}\mathbf d_A|\le|\mathbf w^{\mathsf T}\mathbf d_B|$ for every $\mathbf w$ forces the kernel of the latter functional into that of the former, and then fixes the scale. If $\mathbf d_B=0$, both must vanish. For nonproportional vectors there are two polynomial systems, one on which A is exact and B is not, and another on which B is exact and A is not. For *arbitrary* smooth vector fields this proves the obstruction at the principal order, not the ordering of higher terms. These constructed ODEs isolate mathematical mechanisms; they are not substitutes for applications.

A three-coordinate example suffices. Start $x=u=y=0$ and set $x'=1$, $u'=x$, $y'=a u+b x^2$. After one step, both explicit midpoint and Heun have $x=h,\ u=h^2/2$. The exact output is $(a/6+b/3)h^3$; the two numerical outputs are $bh^3/4$ and $bh^3/2$, respectively. With $(a,b)=(1,1)$ Heun is exact and midpoint errs by $-h^3/4$. With $(-1,2)$ midpoint is exact and Heun errs by $+h^3/2$. No change of step size is needed for the reversal.

## A two-number truncation profile, tested against trajectories

Let $\ell_n$ be the chain of order $n$. Compare the two dimensionless quantities

$$
D_{\rm affine}\coloneqq n!\,|d_{\ell_n}|,\qquad
D_{\rm all}\coloneqq\max_{|t|=n} t!\,|d_t| . \tag{2}
$$

The first is read directly from the stability polynomial; on autonomous affine equations only chain elementary differentials survive. It measures one Taylor coefficient, **not** all finite-step linear errors. In particular, if it vanishes or ties, the next unequal order can matter. The second is the worst relative root-output error across the one-tree principal calibrations. One can restrict the maximum to trees of vertex arity at most $d$ for polynomial problems of known degree, but that refinement did not improve the fifth-order result here.

We reanalyzed the published exact-flow benchmark, not the tree-isolation ODEs. It contains 35 tableaux of orders 2–5, 20 systems in 10 application categories, two meshes and two starting states. Twelve systems are affine (including the reversible first-order reaction); the other eight are nonlinear as autonomous systems. Spearman correlations across the eight fifth-order tableaux are computed from median final errors over starts, grouped by system then by application category, and summarized by medians. The overall and subset medians are computed separately; overall is not a weighted mean of the other columns.

| Fifth-order predictor | Affine | Nonlinear | All |
|:---|---:|---:|---:|
| All-tree maximum | .240 | .839 | .391 |
| Chain only | 1.000 | .195 | .814 |
| Chain on affine systems; all-tree maximum otherwise | 1.000 | .839 | .976 |
| Principal coefficient 1-norm | .096 | .723 | .233 |
| Symmetry-weighted RMS (3) | .096 | .723 | .233 |

Median 1.000 does not imply exact rankings on every system: the heat network gives .964. The two domain-holdout DP-family tableaux named ERK5 u=0.3 and u=10 have zero principal chain defect but all-tree maxima 1/4 and 58/3. This separation, rather than a change in formula fitted to observed errors, explains part of the failure of the all-tree ranking on linear examples. At orders 2, 3 and 4 there was no gain from the split on this sample (overall .975, .917, .988). This is a retrospective diagnosis on the *same* domain holdout with only eight methods at order five; representative case prevalence, performance in new families, longer integrations, and the behavior of the nonlinearity split in stiff or near-linear nonlinear applications remain unestablished.

## An elegant alternative norm that did not improve the fifth-order ranking

Define

$$
G\coloneqq\left(\sum_{|t|=n} d_t^2/\sigma(t)\right)^{1/2}. \tag{3}
$$

A shape has $n!/\sigma(t)$ distinct vertex labelings, so up to a factor independent of the tableau, $G$ is the RMS elementary-weight defect of a uniformly labeled rooted tree. The script checks the labeling mass $\sum_t n!/\sigma(t)=n^{n-1}$ in every tested grade.

There is also a precise *model* of random vector-field derivatives for which $G$ is the RMS principal error per coordinate in high dimension. Let the jets $D^kf$ (including $k=0$) at a point in dimension $m$ be independent centered Gaussian tensors with covariance

$$
\mathbb E\big[(D^kf)_{i;\mathbf j}(D^kf)_{i';\mathbf j'}\big]
=\delta_{ii'}m^{-k}\sum_{\pi\in S_k}\prod_{a=1}^k\delta_{j_a,j'_{\pi(a)}} . \tag{4}
$$

These are symmetric input tensors with permutation symmetry; Taylor polynomials realize the jets at that one point. In the Wick expansion of $\mathbb E[F_t^iF_u^i]$ for $|t|=|u|=n$, pairing vertex outputs leaves at most $n$ color classes with at most $n-1$ free indices. Covariance factors contribute $m^{-(n-1)}$. Leading terms must pair both roots and identify no extra vertex indices. Each matched pair of parents must therefore match the colors of its children bijectively across the trees. Continuing recursively gives exactly the root-preserving isomorphisms. All other terms have at least one fewer free index. Thus the limit is $\sigma(t)$ if $t=u$, zero otherwise; substituting in the principal error formula gives (3). Neither those isotropic independent jets nor uniformly labeled trees describe a sample of applied ODEs. In the empirical holdout $G$ did not justify an extra score.

## Fixed coefficient precision and shrinking step size are different limits

The first-order binary rounding measures $K_1,K_2$ in the [quantization investigation](../erk-accuracy-measures-first-comparison/QUANTIZATION-LEAKAGE.md) measure *linear* leakage in the precision scale $v=2^{-q}$. Their vanishing does not always mean exact preservation of the first two order conditions after rounding.

Set $a=1/3$. Consider a four-stage tableau with strictly lower rows $(),(6),(8a,a),(3/2,0,0)$ and weights $(0,-a,a,1)$. For variable $a$ its consistency condition holds identically and its order-two elementary weight is $1/2+(3a-1)^2$, so the specified tableau has order at least two. Independently round all coefficients to nearest with $q\ge2$ significand bits and unrestricted exponent. Each occurrence of $a$, including its sign and power-of-two multiples, rounds compatibly with replacing $a$ by $a+\delta$, where $|\delta|=v/6$. Thus $K_1=K_2=0$ but the *actual* grade-two defect is always $v^2/4$. Direct subtraction of the two stability polynomials gives

$$
R_{a+\delta}(z)-R_a(z)=9\delta^2z^2+(4\delta+6\delta^2)z^3 . \tag{5}
$$

For fixed precision followed by $z\to0$, the first term leads; for fixed $z\ne0$ followed by $q\to\infty$, the term linear in $\delta$ leads in magnitude. For a rational tableau and each eventual binary rounding phase, each elementary weight is a polynomial in $v$: there are $|t|$ tableau coefficient factors per monomial. One can therefore keep the leading exponent pairs in $h$ and $v$ if an exceptional example demands it; comparable sizes or cancellation can require further terms.

**Frequency check.** The union of two existing corpora has 75 *named* tableaux including two earlier controlled examples. Of these, 21 have $K_1=0$; ten also have $K_2=0$. Nine of the ten are fully dyadic, and the remaining classical 3/8 tableau has dyadic output weights so its quadratic-in-$v$ grade-two term also vanishes. Direct exact phase enumeration confirms no occurrence of the effect in these ten. This is a reason to keep (5) as a warning, not to multiply default quantization scores.

## A trial refinement of the arithmetic measure

The output-weight 1-norm measures independent slope perturbations: it is exactly the norm of the functional $\mathbf k\mapsto\mathbf b^{\mathsf T}\mathbf k$ from the infinity norm to absolute value. It does not model all floating-point operations. We tested an elementary refinement for direct sequential accumulation with nearly equal stage slopes. For exactly equal slope $f\ne0$, attach separate first-order relative perturbations to every nonzero product and every addition after the first nonzero product. The error divided by $f$ then has one coefficient $b_i$ per product and one partial weight sum per addition. Its worst-case coefficient is the 1-norm of that concatenated list; its RMS coefficient is the 2-norm under independent centered equal-variance perturbations. For a binary version omit products by signed powers of two, exact on normal binary values absent overflow/underflow. These are models for a *specific* operation order, not hardware-independent bounds on full ODE solves.

On the same measured arithmetic-only increments, the domain-median correlations at orders 2,3,4,5 were (.269,.702,.692,.792) for the weight 1-norm, (.512,.536,.525,.792) for the sequential 1-norm, and (.747,.446,.600,.792) for the binary sequential RMS. The refinements improve this order-two sample but lose at orders three and four without helping at five. Retain the simpler weight norm; it still cannot distinguish all well-conditioned methods.

## Reproduction

Pass the path to the repository's `ai-generated/research` directory. Install the dependencies used by its original two benchmarks (Python, NumPy, SciPy, mpmath, gmpy2, SymPy and Matplotlib). No ODE trajectories are regenerated: the comparisons use the published compressed aggregates and exact rational tableaux. The standalone counterexamples require only the Python standard library.

```sh
python profile.py /path/to/ai-generated/research
python arithmetic.py /path/to/ai-generated/research
python exact_checks.py /path/to/ai-generated/research
# Counterexamples alone:
python exact_checks.py
```

The scripts recompute the numbers; `profiles.json` and `validation.json` are generated by the first script and need not be committed. No Lean theorem or stage-count advance is claimed.
