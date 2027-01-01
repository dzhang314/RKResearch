# Rigidity of the high-order rooted series

This complements the [canonical realization theorem](PROOF.md). It concerns raw elementary weights and requires neither order conditions nor triangularity.

**Theorem.** Over an integral domain, two finite Runge–Kutta tableaux whose elementary weights agree for every tree of sufficiently large order agree on every nonleaf tree. The order-one condition is the sole possible exception. The assertion holds over every reduced commutative ring, and fails over every nonreduced commutative ring.

## Proof

Fix a nonleaf tree $t$, of order $d\ge2$. The rooted sum of $k$ copies of $t$ has order $1+k(d-1)$ and weight vector $\boldsymbol\Phi_t(A)^k$, with the power taken entrywise. For the two tableaux, concatenate the respective weight vectors into $x$, and concatenate the output weights into $w$, with a minus sign for the second tableau. The difference on this repeated rooted sum is

$$M_k\coloneqq\sum_i w_i x_i^k.$$

For positive $k$, omit all zero nodes. Let $m$ be the number of remaining nodes (repetitions may be omitted by adding weights). The monic polynomial

$$P(X)\coloneqq\prod_{i=1}^m(X-x_i)$$

has nonzero constant coefficient. For every $k\ge1$, multiplying $P(x_i)=0$ by $w_i x_i^k$ and summing gives

$$\sum_{j=0}^m [X^j]P(X) M_{k+j}=0.$$

Thus $m$ consecutive zero moments starting at any positive index force every earlier positive moment to vanish, by backwards induction and cancellation of the nonzero constant coefficient. In particular $M_1=0$. If no nonzero node remains, every positive moment is already zero.

This proves the theorem over domains. Over a reduced ring, apply the domain result modulo every prime ideal and use the fact that the intersection of the prime ideals is the nilradical, which is zero. Conversely, any nonreduced ring has a nonzero square-zero element $a$ (take a suitable power of a nonzero nilpotent). Use the two-stage explicit matrix with sole nonzero entry $A_{21}=a$, and outputs $(1,0)^T$ and $(0,1)^T$. Both have leaf weight one, their order-two weights differ by $a$, and every weight vector of order at least three vanishes: a root with two or more children contributes either $a^2=0$ or a zero factor; a unary root over a nonleaf contributes zero by the first zero row. This also works over the factorial-admissible rational algebra $\mathbb Q[\epsilon]/(\epsilon^2)$.

## Finite test and implications

For a specific tree it is enough to compare $m$ consecutive rooted powers, starting at any positive exponent. With the same matrix and arbitrary outputs we can take $m\le s$; for different matrices $m\le s+s'$. This is independent of a bound on the order of the original tree.

Consequently, in the fixed-stage output correction problem over a domain, changing a weight of order two or higher necessarily changes weights at arbitrarily high orders. The correction at an explicit zero row, in contrast, changes only the leaf weight, as shown by the zero-row invariance theorem. The effect is exact, not merely an asymptotic statement about truncation error.

Equivalently, over a field the span of all weight vectors of order at least $N$ equals the span of the nonleaf weight vectors, for every $N\ge2$. One can see this by the same recurrence applied to arbitrary annihilating linear functionals, using finite-dimensional duality. By the canonical realization theorem this is an ideal of the reachable stage algebra: multiplication by any tree vector corresponds to rooted sum. Its missing classes consist precisely of the stages where all nonleaf weights vanish. If such a class exists, all its stages have the same tree profile, so its codimension in the reachable stage algebra is one; otherwise it is the whole reachable algebra. The conclusion does not assume all clocks distinct: a zero clock need not mean every nonleaf weight vanishes.

## Formal status

The domain argument for a common finite matrix uses the shared polynomial moment recurrence; see the Lean module `TreeTailRigidity` (checked on Lean 4.34.1, 4.36.0 and 4.37.1). The subsequent module `ReducedTreeTailRigidity` formalizes comparison of different stage matrices, the finite rooted-power block test, reduction to prime quotients, and the converse characterization of reduced rings. The converse uses the still simpler one-stage counterexample $A=(a)$, with $a^2=0$ and $a\ne0$, and output weights one and zero. Its nonleaf weights are $a^{|t|-1}$ and zero respectively. Seven new entries passed the Lean 4.36.0 axiom audit; the other two toolchains are pending restoration. The ideal interpretation remains a written argument.

## Sharpness of the finite moment count

The bound of $m$ consecutive powers cannot generally be replaced by $m-1$, even over the rationals. Take distinct nonzero rational numbers $x_1,\ldots,x_m$ and let

$$P(X)\coloneqq\prod_{i=1}^m(X-x_i),\qquad w_i\coloneqq\frac{1}{x_i^2P'(x_i)}.$$

Then $M_2,\ldots,M_m$ all vanish: each is the coefficient of degree $m-1$ in the Lagrange interpolation of the polynomial $X^{k-2}$, of degree at most $m-2$. On the other hand, evaluating the partial fraction decomposition of $1/P(X)$ at zero gives

$$M_1=\sum_i\frac{1}{x_iP'(x_i)}=-\frac{1}{P(0)}\ne0.$$

Equivalently, the Lagrange basis polynomials sum to one, and evaluation at zero gives this same formula without rational-function notation.

Realize these nodes as the order-two weight vector of the diagonal tableau $A=\operatorname{diag}(x_1,\ldots,x_m)$ with output difference $\mathbf w$. The $m-1$ consecutive rooted powers of the order-two tree beginning at exponent two have zero output difference but the original tree does not. For an explicit example add one zero row and put each $x_i$ in the first column of row $i+1$, with zero output difference at the origin. The same moments occur. Thus the correct count is the number of nonzero distinct sampled coordinates, not the number of stages if some coordinates are known to coincide or vanish.

This sharpness example is a written argument, with exact replays in `check_tail_moment_sharpness.py`.
