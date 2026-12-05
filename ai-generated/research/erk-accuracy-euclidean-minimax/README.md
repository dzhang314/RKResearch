# The sharp Euclidean principal-error norm depends on signs

## Results

The conventional principal $\ell^1$ coefficient norm is a sharp
minimax error constant for the derivative-bounded class allowing all
finite-dimensional normed spaces. It is **not** the sharp minimax
constant when the state norm is Euclidean, even if the dimension
is unrestricted.

We give two exact rational order-four explicit tableaux on one
common 17-stage matrix. Their entire stability polynomials and
absolute values of every principal elementary-weight defect coincide.
Nevertheless their sharp Euclidean principal-error constants are
different: $4$ and $2\sqrt2$. This separation extends to every
ordinary order at least four. In particular, no unsigned norm of
the principal defect vector determines the exact Euclidean
minimax error constant.

The proof also gives:

- a sharp formula for a four-dimensional subspace of signed
  grade-five coefficients;
- a finite-dimensional, algebraic characterization of the unrestricted
  Euclidean minimax problem at any fixed order;
- a general construction realizing arbitrary elementary weights
  through grade $n$ on one explicit matrix of depth at most $n$
  with exactly as many stages as there are rooted trees through
  that grade.

These are exact principal-term results, not finite-step guarantees
or evidence of ordinary stage-minimum improvements.

## 1. A sharp separation in Euclidean spaces

Fix a grade $n$, and write the conventional principal residuals as

$$
 e_t\coloneqq \frac{\mathbf b^T\!\boldsymbol\Phi_t(A)-1/t!}{\sigma(t)},
 \qquad |t|=n.
 \tag{1}
$$

Consider the Euclidean derivative class in which the induced
multilinear operator norms of $f(0),Df(0),\ldots,D^{n-1}f(0)$
are at most 1. The dimension can be any finite positive integer.
Its principal-error norm is

$$
 \mathcal E_n(\mathbf e)\coloneqq
 \sup_f\Big\|\sum_{|t|=n}e_t F_t(0)\Big\|_2.
 \tag{2}
$$

The same quantity, times a common scale $F^n/L^{n-1}$, gives the
natural derivative bounds $F/L^k$: replace the vector field by
$F f(x/L)$. The dimensionless bound in (2) suffices.

We first prove a sharp formula at $n=5$. Use the two order-three
trees

$$
 t\coloneqq [[\bullet]],\qquad
 u\coloneqq[\bullet,\bullet],
 \tag{3}
$$

where brackets denote attaching the listed children to a new root.
Take the conventional coefficient vector to vanish except on the
four order-five trees

$$
 [[t]],\qquad [[u]],\qquad [t,\bullet],\qquad [u,\bullet],
 \tag{4}
$$

with coefficients $\alpha,\beta,\gamma,\delta$, respectively.

**Theorem.** For this coefficient vector, the sharp Euclidean
principal-error constant is

$$
 \max_{-1\le\rho\le1}
 \left(
 \sqrt{\alpha^2+\beta^2+2\alpha\beta\rho}
 +\sqrt{\gamma^2+\delta^2+2\gamma\delta\rho}
 \right).
 \tag{5}
$$

**Proof of the upper bound.** Write $J=Df(0)$ and $B=D^2f(0)$,
and set

$$
 \mathbf x\coloneqq J^2 f(0),\qquad
 \mathbf y\coloneqq B(f(0),f(0)).
 \tag{6}
$$

Both vectors have norm at most 1. The four elementary differentials
in (4) give the principal vector

$$
 J^2(\alpha\mathbf x+\beta\mathbf y)
 +B(\gamma\mathbf x+\delta\mathbf y,f(0)).
 \tag{7}
$$

The operator norms imply that (7) has norm at most
$\|\alpha\mathbf x+\beta\mathbf y\|_2+
\|\gamma\mathbf x+\delta\mathbf y\|_2$.
Set $\rho=\langle\mathbf x,\mathbf y\rangle$.
Since both squared norms of the inputs are at most 1, expanding
the squared norms of these linear combinations gives the right
hand side of (5) as an upper bound.

**Attainment.** Fix any $\rho\in[-1,1]$. In $\mathbb R^6$ with
standard orthonormal basis $\mathbf e_0,\ldots,\mathbf e_5$,
take

$$
 \mathbf f_0=\mathbf e_0,\qquad
 \mathbf x=\mathbf e_2,\qquad
 \mathbf y=\rho\mathbf e_2+\sqrt{1-\rho^2}\,\mathbf e_3.
$$

Let $\mathbf v_1,\mathbf v_2$ be the normalized vectors
$\alpha\mathbf x+\beta\mathbf y$ and
$\gamma\mathbf x+\delta\mathbf y$, respectively. If either
combination is zero, choose an arbitrary unit vector in
$\operatorname{span}\{\mathbf e_2,\mathbf e_3\}$ for that one.

Choose $J$ to map the orthonormal list
$(\mathbf e_0,\mathbf e_1,\mathbf v_1,\mathbf e_4)$ to
$(\mathbf e_1,\mathbf x,\mathbf e_4,\mathbf e_5)$, and to vanish
on the orthogonal complement of its input list. This is a partial
isometry of norm 1. In particular $J^2\mathbf f_0=\mathbf x$,
and $J^2\mathbf v_1=\mathbf e_5$.

Define the symmetric bilinear map $B$ to be complex
multiplication on the orthonormal input plane
$(\mathbf f_0,\mathbf v_2)$, followed by the isometry from the
real and imaginary coordinates to
$(\mathbf y,\mathbf e_5)$. Explicitly, for arbitrary inputs
$\mathbf a,\mathbf c$, if

$$
 a_0=\langle\mathbf a,\mathbf f_0\rangle,\quad
 a_1=\langle\mathbf a,\mathbf v_2\rangle,\quad
 c_0=\langle\mathbf c,\mathbf f_0\rangle,\quad
 c_1=\langle\mathbf c,\mathbf v_2\rangle,
$$

then

$$
 B(\mathbf a,\mathbf c)
 =(a_0c_0-a_1c_1)\mathbf y+
 (a_0c_1+a_1c_0)\mathbf e_5.
 \tag{8}
$$

Its induced Euclidean norm is 1: the squared output norm equals
$(a_0^2+a_1^2)(c_0^2+c_1^2)$, at most
$\|\mathbf a\|_2^2\|\mathbf c\|_2^2$.
Also $B(\mathbf f_0,\mathbf f_0)=\mathbf y$ and
$B(\mathbf v_2,\mathbf f_0)=\mathbf e_5$.

These jets are the actual derivatives at zero of the quadratic
polynomial vector field

$$
 f(\mathbf z)=\mathbf f_0+J\mathbf z+
 \tfrac12 B(\mathbf z,\mathbf z).
 \tag{9}
$$

All higher derivatives vanish. Substituting into (7), both
summands are nonnegative multiples of $\mathbf e_5$, of norms
$\|\alpha\mathbf x+\beta\mathbf y\|_2$ and
$\|\gamma\mathbf x+\delta\mathbf y\|_2$. Thus every value of the
objective in (5) is attained, including its maximum. $\square$

### Two opposite-sign profiles

Compare the coefficients $(1,1,1,1)$ and $(1,1,1,-1)$.
Formula (5) gives respectively

$$
 \mathcal E_5(\mathbf e_+)=4,\qquad
 \mathcal E_5(\mathbf e_-)=2\sqrt2.
 \tag{10}
$$

For the second, this also follows immediately from the
parallelogram law:

$$
 \|\mathbf x+\mathbf y\|_2+\|\mathbf x-\mathbf y\|_2
 \le 2\sqrt{\|\mathbf x\|_2^2+\|\mathbf y\|_2^2}\le2\sqrt2.
$$

For clarity, an explicit six-dimensional norm-attaining
choice for the mixed signs is

$$
\begin{aligned}
 J\mathbf z
 &=z_0\mathbf e_1+z_1\mathbf e_2
   +\frac{z_2+z_3}{\sqrt2}\mathbf e_4+z_4\mathbf e_5,\\
 B(\mathbf z,\mathbf w)
 &=\left(z_0w_0-\frac{(z_2-z_3)(w_2-w_3)}2\right)\mathbf e_3\\
 &\quad+\frac{z_0(w_2-w_3)+w_0(z_2-z_3)}{\sqrt2}\mathbf e_5 .
\end{aligned}
\tag{11}
$$

With $\mathbf f_0=\mathbf e_0$, this has
$\mathbf x=\mathbf e_2,\mathbf y=\mathbf e_3$, and each
summand in (7) is $\sqrt2\,\mathbf e_5$.
The all-positive profile attains 4 even on the scalar polynomial
$f(z)=1+z+z^2/2$ at zero. Both profiles' conventional
$\ell^1$ norm is exactly 4.

The earlier [arbitrary normed-space minimax theorem](../erk-accuracy-scorecard-synthesis/principal-error-minimax.md)
does not contradict (10): that theorem permits the state
$\ell^1$ norm. Euclidean geometry places additional
restrictions on the possible elementary differential directions.

## 2. Realizing the coefficient profiles by actual RK tableaux

The above proof so far concerns signed coefficient vectors.
The following construction supplies exact Runge–Kutta methods
realizing them, with a common stage matrix and stability polynomial.

**Lemma (layered elementary-weight surjectivity).** Let $N_n$ be
the number of rooted trees of orders at most $n$.
Over any infinite field there exists a strictly lower-triangular
$N_n\times N_n$ matrix $A$, with $A^n=0$, such that the
vectors $\boldsymbol\Phi_t(A)$, for $|t|\le n$, form a basis.
Consequently an arbitrary prescribed list of elementary weights
through grade $n$ is realized by a choice of $\mathbf b$ on
this fixed $A$.

**Proof.** At $n=1$, use the zero one-stage matrix; the sole
weight vector is 1.

Suppose the result holds at grade $m$, and let $V_m$ be the
invertible matrix whose columns are those weight vectors.
Append new stages whose rows depend only on the old $N_m$
stages. Each such row $\mathbf a^T$ can prescribe arbitrary
coordinates

$$
 x_v=\mathbf a^T\!\boldsymbol\Phi_v(A_m),
 \qquad |v|\le m,
$$

because $V_m$ is invertible. For a tree
$w=[v_1,\ldots,v_k]$ of order at most $m+1$, the new
stage's weight component is $\prod_{j=1}^k x_{v_j}$.
Distinct rooted trees give distinct monomials, including the
constant monomial for the leaf.

The evaluation rows of these monomials span the full
$N_{m+1}$-dimensional row space: otherwise a nontrivial linear
combination of distinct monomials would vanish at every point of
the infinite field. The old $N_m$ rows remain independent,
because their restriction to the old tree columns is invertible.
Append exactly $N_{m+1}-N_m$ evaluation rows extending this set
to a basis. The enlarged stage matrix has block form

$$
 A_{m+1}=\begin{pmatrix}A_m&0\\D&0\end{pmatrix},
$$

so $A_{m+1}^{m+1}=0$. This completes the induction. Finally,
the linear system $V_n^T\mathbf b=\mathbf w$ realizes every
prescribed weight vector $\mathbf w$. $\square$

For a deterministic rational implementation one may restrict the
evaluation points to the weighted lower set of child multiplicity
vectors: an integer vector $\nu\ge0$ with
$\sum_{|v|\le m}|v|\nu_v\le m$.
The products $\prod_v\binom{x_v}{\nu_v}$ form a triangular
basis change from the corresponding monomials. Their evaluations
on this lower set vanish unless the exponent vector is
componentwise at most the evaluation vector, and the diagonal
is 1 (order by total weighted degree). Thus these finitely many
rational evaluation points already span. The verifier uses this
deterministic construction rather than a random rank search.

### Exact common 17-stage matrix and two outputs

Set the weights of all trees through order four equal to
$1/t!$; at order five set the weights to

$$
 1/t!+\sigma(t)e_t,
$$

using the two sign profiles of (10), with zero coefficients
on every other order-five tree. The lemma gives a common
17-stage explicit matrix. In the generated rational certificate,
the successive stage counts are $1,2,4,8,17$, and the
determinants of the stage evaluation matrices are

$$
 1,\quad 1,\quad 2,\quad -12,\quad -2304.
$$

The matrix has only 39 nonzero entries, and $A^5=0$.
All tableau entries and the two output vectors are exact
rationals in `tableaux.json`. Independent direct rooted-tree
recursion checks all 17 elementary weights for each output,
including all eight order-four conditions, and verifies the
principal sign patterns and nilpotence.

The chain at order five is the first tree in (4), with
coefficient $+1$ in both profiles. The common full stability
polynomial is therefore exactly

$$
 R(z)=1+z+\frac{z^2}{2}+\frac{z^3}{6}
 +\frac{z^4}{24}+\frac{121}{120}z^5.
 \tag{12}
$$

All higher coefficients vanish. The absolute conventional,
raw, and factorial-relative defects are identical tree by
tree; the two tableaux therefore agree in every unsigned
residual norm, not only the nine basic norms. The exact sharp
Euclidean squared error constants are respectively 16 and 8.
The auxiliary verifier evaluates the actual elementary
differentials of (11) in $\mathbb Q(\sqrt2)$ and independently
recovers them.

This is a designed mathematical separation, not a claim that
these large-stage examples are efficient or desirable methods.

### Extension to every order $p\ge4$

Put $n=p+1$. Extend each of the four trees in (4) by
$n-5$ unary roots, keeping its coefficient unchanged and other
grade-$n$ conventional coefficients zero. The principal vector
is $J^{n-5}$ applied to (7), so the upper bounds in (10) are
unchanged. In the mixed-sign construction, extend $J$ by
the orthonormal shifts $\mathbf e_5\mapsto\mathbf e_6
\mapsto\cdots\mapsto\mathbf e_n$; it remains a contraction.
The same bounds are attained. The all-positive scalar
construction still attains 4.

The lemma realizes the profiles on one $N_n$-stage tableau
with nilpotent degree at most $n$, all lower order conditions
satisfied, and the same chain coefficients. Thus at every
$p\ge4$ there exist two rational explicit order-$p$ tableaux
with identical unsigned principal residuals and identical full
stability polynomial but different sharp Euclidean minimax
principal error constants. The grade-six replay also verifies
this on an explicit 37-stage order-five pair.

## 3. General finite-dimensional Euclidean minimax problem

The supremum in (2) has a finite-dimensional realization at
any fixed grade, even when the optimal dimension is not known.

**Proposition.** For fixed grade $n$ and finite derivative
bounds $m_0,\ldots,m_{n-1}$, every attainable principal vector
norm is attainable in Euclidean dimension at most $N_n$.
The supremum over all dimensions is a maximum. If the bounds
and principal coefficients are algebraic real numbers, its
squared value is algebraic.

**Proof.** Given any admissible jet at a point of a Euclidean
space, let $S$ be the span of its elementary differential
vectors $F_t$ through order $n$. Its dimension is at most
$N_n$. Restrict the inputs of each derivative tensor to $S$,
and orthogonally project its output onto $S$.
Induced operator norms cannot increase. The new finite
collection of symmetric tensors is realized as the Taylor
jet at zero of a polynomial vector field on $S$.
The elementary differential recursion preserves each
$F_t$ through order $n$ exactly: the children are already in
$S$, and the original output is in $S$. The principal
vector and norm are therefore preserved. If needed, embed $S$
isometrically in $\mathbb R^{N_n}$ and extend the derivative
tensors by orthogonal input projection.

On this fixed dimension, the allowed jet tensors form a
closed bounded set of coefficients: every matrix or tensor
coordinate is bounded by its induced norm bound, and the
norm inequality is closed. This finite-dimensional set is
compact. The principal squared norm is a continuous
polynomial in the jet entries, so it attains a maximum.

The operator norm conditions are polynomial inequalities
with universal quantification over the input vectors
($\|T_k(v_1,\ldots,v_k)\|_2^2\le m_k^2\prod_i\|v_i\|_2^2$).
Symmetry imposes linear equations; the objective is
polynomial. For algebraic coefficients and bounds, real
closed field quantifier elimination yields a semialgebraic set
of attainable objective values over the algebraic numbers.
Its maximal value is algebraic. $\square$

For unit derivative bounds this minimax functional is a norm
of the signed coefficient vector: homogeneity and triangle
inequality follow from the supremum of norms. For positive
definiteness, take a separate orthonormal coordinate for every
tree through grade $n$, and define symmetric derivative
tensors on basis tuples to output the corresponding parent
tree coordinate (or zero if its order exceeds $n$).
Their Euclidean operator norms are finite; rescale each by a
positive sufficient factor to make its bound one. The resulting
elementary differentials are nonzero multiples of distinct
coordinates, so a nonzero signed coefficient vector has a
nonzero output. This proves positive definiteness.

Thus the exact Euclidean minimax norm is well-defined without
fitting a workload distribution. It is not a norm of just
the **absolute values** of the coefficients, as (10) shows.
The finite-dimensional characterization does not imply a
computationally cheap closed form at high order, and it does
not give a bound for a finite step or a practical universal
method ranking. The ambient state norm and derivative class
are part of its definition.

## Reproduction

Only Python's standard library is needed.

`realize.py` generates the exact rational layered tableau
and both outputs. `verify.py` independently checks the
elementary weights, the full stability polynomials and
nilpotence. `hilbert_check.py` independently substitutes
the explicit six-dimensional polynomial jet and uses exact
quadratic-field arithmetic to check the signed principal
vector and partial-isometry/complex-product identities.

Run `bash reproduce.sh` to regenerate the grade-five and
grade-six witnesses in a temporary directory and check the
expected hashes. Only the compact grade-five tableau is
distributed; the grade-six output is reproducible and not
copied into the repository. Use `sha256sum -c SHA256SUMS`
to check the distributed files. No numerical IVP solves,
new empirical application counts or Lean theorem claims
are included.
