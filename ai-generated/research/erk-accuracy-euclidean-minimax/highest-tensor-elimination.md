# Exact elimination of the highest two derivative tensors

The Euclidean minimax (2) of the main document can be computed
in a smaller dimension and with two fewer derivative tensors.
These reductions are exact for the unit derivative class.

## Reduction to unit vector-field value and fewer dimensions

There is no loss in requiring $\|f(0)\|_2=1$. Indeed, write
$f(0)=\rho\mathbf e$ with $\|\mathbf e\|_2=1$ and
$0<\rho\le1$. Replace the value by $\mathbf e$ and
the derivative of order $k\ge1$ by $\rho^{k-1}D^kf(0)$.
These are still admissible derivative tensors. A tree with
$L$ leaves satisfies $\sum_{\text{nonleaves }v}(\operatorname{arity}(v)-1)=L-1$.
Hence every elementary differential is multiplied by
$\rho^{-L}\rho^{L-1}=1/\rho$. If the original value is zero,
all elementary differentials are zero. Maximizing can therefore
be restricted to unit value.

Let $T_j$ be the number of rooted trees of grade $j$.
The dimension bound in Section 3 of the main document improves to

$$
  1+\sum_{j<n}T_j. \tag{1}
$$

To prove this, choose any unit vector $\mathbf z$ for which the
inner product with the principal error vector equals its norm
(if that vector is zero, choose any unit vector).
Let $W$ be the span of $\mathbf z$ and all elementary
differentials of grades below $n$. Restrict every derivative
tensor to inputs in $W$, projecting all outputs orthogonally
onto $W$. The norms cannot increase. Every lower-grade
elementary differential is unchanged by induction on grade,
and every grade-$n$ elementary differential is projected
orthogonally. Its inner product with $\mathbf z$ is unchanged,
so the norm of the principal combination is unchanged too.
The same argument only needs the proper subtrees of the
grade-$n$ trees whose coefficients are nonzero. With (1),
compactness establishes attainment exactly as in Section 3.
At grade five the dimension bound decreases from 17 to 9.

## Symmetric multilinear slice extension

**Lemma.** Let $\mathbf e$ be a unit vector in a real Hilbert
space, and let $K$ be any linear contraction into a Hilbert
space. For every $k\ge1$ there exists a symmetric $k$-linear
contraction $S$ satisfying
$S(\mathbf e,\ldots,\mathbf e,\mathbf x)=K\mathbf x$.

To construct $S$, write vectors as
$\mathbf x=a\mathbf e+\mathbf u$, $\mathbf y=b\mathbf e+\mathbf v$,
where $\mathbf u,\mathbf v\perp\mathbf e$. Define

$$
 \mathbf x\star\mathbf y\coloneqq
 (ab-\langle\mathbf u,\mathbf v\rangle)\mathbf e
 +a\mathbf v+b\mathbf u. \tag{2}
$$

This commutative bilinear product has identity $\mathbf e$, and

$$
 \begin{aligned}
 \|\mathbf x\star\mathbf y\|^2
 &=a^2b^2+a^2\|\mathbf v\|^2+b^2\|\mathbf u\|^2
   +\langle\mathbf u,\mathbf v\rangle^2\\
 &\le\|\mathbf x\|^2\|\mathbf y\|^2.
 \end{aligned}
$$

Average the left-associated $k$-fold product over all permutations
of its inputs (the one-fold product is the identity).
The resulting map is symmetric, multilinear and contractive.
With $k-1$ arguments equal to $\mathbf e$ it returns the remaining
argument. Composing with $K$ gives the required tensor.
Conversely, every such slice of a symmetric multilinear
contraction is a linear contraction. $\square$

## Exact rank-two reduction

Fix a grade $n\ge4$. There is only one grade-$n$ tree
involving $D^{n-1}f$: the star. Write its conventional
coefficient as $d$. With the value $\mathbf f=f(0)$
of unit norm, its signed contribution to the inner product
with a unit output vector $\mathbf z$ can be maximized
independently of the other derivatives, giving exactly $|d|$.

The derivative of order $n-2$ occurs only in two grade-$n$
trees:

- the extension of the star of grade $n-1$;
- the root with $n-3$ leaf children and one two-vertex chain
  child.

Write their conventional coefficients as $a,b$ respectively,
and put $J=Df(0)$. For a fixed lower-order jet and output
vector $\mathbf z$, their contribution to the inner product is

$$
 a\langle J^*\mathbf z,K\mathbf f\rangle
 +b\langle\mathbf z,KJ\mathbf f\rangle,
 \qquad
 K\mathbf x\coloneqq
 D^{n-2}f(0)(\mathbf f,\ldots,\mathbf f,\mathbf x).
 \tag{3}
$$

Here the tensor has $n-3$ copies of $\mathbf f$ as fixed
arguments. By the lemma, $K$ may be optimized over all linear
contractions, exactly and independently of the lower-order
derivatives. Set $\mathbf w=J^*\mathbf z$, $\mathbf v=J\mathbf f$.
Spectral/nuclear norm duality gives the maximum of (3):

$$
 \begin{aligned}
 &\|a\mathbf w\mathbf f^T+b\mathbf z\mathbf v^T\|_*\\
 &\quad=
 \big[a^2\|\mathbf w\|^2+b^2\|\mathbf v\|^2
       +2ab\langle\mathbf w,\mathbf z\rangle
            \langle\mathbf f,\mathbf v\rangle\\
 &\qquad\quad+2|ab|
 \sqrt{(\|\mathbf w\|^2-\langle\mathbf w,\mathbf z\rangle^2)
       (\|\mathbf v\|^2-\langle\mathbf f,\mathbf v\rangle^2)}
 \big]^{1/2}.
 \tag{4}
 \end{aligned}
$$

For completeness, an orthogonal singular-vector matching
contraction maximizes the trace pairing, giving the sum of
singular values. The operator in (4) has rank at most two.
The sum of the squared singular values is the Frobenius
norm squared (the first three terms). Their product is the
absolute determinant on the two input and output planes,
or $|ab|$ times the product of the areas of the corresponding
vector pairs (the square root in (4)). The formula remains
valid when either pair is linearly dependent.

Remove these three trees from the principal error vector.
The exact Euclidean minimax equals $|d|$ plus the maximum of
the inner product of the remaining error terms with $\mathbf z$,
plus (4), over unit $\mathbf f,\mathbf z$ and derivative
contractions through order $n-3$. The higher derivatives
optimized above are realizable independently as Taylor
coefficients of a polynomial vector field. Thus this is an
exact elimination, not a relaxation or a change of norm.

For grade four only $J$ remains. On the Euclidean plane,
choose $\mathbf f=\mathbf e_1$, let $J$ exchange the two
orthonormal basis vectors, and choose
$\mathbf z=\pm\mathbf e_2$ to align with the chain
coefficient. Then the chain contributes its absolute value
and both pairs in (4) are orthonormal, so (4) equals
$|a|+|b|$. This immediately recovers unrestricted L1
saturation at grade four. At grade five, only $J$ and the
symmetric bilinear derivative $D^2f(0)$ remain as optimized
derivative tensors. The strict grade-five saturation
conditions in the
[stump-Gram packet](../erk-accuracy-stump-gram-relaxation/grade5-saturation.md)
still apply.

The reductions are mathematical, with no Lean-formalization,
claim of high-order computational tractability, or new
empirical ranking result.
