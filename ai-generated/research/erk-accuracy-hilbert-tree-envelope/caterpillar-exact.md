# Exact Euclidean minimax on caterpillar trees

There is a large, signed subspace of principal coefficients on which
the stump-Gram relaxation is exact, not merely an upper bound.
Moreover its value on the caterpillar projection of any coefficient
vector is a lower bound for the **full** Euclidean minimax.

Here caterpillar means that every vertex has at most one nonleaf
child, including the bushy, tall and palm special cases. These are
precisely the rooted trees relevant to time-dependent affine linear
ODE order conditions, before separating the exclusive subclasses.
We work with the unit pointwise Euclidean derivative bounds defining
[the minimax norm](../erk-accuracy-euclidean-minimax).

## 1. A finite semidefinite program

Every nontrivial caterpillar is uniquely specified by a nonempty
word of positive integers: the successive numbers of children along
its nonleaf spine, from root to terminal internal vertex. The leaf
is the empty word. Write \(C_r\) for words of total weight \(r-1\)
(the caterpillar trees of order \(r\)); thus
\(|C_1|=1\) and \(|C_r|=2^{r-2}\) for \(r\ge2\).
Prepending \(k\) increases the order by \(k\). Let \(P_{k,r}\)
be the corresponding inclusion matrix from \(C_r\) to \(C_{r+k}\).

For a conventional grade-\(n\) coefficient vector restricted to
caterpillars, denoted \(\mathbf e_C\), define

\[
 \begin{aligned}
 M_n(\mathbf e_C)^2\coloneqq\max_G\quad&
 \mathbf e_C^T G_n\mathbf e_C,\\
 \text{subject to}\quad&
 G_r\succeq0\quad(1\le r\le n),\\
 &G_1=(1),\\
 &G_r-P_{k,r}^TG_{r+k}P_{k,r}\succeq0
 \quad(k\ge1,\ r+k\le n).
 \end{aligned} \tag{1}
\]

No extra unit-diagonal upper bounds are necessary: iteration
from the empty word implies them for every word. The feasible set
is compact. All matrices and selection maps depend only on tree
combinatorics, not on particular ODEs or fitted weights.

**Theorem.** For every full grade-\(n\) coefficient vector,
\(M_n(\mathbf e_C)\le\mathcal E_n(\mathbf e)\).
If all noncaterpillar coefficients vanish, equality holds.

## 2. Proof of the upper bound on the caterpillar subspace

Without loss of generality the field value \(\mathbf f=f(0)\)
has unit norm, by the
[unit-value reduction](../erk-accuracy-euclidean-minimax/highest-tensor-elimination.md).
For each \(k\ge1\), the linear operator

\[
 K_k\mathbf v\coloneqq D^kf(0)
 (\underbrace{\mathbf f,\ldots,\mathbf f}_{k-1},\mathbf v)
 \tag{2}
\]

is a contraction. A caterpillar word \(w=(k_1,\ldots,k_l)\)
has elementary differential \(K_{k_1}\cdots K_{k_l}\mathbf f\).
In particular the star at grade \(k+1\) is \(K_k\mathbf f\).

The grade-wise Gram matrices of these vectors satisfy (1).
The objective is exactly the squared norm of the sum of the
caterpillar contributions. This proves the upper bound when the
other coefficients vanish.

## 3. Realization of every feasible Gram family

For each order \(r\), realize \(G_r\) as the Gram matrix of vectors
\(\mathbf v_w\) in a finite-dimensional Euclidean space \(V_r\).
Choose these spaces mutually orthogonal, and put
\(\mathbf f=\mathbf v_{\varnothing}\), a unit vector in \(V_1\).
For each \(k\), define \(K_k\) on the span of the vectors in \(V_r\)
by sending \(\mathbf v_w\) to \(\mathbf v_{kw}\) when \(r+k\le n\),
and to zero otherwise. The last constraint of (1) says exactly
that this is well-defined and contractive: if a linear combination
of inputs is zero then the corresponding output has norm zero, and
all other combinations have output norm at most input norm.
Distinct orders have orthogonal output spaces, so the direct
sum \(K_k\) is a contraction.

To realize all of these independent operators as derivatives of
one field, use the symmetric multilinear slice extension in
[highest-tensor-elimination.md](../erk-accuracy-euclidean-minimax/highest-tensor-elimination.md).
For completeness, write vectors as
\(a\mathbf f+\mathbf u\), with \(\mathbf u\perp\mathbf f\),
and define their commutative contractive product by

\[
 (a\mathbf f+\mathbf u)\star(b\mathbf f+\mathbf v)
 \coloneqq (ab-\langle\mathbf u,\mathbf v\rangle)\mathbf f
             +a\mathbf v+b\mathbf u.
 \tag{3}
\]

The norm bound follows by squaring and applying Cauchy–Schwarz.
Let \(S_k\) be the average over permutations of the left-associated
\(k\)-fold product (with \(S_1\) the identity). It is a symmetric
multilinear contraction; \(\mathbf f\) is an identity for the
product. Set \(D^kf(0)=K_k S_k\). These tensors and the constant
value are simultaneously realized by a polynomial field.
Each caterpillar elementary differential is then exactly
\(\mathbf v_w\), by induction. Thus every feasible objective in
(1) is realizable.

## 4. Noncaterpillar coefficients cannot spoil the witness

The same construction proves the lower bound even in the presence
of noncaterpillar coefficients. Use the grade filtration
(W_j=\bigoplus_{1\le r\le j}V_r); take \(W_j=W_n\) for \(j>n\).
Each product (3) of vectors from \(W_i,W_j\) lies in
\(W_{\max(i,j)}\): the product is a linear combination of the two
vectors and \(\mathbf f\). The averaged product \(S_k\) therefore
has the same maximum-grade bound over its inputs.
The map \(K_k\) increases grade by exactly \(k\) wherever nonzero.

For a parent tree with \(k\) children of orders \(r_1,\ldots,r_k\),
the grade of its elementary differential is at most
\(k+\max_i r_i\le1+\sum_i r_i\), the order of the parent.
Equality in this numerical bound is possible only if at most one
child is nonleaf. Inductively, if a child is a noncaterpillar
its differential is confined to grades strictly below its order.
If that child is the unique nonleaf, the maximum input grade is
then also strictly below its order (noncaterpillar trees have
order at least five). If the parent has two or more nonleaf
children, the numerical bound is already strict.
Consequently every noncaterpillar grade-\(n\) differential lies
in \(W_{n-1}\), orthogonal to the caterpillar grade-\(n\) sum.
Projecting the full error onto \(V_n\) recovers exactly the SDP
objective's norm. Maximizing proves the theorem. \(\square\)

## Consequences and scope

This single family of constraints is an exact semidefinite
characterization of the signed minimax norm for *all* caterpillar
profiles and all orders; for the full rooted-tree problem it gives
a rigorous lower bound complementary to the existing full
stump-Gram upper relaxation and the Hilbert lower bound.
It is not a proof that the full relaxation is exact. The
exponential SDP size is not a claim of practical tractability at
high orders. No empirical advantage or Lean verification is
claimed.
