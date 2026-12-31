# Exact Euclidean principal errors without full rooted-tree enumeration

The unscaled and conventional principal error norms can be computed
exactly using substantially fewer trees than their definitions suggest.
The following is a multiset generating-function reduction, not an
approximation by sampling. It applies to any tableau, explicit or
implicit, and computes all grades through a prescribed order \(N\).
It does not compute the maximum or absolute-sum norm, or recover the
signed error profile.

## Statement and reduction

For a rooted tree \(t\), let \(n=|t|\), \(t!\) be its factorial and
\(\sigma(t)\) its symmetry. Write \(s\) for the number of stages.
Use one of the two following augmented vectors, according to the
normalization of interest:
\[
\mathbf v_t\coloneqq
\begin{cases}
(t!\,\boldsymbol\Phi_t(A),1)^{\mathsf T}
 &\text{unscaled},\\
(\boldsymbol\Phi_t(A)/\sigma(t),1/(t!\sigma(t)))^{\mathsf T}
 &\text{conventional}.
\end{cases}
\tag{1}
\]
Here the displayed pairs mean concatenation of the stage vector
and the scalar exact-flow coefficient. In both cases put
\(B=\operatorname{diag}(A,1)\), and
\(\mathbf w=(\mathbf b,-1)^{\mathsf T}\).
The desired squared grade-\(n\) norm is exactly
\[
\mathbf w^{\mathsf T}G_n\mathbf w,\qquad
G_n\coloneqq\sum_{|t|=n}\mathbf v_t\mathbf v_t^{\mathsf T}.
\tag{2}
\]
No cancellation-prone subtraction of large floating-point
aggregates is required when the coefficients are exact.

The main observation is that a tree consists of a root and a
multiset of branches. If a branch \(u\) appears \(r_u\) times,
the stage-vector recursion, tree factorial and symmetry give
\[
\mathbf v_t=D_n\prod_u^{\odot}(B\mathbf v_u)^{\odot r_u}
\times
\begin{cases}1&\text{unscaled},\\
\prod_u(r_u!)^{-1}&\text{conventional}.
\end{cases}
\tag{3}
\]
Here \(D_n=\operatorname{diag}(nI_s,1)\) in the unscaled
case and \(D_n=\operatorname{diag}(I_s,1/n)\) in the conventional
case. The superscript denotes entrywise multiplication/powers.
The empty multiset gives the all-ones vector.

Fix a pair of coordinates \(i,j\) and let
\(q_u=(B\mathbf v_u)_i(B\mathbf v_u)_j\).
Define the formal power series
\[
F(z)\coloneqq\prod_u H(q_u z^{|u|}),\qquad
H(x)\coloneqq\begin{cases}
(1-x)^{-1}&\text{unscaled},\\
\sum_{r\ge0}x^r/(r!)^2&\text{conventional}.
\end{cases}
\tag{4}
\]
Each coefficient is a finite sum over forests with the multiplicity
weight in (3) squared. If \(F_m=[z^m]F(z)\), then
\((G_n)_{ij}=(D_n)_{ii}(D_n)_{jj}F_{n-1}\). In particular,
all entries of \(G_1\) equal 1.

Compute the scalar coefficients
\(\lambda_k=[x^k]xH'(x)/H(x)\), so \(\lambda_1=1\).
The logarithmic derivative of (4) gives
\[
 mF_m=\sum_{\ell=1}^m F_{m-\ell}L_\ell,\qquad
 L_\ell=\sum_{d\mid\ell}d\lambda_{\ell/d}
                 \sum_{|u|=d}q_u^{\ell/d}.
\tag{5}
\]
In particular the entire contribution of the divisor \(d=\ell\)
is \(\ell(BG_\ell B^{\mathsf T})_{ij}\).
All remaining divisors satisfy \(d\le\ell/2\).
To compute \(G_N\) we need only \(L_1,\ldots,L_{N-1}\);
hence explicit branch enumeration is needed only through
\(\lfloor(N-1)/2\rfloor\).

Precompute those repeated-branch contributions to \(L_\ell\)
by streaming the small trees. Then process \(n=1,\ldots,N\)
in sequence: obtain \(G_n\) from the already calculated forest
coefficient, add \(nBG_nB^{\mathsf T}\) to the precomputed
contribution for \(L_n\), and advance (5). These operations apply
to the matrices entrywise except for the ordinary product
\(BG_nB^{\mathsf T}\). No circular dependence occurs. Equations
(1)–(5) prove the exact identity over any characteristic-zero
field; over the reals the nonnegative square root gives
the norm. Rational tableaus use exact rational arithmetic in
the replay.

This use of the multiset logarithmic derivative is standard
combinatorial generating-function machinery (compare the Pólya
tree generating function in [Bartholdi and
Diaconis](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/an-algorithm-for-uniform-generation-of-unlabeled-polya-trees/9D942C456A07CC42344DBDF0E78A57B8)).
The stage-pair weighting and residual Gram contraction are the
RK-specific reduction; no claim of priority for either is made.

## Computational cost

There are only \(O(Ns^2)\) stored aggregate scalar entries.
Tree enumeration uses the tall-first Beyer–Hedetniemi level
sequence and a recursive evaluation of the current tree's
feature vector. No list of all branches is retained in the
aggregate routine. The replay's separate direct validation
does deliberately retain the small audit-grade trees.
With dense matrix multiplication, the aggregate stage costs
\(O(Ns^3+N^2s^2)\) field operations, in addition to the
small-tree feature evaluations and power accumulations.
For a tree of size \(d\) those cost
\(O(ds^2+(N/d)s^2)\) field operations.
Exact scalar bit sizes and arithmetic costs depend on the
tableau; these are not bit-complexity bounds.

At order 21 (the principal grade of an order-20 method), there
are 35,221,832 trees. This method visits only the 1,205 trees
of grades 1–10 in the repeated-branch pass. In contrast to
explicitly enumerating grade 21, it stores a polynomial number
of aggregate entries, and the exponential part of its work
has essentially half the grade in its exponent. This does
not imply that checking every order condition, computing
an infinity norm, or optimizing over a tableau variety has
become equally cheap.

## Exact replay

Run `python aggregate.py` with NumPy and Python's Fraction.
The archived rational published tableaux come from the
already verified [external catalogue](../erk-accuracy-external-exact-high-orders/external-tables.json);
no coefficient data is duplicated. The small audit grades
use a separate multiset-recursive enumeration rather than
the BH generator. Tests verify the BH tree sets through
order 12, exact equality to direct evaluation of both squared
norms through grade 10, all required zero norms through
each published tableau's order, and a strictly positive
principal norm. The grade-21 examples are high-grade
evaluation controls, not methods of order 20.

The recorded replay covers 14 rational tableaux, both
normalizations, 280 grade-by-grade exact comparisons to the
independent explicit summation, and 346 aggregate squared
norms in total. The Euler unscaled result also agrees with
the independent Pólya counting recurrence through grade 21.
For Euler, classical RK4 and the 12-stage Shanks order-eight
tableau, both norms were computed through grade 21. The latter
takes about six seconds per normalization on the test computer,
including the direct grade-ten audit. This is an illustrative
timing rather than a hardware-independent performance claim.
The [exact squared values](replay.json) are stored as fractions.
No Lean formalization or new stage-count bound is claimed.
