# A computable Hilbert-space lower bound for principal truncation error

Let the principal coefficients at grade \(n=p+1\) be
\(e_t=(\mathbf b^T\!\boldsymbol\Phi_t(A)-1/t!)/\sigma(t)\).
Consider the [Euclidean minimax error norm](../erk-accuracy-euclidean-minimax/README.md)
\(\mathcal E_n\), i.e. the supremum of the principal error norm
over finite-dimensional Euclidean spaces and vector fields with
all pointwise derivative operator norms up to degree \(n-1\) at most one.

Write \(d_v\) for the number of children of vertex \(v\), and
\(d(t)\) for the number of children of the root. Define
\[
 \theta_t\coloneqq\frac{\sigma(t)}{\prod_{v\in t} d_v!},
 \qquad
 H_n(\mathbf e)\coloneqq
 \sum_{k=1}^{n-1}
 \left(\sum_{|t|=n,\ d(t)=k}\theta_t e_t^2\right)^{1/2}.
\]
Then for \(n\ge2\),
\[
                         H_n(\mathbf e)\le\mathcal E_n(\mathbf e)
                         \le\sum_{|t|=n}|e_t|.
\]
The new lower bound is a norm on the coefficient vector with a
simple, intrinsic tree-combinatorial weighting. It need not equal
the full signed minimax norm. It does not assume a probability
distribution, and it is not an upper bound for actual errors.

## Proof

Construct a Euclidean space with an orthonormal basis
\(\mathbf a_t\) indexed by all trees of grade below \(n\), and
one additional unit vector \(\mathbf z\). Set
\(f(0)=\mathbf a_\bullet\). Equip the symmetric tensor powers
with the inner product inherited from the ordinary Hilbert tensor
power. If a tuple of basis vectors has multiplicities \(m_i\),
its symmetrization (the average over permutations) has squared
norm \(\prod_i m_i!/k!\), where \(k\) is the tuple length.
The normalized symmetrizations for distinct unordered tuples
are mutually orthogonal.

For each \(k\), define a linear map from the symmetric kth tensor
power to the original Euclidean space. On a normalized
symmetrization of tree basis vectors whose parent tree \(t\)
has grade below \(n\), send it to \(\mathbf a_t\).
On the orthogonal span of tuples whose parent has grade exactly
\(n\), use the linear functional with coefficient on parent \(t\)
proportional to \(e_t\sqrt{\theta_t}\), normalized to have
Euclidean norm one, and multiply its output by \(\mathbf z\).
If that coefficient vector is zero, use the zero functional.
Send every other basis vector to zero.

These two nonzero blocks have orthogonal input spaces and
orthogonal output spaces. Each is a contraction, hence the entire
linear map is a contraction. Composing it with symmetric tensor
multiplication gives a symmetric multilinear contraction:
orthogonal symmetrization does not increase the norm of an
elementary product. Choose it as \(D^kf(0)\); all these jets are
simultaneously realized by a polynomial vector field.

Induction on grade now gives
\(F_t(0)=\sqrt{\theta_t}\mathbf a_t\) for every tree below
grade \(n\). Indeed the parent multiplies the child factors by
\(\sqrt{\prod_i m_i!/k!}\), and the tree symmetry factor satisfies
exactly this recursion relative to the product of arity factorials.
For grade \(n\), the combined contribution of the trees having
root arity \(k\) is therefore
\[
             \left(\sum_{d(t)=k}\theta_t e_t^2\right)^{1/2}
             \mathbf z.
\]
All root arities have independent derivative tensors and their
outputs have the same direction. This realizes the lower bound
exactly on the constructed jet. The upper bound follows by
the triangle inequality and contraction of every elementary
differential. This is a written proof.

## Independent constructor comparison at order ten

On the existing three independent constructor panel (Zhang,
Stepanov and Hairer), compute the grade-eleven coefficients
at 90 decimal digits, independently reproducing previous
conventional L2 scores. No fitting is used. Reuse the prior
high-precision, equal-model-weight pairwise endpoint log-ratio
comparison. As before omit the linear cascade for which higher
chain grades dominate the nearly zero principal term.

| Score | Equal steps | 4080 RHS calls | 8160 RHS calls |
|---|---:|---:|---:|
| Hilbert lower bound | .3853 | .6549 | .5948 |
| Conventional L2 | .3054 | .6104 | .5704 |
| Conventional L1 | -.0272 | .3577 | .3551 |
| Relative L2 | .1761 | .5290 | .5109 |

These are no-fit SSE skills against the zero log-ratio predictor,
not explained PCA variance. The Hilbert lower bound modestly
improves the magnitude predictions over conventional L2 and
has the same pairwise sign concordance (.8103/.8667/.8111).
There are only three independent method constructors, so this
does not establish a universal ranking. It motivates reuse
on broader independent families before selecting the score.
No new ODE trajectories or Lean claims are included. Reproduce
using check.py and the existing sibling constructor packet.

## Broader order-five validation

The same norm, without changing any weighting or adding fitted
parameters, was tested on the existing broad panel of 74 ODE
formulations and ten published order-five methods. Exact rational
elementary-weight coefficients reproduce the six established
normalizations/norms; the implementation asserts agreement with
their previous weighted comparative skills to 10^-10.

| Score | No-fit log-ratio skill | Rank concordance |
|---|---:|---:|
| Hilbert lower bound | .78471 | .88542 |
| Conventional L1 | .71791 | .88542 |
| Conventional L2 | .77716 | .88542 |
| Conventional max | .78832 | .89810 |
| Relative L1 | .76601 | .88542 |
| Relative L2 | .80905 | .89810 |
| Relative max | .80634 | .90911 |

The Hilbert witness gives a small magnitude improvement over
conventional L2 but does not outperform the best conventional
max or factorial-relative scores on this panel. Leave-one-constructor-
family sensitivity for the Hilbert skill ranges .62403–.83071,
versus .67172–.84254 for relative L2. Thus the promising
order-ten result does not establish dominance across orders.
Its intrinsic rigorous meaning is unchanged. This is a reanalysis,
not 74 new ODEs or new trajectories. The full per-source results
and exact-support checks are in broad-p5-result.json. Run broad-p5.py
with the sibling research directory (or an alternate root containing
the original Earth, spatial, atlas, and published-tableau inputs).
Both panels share tree_norm.py.

## Independent order-six through order-nine families

A further frozen comparison reuses the exact external tableau
study and its geometric/continuum holdout, with no change in
score definition. It covers 29 output tableaux (19 newly
transcribed outputs and 10 prior comparators) and five structurally
different model mechanisms; repeated states and steps are not
independent model counts. Rational coefficients are evaluated
exactly, and the quadratic radicals at orders 6–9 using 90-digit
decimal arithmetic. Independent elementary-weight recursion
reproduces all six archived scalar norms within relative 10^-10.
All archived no-fit skill and concordance baselines for both
panels are reproduced to absolute 10^-10. The scoring uses the
archived conventional/relative values to preserve floating-point
tie handling, after verifying them independently.

Different-pedigree pairs containing at least one new output:

| Order | Matched pairs | Hilbert | Conventional L2 | Relative L2 | Relative max |
|---:|---:|---:|---:|---:|---:|
| 6 | 5940 | .6723 / .8642 | .6548 / .7979 | .7049 / .8385 | .7544 / .8502 |
| 7 | 1080 | .6395 / .7772 | .6132 / .8142 | .6426 / .7772 | .6404 / .8142 |
| 8 | 2250 | .7191 / .8150 | .6422 / .8150 | .8159 / .9046 | .8354 / .8743 |
| 9 | 90 | -1.6555 / .4111 | -2.3448 / .4111 | -2.1812 / .4111 | -3.2860 / .4111 |

Cells report log-ratio skill / rank concordance, weighted
equally by model, pedigree pair, formula pair and nested
state/step. The Hilbert norm consistently improves magnitude
skill over conventional L2, but relative norms generally
remain preferable for orders 6–8. At order 9 every unsigned
norm fails even the equal-error predictor, and the two
method constructors are insufficient for a general ranking.
The earlier signed two-grade contraction reaches .9961 skill
on this order-nine pair. This remains evidence for the
importance of contextual signed error, not a universal
intrinsic scalar improvement. The new-only panel in the JSON
gives the same broad conclusion, with Hilbert outperforming
both relative L2 and relative max at order 7 only in that
smaller panel.

Reproduce using external-high-orders.py with the two existing
sibling research packets (or paths to their extracted data).
No new trajectories, new ODEs, or exact-real norm certificates
for irrational methods are claimed.

## Exact signed minimax on the linear-word subspace

The [caterpillar theorem](caterpillar-exact.md) identifies a
subspace on which the stump-Gram program is exact at every
grade. Its value on the caterpillar projection of an arbitrary
coefficient vector also bounds the full minimax from below.
The proof realizes any feasible Gram family by grade-shifting
contractions, extends their slices to symmetric derivative
tensors, and uses the grade filtration to prevent nonlinear
trees from contaminating the witness.

The same theorem also admits exact reduction to the suffixes of
the nonzero coefficient support. A polynomial-time signed
equivalence test decides L1 saturation without solving any SDP.
For full support at grade \(n\), writing \(N=n-1\), exactly
\(2^{N(N+1)/2-N+1}\) of the \(2^{2^{N-1}}\) sign patterns
saturate L1. The proof identifies the successful signs with
path products of signs on the complete acyclic graph of grades.
Exhaustive sign enumeration at grades 2–6 independently
reproduces this count; at grade six it is 2048 of 65536.

The [all-tree classification](all-tree-saturation.md) gives
an exact nonlinear full-support analogue: at every grade
\(n\ge5\) precisely \(2^{2n-3}\) full-support sign patterns
attain the conventional L1 bound, regardless of magnitudes.
Two explicit planar families realize them all. The direct
test agrees with every older grade-five sign classification;
exact family enumeration through grade nine reproduces the
formula. This result is distinct from the caterpillar theorem:
for sparse nonlinear profiles the families are sufficient
witnesses only.
