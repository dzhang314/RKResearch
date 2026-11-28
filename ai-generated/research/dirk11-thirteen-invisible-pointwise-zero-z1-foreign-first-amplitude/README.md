# First pre-fourth ghost: rank-safe finite driver amplitudes

**Result.** In the normalized characteristic-zero no-local/no-early
pointwise-zero one-physical-dirty DIRK11/13 chart, suppose the
first nonzero V support is an actual h-only ghost before
the fourth proper reverse weight. Over each fixed ordinary
clock profile and each assignment of its first three proper
numbers there are at most **nine** candidates for the monic
driver P, affine B and numerical first-ghost number q.
This is uniform, including degree drops and slope −1, and
requires no quartic-field or generic rank assumption.
It does not yet reduce the ordinary pencil itself to a
finite set or rule out any pre-fourth ghost chronology.

## 1. Actual paid slopes and primitive coefficients

Use the [commuting cubic ingress](../dirk11-thirteen-invisible-pointwise-zero-z1-no-early-ingress/README.md)
and [monomial exclusion](../dirk11-thirteen-invisible-pointwise-zero-z1-monomial-terminal/README.md).
Choose X=(1−c)/z with z the fourth proper reverse number
before scaling; thus the fourth is 1 and the first
actual ghost is q, not necessarily ordinary. Let
S=X³+s₂X²+s₁X+s₀ be the monic old hull of the first
three distinct nonzero proper reverse numbers, and let
R₀=XS. The true old ordinary ratios to live weights
are P(j), all live, and s₀≠0.

At the first ghost the true V=G−W(P) is live, but its
literal diagonal and NV,N²V vanish. Hence B(q)=C(q)=0
by the actual fits; B is affine nonzero, C quadratic.
Thus B=ℓ(X−q), ℓ live, not just a constant shape.
The old first primitive gives IP−BP=λXS exactly.
If P had degree at most two, or λ=0, this gives
IP=BP identically, hence a monomial, excluded.
Also q=0 would make IP−BP divisible by X² and
vanish at the three old proper numbers, so it too
would force λ=0. Therefore q is live and μ=ℓq≠0.
Common scaling makes P=X(X²+pX+u) monic, and
λ=1/4−ℓ≠0. Nothing is assumed about the diagonal
or G entry of the still unseen fourth proper weight.

The low coefficients of the first exact primitive give
\[
 u=\lambda s_0/\mu,\qquad
 p=\lambda(s_1\mu-(1/2-\ell)s_0)/\mu^2 .
\]
The remaining old coefficient equation is
\[
 F_0=(1/3-\ell)\lambda(s_1\mu-(1/2-\ell)s_0)
        +\mu^3-\lambda s_2\mu^2=0.
\]
For every fixed μ and old profile, this is a cubic
in ℓ with exactly live leading coefficient s₀.

## 2. Use the actual C root, not just a K₀ root

Let Q=μ²(P/X) after the displayed substitutions,
and put
\[
 \begin{aligned}
 D_1&=(\ell X-\mu)Q,\quad D_2=XD_1,\\
 D_3&=3\mu^2 X^4+
 5\lambda(s_1\mu-(1/2-\ell)s_0)X^3+
 10\lambda s_0\mu X^2 .
 \end{aligned}
\]
Here D₃=60μ² I²P/X. The real C(q)=0 forces
C=(X−q) times an affine polynomial (allowing zero).
Thus on the three old roots, where I²P=CP and
all old numbers are nonzero, D₃ is a linear
combination of D₁,D₂. The monic old-cubic
remainders consequently have zero coefficient
determinant F₁=det(rem(D₁),rem(D₂),rem(D₃)).
No inversion of a minor, nor any assumption
that a particular clock is distinguished, is used.

This is deliberately stronger than using K₀(q)=0
from the quartic error: that route gives an extra
amplitude factor when 1+ℓ=0 and the K₀ identity
becomes a square. The present determinant uses
the **actual second primitive** even at 1+ℓ=0.
It verifies no clock degree or remaining scale
by simply dropping a lost factor.

The exact rational resultant is
\[
 \operatorname{Res}_{\ell}(F_0,F_1)
     =c\,s_0^{11}\mu^{15}\mathcal A(\mu),
       \qquad c\in\mathbb Q^{\times},
\]
where the cubic amplitude polynomial is supplied
coefficient-by-coefficient in `project.py`.
This equality is computed before any specialization.
Since the discarded s₀ and μ factors are actual
units, the actual amplitude satisfies A(μ)=0.
No monic normalization of this cubic is needed.

**Rank safety including all leading drops.** For
s₀≠0 the polynomial A is never identically zero:
* If s₂ and s₁ are both nonzero, the constant
  coefficient s₂s₁s₀³ is live.
* If s₂=0, s₁≠0, the quadratic coefficient
  −80s₁²s₀² is live.
* If s₁=0, s₂≠0, the quadratic coefficient
  576s₂s₀³ is live.
* If s₂=s₁=0, the cubic coefficient 3456s₀³
  is live.

These are exhaustive actual field distinctions,
not modular genericity. Thus at most three μ
values for any true ordinary profile. Each μ
has at most three slopes by F₀'s exact leading
coefficient s₀. Once μ,ℓ are fixed, q=μ/ℓ,
p,u and the monic P and B are determined.
C is uniquely the old quadratic interpolation
of I²P/P. This counts algebraic driver
candidates rather than tableau realizations:
a candidate still has the other primitive,
actual phase, and paid Ω/grade requirements.

## 3. Reproduction and scope

Run **python3 project.py** with SymPy. It
recomputes the three monic remainders and
determinant, exact rational resultant and
factorization, and independently verifies all
four coefficient guards. This is exact over
Q before evaluating any clock, so no
integrality or order/sign assumption is used.

`RKCert/ReviewedNative/DIRK11ForeignFirstAmplitude.lean`
checks the exact cleared slope coefficient and the
exceptional amplitude coefficient cases over
commutative rings. The full determinant projection
is the independent characteristic-zero argument
above. No global stage-bound or chronological
exclusion is inferred from this local driver count.
