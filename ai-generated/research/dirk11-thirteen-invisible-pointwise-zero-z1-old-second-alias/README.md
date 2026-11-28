# Exclude an old-number alias at the second pre-fourth ghost

**Result.** In the normalized characteristic-zero no-local/no-early
pointwise-zero one-physical-dirty DIRK11/13 chart, if a first
h-only ghost has no old number and a second h-only ghost occurs
before the fourth proper reverse weight, the second ghost cannot
share the number of any earlier one of the three old proper
weights. Together with the
[first-alias exclusion](../dirk11-thirteen-invisible-pointwise-zero-z1-old-first-alias-full/README.md),
there are no pre-fourth old-number ghosts. This does not constrain
a ghost that occurs after the fourth weight in this way, and does
not exclude an old-number-free pre-fourth pair. No unrestricted
stage bound changes.

## 1. Actual two-ghost clock and cubic projection

Use the [no-early ingress](../dirk11-thirteen-invisible-pointwise-zero-z1-no-early-ingress/README.md)
with first ghost q not an old number, and second ghost an old
number, both before the fourth proper reverse weight b.
The genuine quartic nodal primitive uses
R₀=X S, with S the cubic hull of the three old proper weights.
It has reverse primitive error K₀(X)G, deg K₀≤2. Through
each of the two actual zero-weight ghosts no weighted R₀
input is available, so K₀ vanishes at both ghost numbers.
The two numbers are distinct by physical census. The
degree bound and the earlier proof that K₀ is not identically
zero show that there is no third ghost before b.
The actual old pure weight at the aliased second number
has live G, and the nodal primitive also implies IR₀
vanishes at that old number. Thus the
[first degree-24 projection](../dirk11-thirteen-invisible-pointwise-zero-z1-no-early-finite/README.md#3-old-number-ghost-alias-irreducible-degree-24)
applies independently of which ghost was first. Scale by
the aliased old unscaled number z so that the second
ghost is at 1. The old cubic is exactly
\[
 S=(X-1)m,\qquad m=X^2+tX-(5t+3)/10.
\]
The parameter t is the unique rational recovery from
the first D24 clock. The two remaining proper weights
b,a are both retained as ordered assignments of the
complementary ordinary quadratic.

The true V=G−W(P) is zero through the three old proper
weights and first live at the physical ghost q. Its
literal diagonal and both outputs NV,N²V are zero there.
The genuine primitive coefficients are
B=ℓ(X−q), C quadratic with C(q)=0. Here ℓ≠0: B is
not the zero polynomial and has a root. The
[monomial exclusion](../dirk11-thirteen-invisible-pointwise-zero-z1-monomial-terminal/README.md)
applies. In particular q≠0: if q=0, IP−BP is divisible
by X² and vanishes also at all three distinct nonzero
old proper numbers, so it would vanish identically
(degree ≤4), forcing P monomial. Similarly deg P
cannot be at most two, or four distinct anchored
roots would force IP−BP=0 as well. Common scaling
now makes P=X(X²+pX+u) monic, and
λ=1/4−ℓ is nonzero. The paid identity is
\[
 IP-BP=\lambda R_0.
\]

At the actual second ghost, denote its literal diagonal
by d₁ and divide its outputs by its live G. Only
the two ghost V inputs are live, and first ghost's
NV is zero. Therefore
\[
 C(1)=d_1B(1)=(1-q)(B(1)-d_1).
\]
As q≠1 and B(1)=ℓ(1−q)≠0, these give
(1+ℓ)d₁=B(1). In particular 1+ℓ is live, not a
generic assumption.

## 2. Two exact cubics and a full quadratic clock extension

Write S=X³+s₂X²+s₁X+s₀ and μ=ℓq, so μ≠0.
Comparing coefficients of IP−BP=λXS yields
\[
 u=\lambda s_0/\mu,\quad
 p=\lambda[s_1\mu-(1/2-\ell)s_0]/\mu^2 ,
\]
and the remaining equation is
\[
 F_0=(1/3-\ell)\lambda[s_1\mu-(1/2-\ell)s_0]
           +\mu^3-\lambda s_2\mu^2=0 .
\]
For the second equation, let R be the old cubic remainder
of IR₀/X. The ordinary alias says R(1)=0, so
R=(X−1)L for an affine L. Since K₀ is a scalar times
(X−1)(X−q), its values at the two roots of m imply
that the remainder of (X−q)(P/X) mod m is proportional
to L. Indeed K₀(j)P(j)=−IR₀(j) at each old j,
and we can cancel j and j−1 at the two other old
numbers. Multiplying the polynomial by the unit ℓμ²
before reduction makes its two coefficients polynomial:
let U₀+U₁X be the remainder modulo m of
\[
 (\ell X-\mu)
 left[\mu^2 X^2+\lambda(s_1\mu-(1/2-\ell)s_0)X+
             \lambda s_0\mu\right].
\]
Writing L=L₀+L₁X, we must have
F₁=U₀L₁−U₁L₀=0. There is no inversion of a
cofactor of L in this deduction.

The exact Sylvester resultant in ℓ is, up to nonzero
rational scale,
\[
 (5t+3)^8\mu^3(\mu+1)R_2(\mu,t),
\]
with R₂ quadratic in μ. The first two factors are
excluded since the old quadratic constant and μ are
live. The exceptional μ=−1 is not silently removed.
At μ=−1 the two polynomial equations, after dividing
the true factor 1+ℓ and the live square (5t+3)², are the two
quadratics A,B defined and expanded by the replay:
\[
 \begin{aligned}
 A&=(120t+72)\ell^2+(110t-78)\ell-35t-177,\\
 B&=(120t+72)\ell^2+(150t-54)\ell-5t-175 .
 \end{aligned}
\]
Their difference forces ℓ=−(15t+1)/(20t+12), whereupon
A=−10(25t²+68t+51)/(5t+3), a certified unit in the
old D24 field. Hence only R₂ remains. Its μ-leader is a
unit and both μ roots are kept in the full monic quadratic.

To recover ℓ without unguarded pseudo-division, take
the four rows ℓF₀,F₀,ℓF₁,F₁ and their three columns
of coefficients at ℓ⁴,ℓ³,ℓ². Combine the four rows
using their signed three-by-three minors. This annihilates
all three high columns exactly and gives a polynomial
linear in ℓ, necessarily zero at every actual solution.
The replay checks its linear coefficient is a unit in the
full μ quadratic over the old clock field. Its unique
linear recovery gives ℓ and q=μ/ℓ. This construction
does not rely on specializing a fraction-field Gröbner
basis or on dropping an unverified intermediate leader.

## 3. True paired calibration and an incompatible fourth

Let J=I(XR₀), M=I(X²P), and E=NW(XR₀)−W(J).
Both actual ghosts have E=0 (all earlier proper numbers
are roots of R₀), while the actual old pure at the
second ghost's numerical 1 has E/w=−J(1) live supplied
by the clock certificate. As in the first-alias proof,
E and the four powers of G form the actual grade-six
basis Z₆. The paired sample at 1 separates E from
cubic-times-G. The genuinely paid primitive has form
\[
 N(X^2V)+W(M)=T_3(X)G+\sigma E .
\]
At first ghost q, T₃(q)=0. At second ghost 1, its two
actual V inputs and the first's zero derivative give
\[
 T_3(1)=q^2B(1)+(1-q^2)d_1.
\]
The old pure row at 1 simultaneously gives
σ=(T₃(1)P(1)−M(1))/J(1). Through each old proper
weight T₃(j)=(M(j)+σJ(j))/P(j). Hence the three old
numbers and q determine the full cubic T₃.

Independently, use the
[pure/ghost direction](../dirk11-thirteen-invisible-pointwise-zero-z1-old-first-alias-full/README.md#-a-genuine-marked-primitive-and-a-geometry-independent-pure-read).
The five actual ghost ratios E/G interpolate cubic Ω
because their G h barycentric values and E h=0 give
zero quartic coefficient. E−ΩG is the pure
six-site direction. Calibrating at pure 1,
where Ω(1)=0 from the second zero-weight ghost,
gives at pure proper j
\[
 E_j/w_j=\Omega(j)\gamma_j-\kappa H(j),
 \qquad\kappa=J(1)/H(1),\quad H(j)=jJ_4(zj),\quad
 \gamma_j=G_j/w_j.
\]
Thus Ω(j)=(κH(j)−J(j))/P(j) on the old nodes,
and Ω(q)=0 from the other actual ghost. This
pins the full cubic Ω with no assumption on L₂ or
the number of ordinary head aliases. Both cubic
interpolations divide only by S(q), live since
q is not any old number, and by paid old P values.

The fourth proper row b is necessarily next: no
other ghost can fit before it and the origin and
sole dirty are reverse last. Write γ=G_b/w_b and
\[
 u_b=\gamma-P(b),\quad g_b=B(b)\gamma-IP(b),\quad
 j_b=C(b)\gamma-I^2P(b).
\]
Here g_b is an actual reverse output, not the
original forward cubic defect. Let p_q,s be the
two actual ghost V tap masses into b divided by w_b,
and d its actual diagonal. The only other live
inputs to V,NV are its own diagonal, so
\[
 g_b=p_q+s+d u_b,\quad j_b=s B(1)+d g_b,
 \quad j_b=(b-q)p_q+(b-1)s .
\]
Since before b all weighted XR₀ inputs are zero,
the true pure E row gives
\[
 e=\Omega(b)\gamma-\kappa H(b),\qquad
 d=(e+J(b))/(bR_0(b)).
\]
Set s=(j_b−dg_b)/B(1) from the genuine lower row.
The remaining commutator and the marked fourth
primitive are
\[
 \begin{aligned}
 j_b-(b-q)(g_b-d u_b)-(q-1)s&=0,\\
 q^2g_b+(1-q^2)s+(b^2-q^2)d u_b+M(b)
              -T_3(b)\gamma-\sigma e&=0 .
 \end{aligned}
\]
The first is **exactly affine** in γ: its
potential quadratic coefficient comes from d
times (b−q)u_b+(q−1)g_b/B(1), whose γ coefficient
is zero since B=ℓ(X−q). The replay checks the
affine leader is a unit and that substituting its
unique root into the genuine marked primitive
gives a unit. This retains γ=0, zero actual
diagonal, and a possible first ghost alias
to b, a, or origin; no division uses b−q.
No claim about where q itself lies relative
to either ordinary endpoint is required.

## 4. Reproduction and exact scope

Run **python3 check.py** with SymPy and python-flint
in the integrated research tree. For isolated replay
pass `--projection PATH` to the first D24 `project.py`.
The tests use exact rational resultant and signed
cofactor identities and monic finite-free reductions
at **103** and independently **127** for all guards
and the final primitive unit. The base D24, both μ
roots, and both complementary assignments are kept.
All variable divisions occur after exact clock unit
tests or primary exact physical nonvanishing. Neither
a real embedding nor an integral reduction of any
tableau coefficient is necessary. The full implication
is over characteristic-zero fields.

`RKCert/ReviewedNative/DIRK11OldAliasSecond.lean`
checks the three portable denominator-cleared scalar
gates on the literal diagonal, exact affine leader,
and marked square row. The actual order payments
and finite-free exclusions are the separate proof
above; unrestricted marked/dirty classes are not
claimed excluded.
