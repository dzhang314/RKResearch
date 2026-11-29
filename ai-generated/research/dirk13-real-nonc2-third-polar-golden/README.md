# The quadratic exceptional third-polar entrance: both real embeddings, with a genuine fifth vertical row

Complete the [generic third-polar proof](../dirk13-real-nonc2-third-polar-entrance/README.md)
and its [coincident-clock cases](../dirk13-real-nonc2-third-polar-coincidences/README.md).
The exact same nine physical signed scalar/head reads are assumed.
The projective history begins with scalar labels 0,1,t and then an
independent head-only observation at u, now with

    t²−3t+1=0.

The roots (3±√5)/2 are treated simultaneously. This does **not**
purport to exclude all reverse singularities. It excludes the onset
after exactly two distinct regular proper scalar labels. Low
zero/proportional rows can be interspersed at any time; the retained
fifth independent vertical below cannot be discarded as redundant.

Write J0=1+6a(t−1), U=12ta+t−6a+1, D=t²+12ta−t−6a+1.
The earlier source gives J0,D≠0 and u=tU/D. The cases u=1,t
already fail the quartic sign test; u=0 is allowed below. Until a
new scalar site appears the affine K₃ has u as its only possible
vertical clock; this direction is already present. If u≠0 a scalar
could try to return to the earlier pure vertical at that same label.
Subtract its head multiple of that earlier row and add the corresponding
input multiple to the earlier column, i.e. conjugate N by the
triangular, unit-diagonal row operation commuting with the diagonal
clock. The new row has (v,d)=(1,0). The three genuine zero reads on
d,Yd,Y²d then isolate each previous head at the distinct labels
1,t,u. The whole scalar contribution of each ordinary label 1,t
is zero because all previous pairs there were proportional with
nonzero head; the third, at u, was head-only. The row is left with
only the scalar origin and itself, incompatible with both Y and Y²
reads at its nonzero clock. If u=0, both independent directions at
that clock exist already. Therefore the fourth independent proper
observation must be a scalar at a fresh nonzero site, not at u.

The same double-square fourth gate forces x4=−t(t+1)/(t²−4t+1)=1+t,
and x4−u≠0 is equivalent to J0+t≠0 up to the already paid factors.
Here both earlier fourth linear coefficients vanish. Retain the
uneliminated physical quadratic from the scalar hull S=Y(Y−1)(Y−t)
and the head input vanishing at u. Its leading coefficient and
discriminant are

    q4=D(x4−u)²/(2J0)≠0,     discr=0.

Substitution gives its unique (nonzero) head G=−5t J0/[6(J0+t)].
The actual fourth taps reconstruct by the scalar cardinals and the
one previous vertical as before. These expressions work at u=0
(no divided difference between two copies of the scalar origin).

## The one real fifth possibility must be retained

All T_k,Q_m are now fixed. The fifth homogeneous determinant still
factors as const · Y³(Y−1)(Y−t)(Y−u)(Y−x4)³, with a nonzero
constant since 5t²−14t+5=t≠0. At 1,t the prior K,H tests exclude
a vertical. At 0 H(0)≠0 if u≠0, otherwise the entire pair plane
is already present. For a scalar return at u, the pure earlier
vertical gives H(u)=0, and the required scalar equation G_new H=C
still has exactly the value

    C(u)=(55−144t) U³(J0+t)³/(30 D⁶).

The factor is a unit: (55−144t)[55−144(3−t)]=1. Thus it cannot
vanish if u≠0 and u≠x4. At x4, however, K=H=U₂=0: the pure
vertical at x4 really can be read. It is not set to zero. On the
four regular scalar nodes take the taps T(cardinal_j)(x4); solve
for the earlier u-vertical tap and its own independent x4-vertical
diagonal with the first two of the three head reads. The remaining
head read and all six scalar reads check exactly in golden.py.

## Sixth gate with two independent vertical observations

Let S=Y(Y−1)(Y−t)(Y−x4), K=T S, H=T(YS)−Y K, C=Y JS−J(YS).
Interpolate p of degree ≤3 to (Y−u)(Y−x4)g at the four ordinary
scalar nodes, and put L=Q₂−(u+x4)Q₁+u x4 Q₀−T p. The feature
d(Y−u)(Y−x4)−v p annihilates every previous scalar representative
AND both independent vertical columns. At a new scalar with head G
and diagonal e,

    e S=JS+G K,    G H=C,
    e[(Y−u)(Y−x4)G−p]=G L−Jp.

The necessary polynomial
R=(JS H+C K)[(Y−u)(Y−x4)C−pH]−S[C L H−(Jp)H²] is exactly

    R = D/(60J0) · Y⁴(Y−1)²(Y−t)²(Y−u)²(Y−x4)⁶.

For a fresh vertical, K=H=0, so the same R vanishes without dividing
by its zero scalar input. Thus no new clock is available. At old
0,1,t the earlier K,H tests still hold because they use only scalar
reads and both vertical columns are scalar-zero. At x4 the whole
plane is now occupied; at u any further scalar still requires the
same nonzero C(u), or at u=0 is already redundant. This leaves too
few scalar labels for degree-12 quadrature. It excludes both real
quadratic embeddings and arbitrary later projective observations.

### Exact normalization and reproducibility

Run `python3 -B golden.py` with python-flint. qfield.py implements
Q(t)(a) with t²=3t−1: products reduce t² immediately; an inverse
multiplies by quadratic conjugation t↦3−t. Despite such internal
rationalizations, the code verifies the **cross-multiplied identities**
for C(u), G, q4 and leading D/(60J0) in this field. In particular
their only actual denominators are already paid; no spurious zero
at a root of a conjugate denominator is counted. Specialization is
justified from the physical interpolation formulas: they divide only
by distinct scalar points, distinct head-sample sites 1,t,u,x4,
actual earlier nonzero heads, and the stated guards. No modular or
floating-point root search is used. The short independent Lean
certificate checks the quadratic-field unit identity.
