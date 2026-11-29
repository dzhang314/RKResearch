# A real 17-stage non-C(2) DIRK13 needs a physically singular reverse quadratic read

Use arbitrary real lower-triangular A, c=A1, and rooted order 13
with 17 stages. Suppose g=Ac−c²/2≠0; the proved
[forward restrictions](../dirk13-real-nonc2-three-defect-clocks/README.md)
are not assumed in the argument below.

Reverse the physical row order. Write v for the reversed output
weights b, Y=diag(1−c) in this same order, and N for Aᵀ after the
same simultaneous reversal of its two indices, hence causal. Define

    d_j = N(Y^(j−1)v) − Y^j v / j,     d=d₃.

There is **no** scalar function λ of the numerical clock alone
with d_i=λ(Y_i)v_i at every physical row. Equivalently there must
be a vertical row v_i=0,d_i≠0, or two nonzero-v rows at the same
numerical clock with unequal d_i/v_i. This conclusion does not say
that a row of either type occurs at a *forward* g-defect label.
Output signs, zero aggregates and repeats are allowed. The case
of s=17 with g=0 or with an actual reverse singularity is open.

## The signed order/grade ledger at the saturated cut

The [saturated non-C(2) staircase](../dirk13-real-nonc2-six-defect-clocks/README.md)
gives dim E₆,…,dim E₁₀ =13,14,15,16,17, v at the first reverse row
nonzero, Y=0 at that row and zero first row of N. It gives d₁=d₂=0
and d₃≠0. Regard the annihilator of E_k in this same reversed
coordinate order. At order 13, d_j kills E_(12−j) by the physical
signed integration-by-parts identity with an input of grade k:
the order cost is k+j+1≤13. Each action of N or Y advances a
one-mark grade by one because A and C advance the physical input
by one. Consequently:

| signed grade j | true examples in Ann E_(12−j) | dimension of that annihilator |
|---:|---|---:|
| 3 | d | 1 |
| 4 | d₄, Yd, Nd | 2 |
| 5 | d₅, Y²d, N(Yd), N²d | 3 |
| 6 | d₆, Y³d, N(Y²d), all words of length ≤3 applied to d | 4 |

Lower-grade rows embed in each containing annihilator. The saturated
word-growth proof also says that the words on d of length ≤j−3
actually fill each of these spaces. In particular the full genuine
one-mark zero-profile row spaces at grades 3,4,5,6 have the displayed
dimensions, not just lower bounds. This does not multiply two
arbitrary one-mark rows.

Let r be the number of DISTINCT numerical Y-labels with a nonzero
physical d entry. This is not the count of positive v, nonzero v,
nonzero aggregate v, or distinct forward-defect labels. d≠0. The
case r=1 is already excluded without the extra regularity assumption
here by the [weighted node-local one-mark theorem](../../lower-bounds/proof-dependencies/dirk_multigrade_confluent_cut_rank_and_weighted_reflection_20261123.md),
as applied in the [saturated reverse cut](../../lower-bounds/characteristic-zero/dirk_order13_weighted_reverse_nonlocal_and_compound_pencil_forbids_sixteen_20261123.md).
For precision its prerequisites in this application are the genuine
dimensions 1,2,3,4, including terminal zero of all these rows:
the words spanning them are terminal-zero since N has zero first
reverse row, Y there is zero and d there is zero. The two-detector
outgoing Hermite gain forbids Y-invariance of the grade-four and
grade-five spaces at their next unit increases. If d were node-local,
their only possible minimal flag is span(d) plus one moving head
times P_(j−4), j=4,5,6. The cited projected four-knot theorem excludes
exactly this flag without normalizing by any physical output weight.
This reuses a general lemma, not an assumption that a sixteen-stage
tableau is present.

Suppose for contradiction that d=λ(Y)v on all rows. At every
d-active label λ is nonzero. At inactive labels with some v≠0
take λ=0. In particular λ(0)=0 by the true first reverse row.

## Two or three supported labels: a genuine one-mark mask cut

If r=2 or 3, dP_(r−1) contains r independent weighted class
indicators: a multiple of v on every physical row of each d-active
label and zero elsewhere. By interpolation, for each p of degree
≤r+2 there is q∈P_(r−1) satisfying q(z)=p(z)/λ(z) there.
Then θ_p=v p(Y)−d q(Y) is v p at every remaining label and zero
at every active one. Its signed primitive error

    h_p=N θ_p−v(Jp)(Y)

is in Ann E_(9−r), i.e. at signed grade at most r+3: the scalar
polynomial term uses d_j for j≤r+3 and N(dq) uses one N after
at most r−1 Y powers (3+r−1+1=r+3). This annihilator has dimension
r+1 by the table. The r mask directions in it vanish on the
complement of the d-active labels, so the restriction of all h_p
to that complement has rank at most ONE.

There are at least two distinct nonzero remaining clock labels with
v≠0. In fact d annihilates all polynomial columns of degree ≤9,
so interpolation at the r active labels gives zero aggregate d
there, and hence zero aggregate v by their λ≠0. The exact scalar
quadrature through degree 12 needs seven distinct contributing
labels, by squaring a purported ≤6-node hull. All seven therefore
are on the remaining labels. No individual cancelling v is declared
zero.

Let u,w be the first two distinct nonzero remaining labels of
nonzero v rows, in physical reverse chronology. Take
p=X(X−u)(X−w)T with T∈P₁ (degree ≤4, affordable for both r).
On the prefix ending at the first such w, θ_p is zero **physically
everywhere**: it is zero on masked labels, vanishes at all seen
remaining nonzero-v labels by choice of its roots, and is zero even
on unmasked zero-v rows. Thus the two h_p coordinates are the
nonzero v multiples of −Jp(u),−Jp(w). If both primitives vanished,
Jp of degree ≤5 would have double roots at 0,u,w, impossible for
nonzero T. Their rank is two, contradicting the rank-one clean
restriction. The possible presence of a true clean origin has been
accounted for, not discarded.

## Four or more supported labels: the full ordinary reverse flag after proportional folding

For r≥4, the j−2 independent vectors dP_(j−3) already fill every
Ann E_(12−j) in the table, j=3,4,5,6. Therefore the signed
six scalar and three nested reads are forced:

    Nv=Yv,   N(Yv)=Y²v/2,   N(Y²v)=Y³v/3+d;
    N(Y^k v)−Y^(k+1)v/(k+1) ∈ d P_(k−2),    k=3,4,5;
    N(Y^m d) ∈ d P_(m+1),                     m=0,1,2.

These are nine real physical identities for the pair (v,d); none
asserts that the weighted reverse system is itself an order-13 RK
method. The scalar quadrature is the original signed b quadrature.

At each distinct label z with some v≠0 choose the earliest such
physical row i(z). Delete zero-v rows and other representatives
only in the following *derived* scalar/head system. For the row
i(z), replace all its taps to the previous label t by the sum of
N_i(z),j v_j/v_i(z) over j≤i(z) with Y_j=t. This defines a causal
matrix on the labels in first-occurrence chronology. For each
scalar feature vp(Y) the resulting row against p is exactly the
original N read divided by v_i(z). For each head feature dq(Y)
the same holds against λq, since d_j=λ(Y_j)v_j at **each** j.
Zero-v rows contribute to neither. The aggregate quadrature
weights at a label are used only for sums, never as denominators;
they may cancel. Thus arbitrary spacings and repeated physical
rows create no unverified equality of taps or full-stage profiles.

This derived causal array has distinct clocks; the first is the
true Y=0. At the first proper clock h≠0, the first two equations give
the endpoint trapezoidal taps and hence λ(h)=h³/6. Normalize the
clocks by h, the matrix by h and λ by h³. The nine reads are exactly
the hypotheses of the [fifth-proper reverse eliminant](../dirk13-eight-plus-nine-ordered-obstruction/README.md)
with g(1)=1/6. There are at least six proper clocks since exact
scalar quadrature needs ≥7 labels. A subsequent zero of λ cannot
evade the flag: after ≤3 previously nonzero proper sites, the
three nested zero reads isolate each earlier proper tap by
Vandermonde, leaving only origin and self, incompatible with both
Y and Y² primitives at a nonzero current clock. With four earlier
nonzero sites, the fifth-stage eliminant rejects any separated
fifth abscissa off the initialized monomial branches, independently
of the next λ. On a monomial branch the two causal propagation
identities forbid a first departure even to zero. The same argument
is given explicitly in the [moving two-release proof](../dirk13-quintic-release-moving-obstruction/README.md).
Therefore globally λ(Y) is a nonzero constant times Y^k for k=1,2,3.

Now d annihilates the constant column, while scalar quadrature gives
sum d_i = constant × sum v_i Y_i^k = constant/(k+1)≠0.
This proves the reverse singularity condition, independent of the
previous restriction on forward dirty labels.
