# Both core-first retained proper layouts are impossible

**Scoped theorem.** Consider an original real ordinary
lower triangular width-twenty order-fourteen tableau
with genuine ranks
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})=(12,14,15,16,18,19,20).
\]
Let \(U\subset M_4\) be the rank-three maximal
clock-invariant core and \(K=M_3\), with
\(M_j=\operatorname{Ann}E_{13-j}\) and grade
rooted size minus one. Suppose \(c_s\ne1\)
and the true \(q=D_2\) uses exactly two
distinct **proper reflected** clocks:
the terminal \(\alpha=1-c_s\) and
another \(\beta\). Suppose the extra
\(U/K\) line is at one of these two
clocks. Write \(a,b\) for the first two
different proper scalar-live witnesses
in the actual causal \(U\)-quotient.
Then \(a\notin\{\alpha,\beta\}\).
Furthermore both raw core clocks
have nonzero ordinary weights
strictly before \(a\).

This extends the
[first-peer exclusion](../dirk14-width-twenty-low-nineteen-fourth-double-two-proper-core-first-peer-exclusion/README.md)
to the complementary extra-at-\(\beta\),
\(a=\alpha\) case. It rules out both
core-first layouts, not the remaining
outside-first case, another support
profile or a new unrestricted bound.

## 1. Actual clock and raw-prefix identities

Use original reversed chronology
\(Y=1-C,\ N=A^{\mathsf T}\) with both
indices reversed, and \(v\) the reversed
raw weights. Full \(E_{12}\) gives
\(D_1=0\) and
\[
                  D_j=N(Y^{j-1}v)-Y^jv/j\in M_j.
\]
Write \(q=q_\alpha+q_\beta\) by actual
clock localization. The true advance
\(Yq\in K\) shows
\(K=\mathbb Rq_\alpha+\mathbb Rq_\beta\).
Thus \(K\) is clock invariant and
its local part at either clock is
the corresponding \(q\)-line.
The
[buried-weight proof](../dirk14-width-twenty-low-nineteen-fourth-double-rank-three-buried-weight/README.md)
gives \(U\), its clock-local causal
projection \(\pi,E,Q=I-E\pi\), and
the actual additional \(K\)-quotient
pivot \(j<b\) of clock \(\sigma\),
the extra \(U/K\) clock.
In both allocations of the
extra line, \(L\) vanishes on
\(K\) and factors through that
single clock \(\sigma\).
Thus the nonzero slope
\[
 L(Q(vP_0))=P_0(\sigma)L(Qv),
 \qquad P_0=x(x-a)(x-b),
\]
gives \(\sigma\notin\{0,a,b\}\).
Its intermediate scalar
weight is nonzero.
No assertion is made that
it is an original weighted row
when \(K_\sigma\ne0\).

The parameterized
[two-clock sink, §1](../dirk14-width-twenty-low-nineteen-fourth-double-two-proper-core-first-peer-exclusion/README.md#1-the-two-proper-clock-sink-through-the-actual-prefix)
already rules out an actual first
weighted reflected zero before
\(a\). Its raw prefix hypotheses
hold: prior retained proper
weighted rows are absent,
and retained head-only and
origin-head rows are forbidden
through \(b\). Similarly,
**if \(a\) is at one of the
two core clocks**, there is no
actual weighted zero strictly
before \(b\): for a putative
first such zero, every prior
retained proper weighted or
head-live row is at the
same core clock \(a\),
so the same sink's raw
two-clock interpolation
and sensor apply.
The zero witness in either
application is outside \(U\)
and genuinely retained.

On any raw prefix whose
weighted labels are just
\(\alpha,\beta\), one has
\[
                N\big((Y-\alpha)(Y-\beta)v\big)=0
\]
through that prefix, by
literal support and
causality. At a raw row
of either core clock
\(\rho\), write
\(\rho'\) for the other.
Using the exact \(D_1=0\)
in \((Nv)_i=\rho v_i\),
the preceding identity
gives
\[
 \big(D_3-(\alpha+\beta)D_2\big)_i
                 =\frac{\rho^2(\rho-3\rho')}{6} v_i .
\tag{1}
\]
Indeed the coefficient is
\(-\alpha\beta\rho-\rho^3/3+
(\alpha+\beta)\rho^2/2\).
This holds on every raw
row there, including
those with zero own weight.
The left-hand side at
a fixed \(\rho\) is a
multiple of the local
\(q_\rho\) by the actual
\(D_3\in K\).

## 2. Exclude the complementary core-first case

Suppose, for contradiction,
that \(a\) is one of the
two proper core clocks.
There is no raw weighted
zero before \(b\) by §1.
The quadratic
\(P=(x-\alpha)(x-\beta)\)
has exact primitive in
the \(U\)-quotient:
its true original
primitive discrepancy is
in \(K\), and its omitted
input \(Q(vP)=P(Y)Qv\)
is globally zero because
\(U\) is supported on
the roots of \(P\).
Its **retained** input
is zero on the prefix
through \(a\), because
no weighted zero precedes
it and no earlier
different proper
weighted label occurs.
Any unweighted row
contributes zero scalar
regardless of head.
Consequently
\[
              JP(a)=a^2(3\rho'-a)/6=0
\]
where \(\rho'\) is the
other core clock.
Thus \(a=3\rho'\).
The extra clock \(\sigma\)
cannot be \(a\);
therefore \(\rho'=\sigma\).

Before \(b\) every raw
weighted label is one
of the two core clocks:
outside them projection
does not change a
proper scalar entry,
and the only retained
proper weighted debut
there is \(a\) in the
core. There is no raw
weighted origin
strictly before \(b\)
by the sink above.
Thus (1) on the whole
\(\sigma\)-prefix
through \(j<b\) has
coefficient
\[
             \sigma^2(\sigma-3a)/6
                  =-\tfrac43\sigma^3\ne0 .
\]
Hence raw \(v\) on that
prefix and that clock
agrees with a vector
of \(\mathbb Rq_\sigma\).
The \(K\)-quotient is
causal and kills that
line, so the actual
intermediate scalar
at \(j\) is zero,
contrary to the
buried-weight result.
This applies to either
allocation of the
extra line.

## 3. The remaining first-prefix restriction

In the surviving
outside-first chart
there is no weighted
zero before \(a\).
If the only earlier
raw proper weights
were at \(\alpha\),
then at each earlier
\(\beta\)-row the raw
weight would be zero,
and \(D_1=0\) would
give \((Nv)_i=0\).
As only one source
clock is nonzero,
\(N(Yv)_i=\alpha
(Nv)_i=0\) there,
so \(q_{\beta,i}=0\).
At earlier \(\alpha\)
rows the same identity
and \(D_1=0\) give
\(q_i=\alpha^2v_i/2\).
At the actual \(a\)-row,
which is outside both
core clocks, \(q_a=0\)
and \((Nq)_a=0\)
because the true
advance \(Nq\in K\).
Its raw incoming
weighted sum from
\(\alpha\) would
therefore be zero.
Its nonzero ordinary
weight would demand
diagonal both \(a\)
and \(a/2\) from
\(D_1,D_2=0\) at
this row. This
contradiction pays
a raw nonzero
\(\beta\)-weight
strictly before \(a\),
in addition to the
literal terminal
\(\alpha\)-weight.

Equation (1) also
gives a useful
conditional chronology:
if
\(\sigma\ne3\sigma'\)
for the other core
clock \(\sigma'\),
then \(j>a\).
Otherwise a hypothetical
\(j<a\) would again
see input weights only
on the two core
labels, with no
weighted origin.
The nonzero coefficient
of \(v\) in (1)
would force the
\(\sigma\)-prefix to
match the local
\(K\)-line, making
its intermediate
\(j\)-entry zero.
This condition does
not exclude \(j>a\)
or the special
core ratio.

No new arithmetic
or Lean execution
is used.
