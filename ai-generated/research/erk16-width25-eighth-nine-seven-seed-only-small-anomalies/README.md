# A seed-only rank-nine literal terminal needs two enlarged living seed fibres

Let an original strictly explicit width-25 Runge–Kutta tableau
have ordinary rooted order sixteen over a field with \(16!\ne0\).
Write \(F_j,E_j\) for the original pure and full spaces in rooted
grade (size minus one), \(c=A\mathbf1,\ y=1-c,\ N=A^T\),
\(s=Nb-yb\), and \(d=2N(yb)-y^2b\). Suppose \(f_8=9,\ s=0\),
that the original quadratic seed has exactly seven numerical
labels, and that **every** row in \(E_8^\perp\) is supported on
the physical nonzero \(d\)-rows. Then at least two distinct
seed fibres each have at least three physical rows, have
nonzero original pooled \(b\)-weight, and do not contain the
original physical origin. In particular there are at least
sixteen physical seed rows. This excludes \(m=14,15\) and
some larger configurations, not the entire seed-only chart.
It has no separate hypothesis on the rank of \(L_6\).

## 1. The coarse literal columns are in the original eighth space

The [backward census](../erk16-width25-eighth-nine-backward-census/README.md)
gives the nonzero physical terminal weight at width 25,
and \(y_t=d_t=0\) because the first seed is zero.
The extra support hypothesis therefore makes \(e_t\in E_8\).
The [paid literal double jump](../erk-written-even-literal-all-fields/README.md)
gives \(f_7\le7\) since \(f_8=9\), so \(f_7=7\) by paid
fifth rank and strict pure growth.

Define a class to be one of the seven physical seed fibres,
or an individual nonseed stage. Let \(S\) be the space of
columns constant on each physical seed fibre and arbitrary
at the other stages. Every row of \(E_8^\perp\) annihilates
this space: it has no nonseed support, and its pool within
each seed fibre is zero by its pairing with the degree-six
Lagrange polynomial for that numerical label, which is an
original scalar column in \(E_8\). Thus \(S\subseteq E_8\),
including each class indicator separately. Distinct physical
classes at the same numerical clock have not been merged.

The actual signed \(d\)-pool in every seed class is zero.
In fact its physical signed fibre row annihilates \(E_7\)
by the original Lagrange payment \(7+6+3=16\).
Therefore every seed fibre has at least two physical rows,
and on a two-row fibre every \(F_7\) column is constant:
the two nonzero \(d\)-entries are opposite.
At any such double fibre with nonzero pooled \(b\),
the actual \(F_7\) read is zero by the paid product
of \(F_7\) with its literal class indicator in \(E_8\),
at \(7+8+1=16\). The same \(F_7\) zero read holds at
each living individual nonseed stage, since its own
indicator is in \(E_8\). At the class of the origin,
if it is a double fibre or individual stage, every
\(F_7\)-read is zero by the original pure anchor.

## 2. Localize all genuine enlarged-fibre reads inside pure eighth grade

Call a seed fibre enlarged if it has at least three
physical rows. Let \(T\) be the physical union of all
enlarged fibres. For every \(w\in F_7\), its restriction
to \(T\), extended by zero outside \(T\), is an actual
\(E_8\) column: subtract from \(w\) a column of \(S\)
matching its other coordinates (where its seed fibres
are all double and its reads constant), with zero
on \(T\). The localized column has zero original
origin read. Its ordinary \(b\)-mass across every
enlarged fibre separately is zero by the true
\(F_7\)-pairing with that class indicator in \(E_8\).
Since each such fibre has one clock, the localized
column has all ordinary scalar probes zero.
It belongs to \(F_8\) by the paid eighth-grade
scalar/pure decomposition: its scalar polynomial
\(p\) has \(p(0)=0\) and its first eight moments
zero, so write \(p=XP_7\) and use the nonsingular
paid weight-\(X\) Cauchy Gram through degree seven.
This argument localizes **the whole union** of
enlarged fibres at once. It does not assume that
a particular internal mode on any single fibre is
separately in \(E_8\).

Every literal class indicator with zero pooled
\(b\) and not containing the original origin is
also in \(F_8\): its scalar probes are zero by its
single clock, and it has zero anchoring read.
Let \(\mathcal H\) be the sum of these pure
dead-class indicators and the localized \(F_7\)
reads on \(T\) just earned. Thus
\(F_7\subseteq\mathcal H\subseteq F_8\).
The first inclusion follows by decomposing the
complement of \(T\) into the doubles and individual
rows treated in Section 1. The nonlocalized class
of the origin contributes zero by its pure anchor.

## 3. One enlarged living class does not fit the primitive rank

Suppose there is at most one enlarged class whose
pooled \(b\)-weight is nonzero and that does not
contain the actual origin. Project physically off
\(T\) and all the other zero-pooled classes except
the class of the origin. Call this projection
\(\Pi\), and put \(h=\dim\mathcal H\). Thus
\(\Pi\mathcal H=0\). For a scalar polynomial input
anchored at zero, the values on the discarded part
can be written using \(\mathcal H\) and **at most
one additional uniform class indicator**:
dead-class scalar reads are in \(\mathcal H\)
by its construction, an enlarged origin class
has no scalar input by its zero clock, and the
only further class with a live uniform value
is the possible one paid separately. This uses
only the uniform scalar read on each discarded
fibre, not its individual physical axes.

Let \(C_{\rm extra}\) denote that optional
one-dimensional carrier. Since \(AF_7\subseteq F_8\),
\[
 \dim \Pi(F_8+A\mathcal H+A C_{\rm extra})
                         \le (9-h)+(h-7)+1=3 .                 \tag{1}
\]
There are at least eight distinct nonzero numerical
\(b\)-pools by the ordinary paid scalar Gram (an
at-most-seven pool hull contradicts its own first
moments). The projection removes at most two
distinct such numerical labels: the possible one
enlarged nonorigin living class and the possible
enlarged origin class. Thus at least four nonanchor
labels still occur at retained physical rows.

Now choose the first four **first occurrences**
of distinct nonzero retained forward clocks.
An input polynomial given by the hull of \(0\)
and the first three such clocks times any cubic
vanishes on every earlier retained row at each
selected receiver. All other earlier scalar reads
come from the same actual discarded-carrier vector
in \(\mathcal H+C_{\rm extra}\). The
[paid primitive law](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
puts its scalar primitive difference in \(F_8\),
since the input degree is at most seven.
Thus the four primitive reads belong to the
rank-three image (1). The
[confluent four-receiver proof](../erk16-width25-zero-fifth-four-literal-receivers/README.md)
shows their rank is four: a kernel primitive of
degree at most eight would have a simple anchored
root and the four distinct double roots given
by the input and output evaluations.
This contradicts (1).

In particular, with seven original seed labels
the signed-pool minimum gives \(m\ge14\); at
\(m=14\) there is no enlarged fibre, and at \(m=15\)
there is at most one. Both are excluded, as is
any larger configuration with at most one
nonorigin enlarged living fibre. The proof leaves
two or more such fibres as a separate residual
and does not give an unrestricted width floor.
