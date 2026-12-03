# One live extra clock: the literal rank-nine zero first polynomial is impossible

Let an original strictly explicit width-25 tableau have ordinary
rooted order sixteen over a field with \(16!\ne0\). Use original
rooted grades (size minus one), \(c=A\mathbf1,\ Y=\operatorname{diag}(y)\)
with \(y=1-c\), and \(N=A^T\). Suppose \(f_8=9,\ e_t\in E_8\),
\(s=Nb-yb=0\), and \(d=2N(yb)-y^2b\) has exactly seven
numerical seed labels. Put
\[
 D_6=dK[Y]_{\le5}(y),\qquad
 E_8^\perp=D_6+K\ell,\qquad
 S_0=\{i:d_i=0\},\quad J=\{i\in S_0:y_i b_i\ne0\}.
\]
Suppose \(\ell|_{S_0}\ne0\) and is supported on one numerical
clock \(\xi\) wholly inside \(J\). Then \(dw\in D_6\) on
\(F_5\), and the first polynomial map \(dw=dQ_w(y)\) is not
identically zero. No hypothesis on the reverse flag rank beyond
the stated band, or on any second polynomial fit, is needed.
This excludes the **zero first polynomial**, not the entire
one-clock extra-row chart.

## 1. The live cluster has at most three physical sites

The [rank-nine census](../erk16-width25-eighth-nine-backward-census/README.md)
gives \(b_t\ne0,\ y_t=d_t=0,\ D_6\subseteq L_6\subseteq E_8^\perp\),
and \(\dim E_8^\perp=7\). The
[literal double rank jump](../erk-written-even-literal-all-fields/README.md)
applied to the live \(e_t\in E_8\) and ordinary paid pure
growth give \(f_5=5,f_6=6,f_7=7\).
The [outgoing Hermite gain](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean)
gives the actual clock equalities \(F_6=F_5+CF_5\) and
\(F_7=F_6+CF_6\), where \(C=\operatorname{diag}(c)\).

The actual product \(dw\) for \(w\in F_5\) annihilates \(E_8\)
at size \(5+8+3=16\), by the
[paid product calculation](../erk16-width25-eighth-nine-compensated-zero-fit/README.md).
It vanishes offseed; the extra row does not, so \(dw\in D_6\).
The seven distinct seed labels uniquely give the degree-five
first polynomial \(Q_w\).

For any \(w\in F_7\), \(bw\in E_8^\perp\) at size
\(7+8+1=16\); hence on \(S_0\) there is a scalar
\(\lambda(w)\) such that
\[
                        (bw)|_{S_0}=\lambda(w)\ell|_{S_0}.      \tag{1}
\]
The terminal weight and literal axis give \(w_t=0\) here.
At a live zero-seed site outside the support of the extra
row, (1) gives the actual \(w_i=0\).

Let \(\Theta\) be the original seven physical signed seed
fibre map. Its rows kill \(E_7\) by paid degree-six Lagrange
interpolation and kill all scalar polynomial columns by the
zero signed \(d\)-pools. Their span contains \(D_6\) and meets
\(E_8^\perp\) exactly there, since the extra direction is
not seed-supported. Therefore \(\Theta\) has rank one on
\(F_8\), and
\[
 W=F_7+CF_7=F_8\cap\ker\Theta,\qquad \dim W=8 .
\]
Indeed the clock mark remains in the fibre kernel, and the
paid outgoing Hermite gain prevents \(F_7\) from being
invariant. This uses the fibre kernel rank even though
the present \(W\) need not vanish on the whole of \(J\).

Write \(J_\xi=\{i\in J:y_i=\xi\}\) for the entire physical
live cluster at that clock, including any sites where
\(\ell_i=0\). On \(J_\xi\), (1) gives rank at most one
for \(F_7\), and marking by the common clock keeps that
bound on \(W\). Every \(z\) supported on \(J_\xi\) with
\(\ell(z)=0\) belongs to \(E_8\cap\ker\Theta\), so its
restriction is a sum of a constant scalar read and a
\(W\)-read. The hyperplane of supported such columns
therefore has dimension at most two on this cluster:
\[
                                |J_\xi|-1\le2 .                 \tag{2}
\]
This counts physical sites; it does not merge them.

## 2. At zero first fit the only live read earns one pure cluster column

Suppose \(Q_w=0\) on the whole \(F_5\). Then all its seed
reads vanish, and the single clock advances keep \(F_7\)
zero on those original seeds. Let \(G=S_0\setminus(J\cup\{o,t\})\)
and let \(\mathcal H\) be the compensated zero-mass
carrier on \(G\cup\{t\}\) with dimension \(h=|G|\).
It is clock-stable, with generators
\(e_g-(b_g/b_t)e_t\). The genuine origin is anchored zero
on all pure columns. If \(\lambda|_{F_5}=0\), both clock
advances keep \(F_7\) zero on \(J\), so \(F_7\subseteq\mathcal H\).

Otherwise take an actual \(w\in F_5\) with \(\lambda(w)\ne0\)
and put \(M=\operatorname{supp}(\ell|_{S_0})\subseteq J_\xi\).
At each \(i\in M\), \(w_i\ne0\), and no such row is the
origin by the pure anchor. Every nonzero \(b_i w_i^k\),
\(k=1,2,3\), is supported on \(M\): seed reads vanish, and
(1) says all other offseed sites with \(b_i\ne0\) have
zero \(w_i\). The three genuine pure products give
\[
                          \sum_{i\in M} b_i w_i^k=0
                                   \qquad(k=1,2,3).             \tag{3}
\]
The highest grade is \(3\cdot5=15\), so these are all paid.
By (2) there are at most three different nonzero values of
\(w_i\) on \(M\). The powers beginning at one give an
invertible Vandermonde system on those distinct values
(after taking out their nonzero linear factors). Each of
their pooled \(b_i\) masses is zero. Each pool needs at
least two physical rows because every \(b_i\ne0\) in \(M\).
As \(|M|\le3\), there is only one nonzero value of \(w_i\)
there and the whole group has zero mass. By (1) the extra
entries on \(M\) are therefore proportional to those
original output weights.

Consequently \(z=\sum_{i\in M}e_i\) is an actual \(E_8\)
column: it has no seed read, and \(\ell(z)=0\) by its
zero mass and the last comparison. Its genuine origin
read is zero and all its ordinary moments are zero,
because it is supported on a common clock with zero
signed mass. Its scalar model in \(E_8\) therefore
vanishes by the paid anchored Cauchy test, so \(z\in F_8\).
It is a common clock eigenvector with disjoint support
from \(\mathcal H\). Every actual \(F_7\) column has a
constant read on \(M\), by (1), and no other offseed
live read. After subtracting its multiple of \(z\) it
has zero seed read, zero origin read, zero \(J\)-reads
and zero mass, hence is in \(\mathcal H\). This earns
\(F_7\subseteq\mathcal H+Kz\), not independent coordinate
axes on the signed cluster.

## 3. The primitive rank debits the cluster only once

In the \(\lambda=0\) case omit \(M,z\) and put
\(\mathcal H'=\mathcal H\); in the active case put
\(\mathcal H'=\mathcal H+Kz\). Write \(\epsilon=0,1\)
respectively, so \(\dim\mathcal H'=h+\epsilon\).
In both cases \(F_7\subseteq\mathcal H'\).
As before, \(\mathcal H\) annihilates \(D_6\), so
\(\mathcal H\cap E_8\) has dimension at least \(h-1\)
and is pure by the anchored weighted Cauchy test.
In the active case the disjoint \(z\in F_8\) adds a
genuine pure dimension. Hence
\(\dim(\mathcal H'\cap F_8)\ge h-1+\epsilon\).

Project off the original blind positions, the actual
terminal and, only in the active case, the physical
support of \(z\). The projected rank of \(F_8+A\mathcal H'\)
is at most
\[
                    9-(h-1+\epsilon)+(h+\epsilon)-7=3,
\]
since \(AF_7\subseteq F_8\).
For scalar sampled inputs, the discarded cluster always
has a single common value, so it costs only the one
actual column \(z\); arbitrary discarded blind reads
are compensated via \(Ae_t=0\) as in the
[original physical mask debit](../erk16-width25-eighth-nine-compensated-zero-fit/README.md).
No equality of the individual cluster columns of \(A\)
is claimed or used.

All seven original seed labels and the physical origin
survive in this projection. Use the first four
nonanchor first occurrences within those retained rows
and any other retained rows. At each such receiver the
polynomial with roots at the anchor and the first three
measured labels, times any cubic, has all earlier
retained input reads zero. Thus its actual primitive
reads at all four receivers lie in the rank-three
space just bounded. The [confluent primitive proof](../erk16-width25-zero-fifth-four-literal-receivers/README.md)
makes their rank four: a kernel primitive would have
four double roots and the anchor, beyond its degree
at most eight. This contradiction completes the
zero-first-polynomial exclusion, without a second
fit, reverse port, sign, or compiler hypothesis.
