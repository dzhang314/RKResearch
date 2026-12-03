# Exact seven seed labels: the saturated positive fit with nonzero partner

Let an original strictly explicit 25-stage tableau have ordinary
order sixteen over a field \(K\) with \(16!\ne0\).
Write \(F_j,E_j\) for its pure and full spaces at rooted grade \(j\)
(size minus one), \(f_j=\dim F_j\), \(c=A\mathbf1,\ y=1-c\),
\(d=2A^{\mathsf T}(yb)-y^2b\), and \(o,t\) for its physical origin
and terminal. Let \(m=|\operatorname{supp}d|\), \(S=\{y_i:d_i\ne0\}\),
and \(h\) be the original compensated nonorigin blind rank.
Assume \(f_6=6,\ f_7\in\{7,8\},\ f_8=10\), exactly seven
numerical seed labels, and \(m+h=19\). Suppose the actual fifth
fit has positive rank, and the actual base pair \((Q_\ast,P_\ast)\)
of degrees at most \((4,3)\) has \(P_\ast\ne0\).
This chart is impossible over every paid field.
It includes \(m=14,h=5\) and \(m=15,h=4\) with that partner
guard, without assuming the original seed rows are distinct.
It does not exclude the zero-partner saturated chart or the
nonsaturated positive cases.

## 1. The original numerical pools earn the missing fixed grid

The [lower-middle census](../erk16-width25-full-eighth-lower-middle-census/README.md),
Sections 1 and 3, gives the live zero-seed unit-clock terminal
and the exact original \(E_8^\perp=dK[Y]_{\le5}(y)\).
It also earns \(f_5=5\), actual fifth fit rank two under the
positive-fit hypothesis, and the stated genuine base pair:
\[
          dw=dQ_\ast(y),\qquad ybw=dP_\ast(y)\quad(w\in F_5).
\]
Its contrast \(V=ybQ_\ast(y)-dP_\ast(y)\) has at least five
numerical labels, and its original physical rows do not
intersect the seed, nonorigin blind or terminal sets.
Thus \(m+h=19\) gives exactly five physical contrasts at
distinct clocks, and every original physical row is
accounted for. In particular the physical origin is seed
or a true contrast.

At each of the seven seed labels the signed \(d\)-pool is zero
by the original Lagrange test of degree six. Define a *nonzero
\(yb\)-pool label* by \(\sum_{i:y_i=a}y_i b_i\ne0\).
There are at least eight of them: otherwise their monic
numerical hull of degree at most seven obeys the eight
\(Y\)-weighted moments of the paid anchored Cauchy Gram,
a contradiction. At most five of these labels can receive
a nonzero off-seed \(yb\) contribution, because all such
physical rows are original contrasts by the saturated count;
the terminal and blind rows contribute zero.

At a remaining nonzero pool label the sum is entirely from
seed rows. Sum the true pointwise seed relation
\(y_i b_i Q_\ast(y_i)=d_iP_\ast(y_i)\) there.
The zero \(d\)-pool gives \(Q_\ast(a)=0\), and any true seed
site at that label then gives \(P_\ast(a)=0\). Since
\(P_\ast\ne0\) and \(\deg P_\ast\le3\), there are at most
three such seed-only nonzero pool labels. Equality therefore
holds throughout the eight-label count: the five distinct
contrast labels \(M\) are nonzero \(yb\)-pool labels, and
there are exactly three further nonzero pool labels \(J\).
These are exactly the distinct roots of \(P_\ast\), and all
are roots of \(Q_\ast\). This counts numerical labels, not
the number of rows in a seed fibre.

The reflected label \(1\) is one of these eight labels.
If the physical origin is in contrast this is immediate
from \(y_o=1\). Otherwise it is seed, so its actual pure
value \(w_o=0\) gives \(Q_\ast(1)=P_\ast(1)=0\);
the three elements of \(J\) exhaust the roots of the
nonzero \(P_\ast\), so \(1\in J\). Let \(B\) be the monic
hull of these eight labels. The original \(yb\) moments
give \(I_{0,1}(Y B(Y)Y^j)=0\) for \(0\le j\le6\), at
scalar degree at most fifteen. Writing \(B=(Y-1)D\),
the monic degree-seven \(D\) is therefore the same Jacobi
polynomial characterized by the seven zero
\(Y(1-Y)\)-weighted moments. Uniqueness, with all
needed denominators paid, is the beta Gram of the
[pinned fixed grid](../erk16-paid-reflected-rank-one-quotient-grid/README.md),
Section 4. The seven internal roots are distinct and
outside \(\{0,1\}\) here, because they were earned as
distinct nonzero \(yb\)-pool labels other than \(1\).
No order on the field or weight sign is used.

## 2. The same five-label scalar exit, on genuine reverse stops

The three missing labels \(J\) are exactly the internal
Jacobi roots not in \(M\), together with the endpoint \(1\)
if \(1\notin M\). Therefore the actual \(Q_\ast\) is the
degree-three nodal factor on \(J\) times a nonzero affine
polynomial (including a constant), exactly as in the
[five-label scalar rank check](../erk16-width25-codim-two-positive-fit-rank/README.md),
Sections 2–3. This factor is earned by the original pools
rather than by that packet's codimension-two quotient.

For the original latest contrast with reflected clock \(a\),
strictness gives both unmasked primitive tests at \(a\);
at the previous contrast with clock \(b\ne a\), use the
mask \(Y-a\). The
[full-\(E_8\) physical reverse identity](../erk16-paid-physical-weak-ingress/README.md),
Section 3, applies to all three:
\[
             I_{0,a}(YQ_\ast)=I_{0,a}(Y^2Q_\ast)
                         =I_{0,b}\bigl(Y(Y-a)Q_\ast\bigr)=0 .
\]
The separate reverse degree bounds are
\(\deg(YRQ_\ast)\le6,\ \deg(RP_\ast)\le4\).
All three receivers are actual \(d=0\) live contrast rows
(the first two tests use the same receiver).
When \(1\in M\), the physical origin is the distinct first
contrast, so the last two are internal. When \(1\notin M\),
all five labels are internal. These are exactly the two
five-label finite Jacobi families of the pinned check.
Its three-row minors exclude the nonzero affine quotient
over every paid field. This step uses no forward blind-tap
hypothesis or assumption that \(\mathcal H\subseteq F_4\).

This is a written transfer of the pinned exact arithmetic,
not a new compiled Lean endpoint or numerical stage floor.
The condition \(P_\ast\ne0\) is essential to the current
pool count: a zero partner allows as many as four
seed-only numerical roots of \(Q_\ast\).
