# Exact ninth first contrast: an actual eighth-grade read and a Radau origin gate

Assume the
[first-leakage chart](../erk16-width25-seven-seeds-rank-four-first-leak-required/README.md):
an original 25-stage explicit order-sixteen tableau in
characteristic zero or \(103\), with \(f_7=7,\ f_8=10\)
in rooted grades, seven reflected seed labels, original
blind rank four, six true contrast labels, nine signed
nonzero \(yb\)-pools, and the physical origin in contrast.
Suppose the first nonorigin true contrast is at physical
stage nine; write \(u\ne0\) for its forward clock.

Then the actual pure \(F_8\) column \(AC^3w\) has nonzero
read at this original receiver, where \(w\) is the
literal \(F_4\) fit lift. Additionally, in the two-site
leakage arm, if the sum of the two literal leaking
axes belongs to the original kernel \(U\), the actual
origin tap is \(u/16\) and the first fit satisfies the
specific scalar equation in Section 3. This is not an
exclusion of exact stage nine or of the remaining chart.

## 1. The literal four moment providers

By the first-leak theorem all physical leakage sources
and three distinct active seed provider classes must
precede the first contrast. There are exactly eight
earlier physical rows here: the origin, three singleton
axes and one leaking site with three seed providers,
or the origin, the two axes at stages two and three
and two leaking sites with three seed providers.
There is no extra earlier row or repeated seed provider.

Write \(a_1,a_2,a_3\) for the three actual forward
seed-provider clocks. The common leakage clock
\(\lambda\) is different from all three by the
[physical kernel proof](../erk16-width25-seven-seeds-rank-four-six-physical-leak/README.md).
For \(k=0,1,2\) the original \(AC^k w\) has zero
read at \(u\), since it is in \(F_7\). Group these
moments by the three physical seed providers and
the one leakage clock, without merging any rows.
The axis columns have zero taps there because
\(AU\subset F_5\) has zero read, and the origin
has \(w=0\). This gives a vector of four weighted
taps on \((a_1,a_2,a_3,\lambda)\) with its first
three monomial moments zero. Its coefficient at
\(\lambda\) is \(\tau_u\ell(w_{\mathcal H})\ne0\),
by the genuine first leakage and the physical
quotient calculation. The fourth Vandermonde
moment therefore cannot be zero. This is precisely
the original \(AC^3w\) read, of grade eight.

## 2. In the cancelling two-site arm the origin tap is earned

Let \(i,j\) be the two original leaking blind positions.
They share the clock \(\lambda\).
If \(e_i+e_j\in U\), then the actual high receiver
annihilates that column, giving \(A_{u,i}+A_{u,j}=0\).
This is a literal cancellation of their ordinary
scalar taps, not cancellation of their individual
leaking \(w\)-reads. It also allows the case
\(\lambda=1\); no separate assertion about either
output weight is necessary. With the two literal
axis taps zero, the remaining numerical scalar
donors at \(u\) are just \(0,a_1,a_2,a_3\).
All monomial row moments through degree six are
exact integrals on \([0,u]\), since this receiver
has all \(F_7\) pure reads zero.

These four labels must be distinct and their
effective taps nonzero. If at most three distinct
labels carried nonzero taps, their monic hull \(M\)
of degree \(d\le3\) would have zero integrals
against all powers through degree \(d\), since
the products vanish on the donor support and have
degree at most six. The scaled Cauchy Gram is
invertible over each allowed field, contrary to
the nonzero monic hull. In particular none of the
three seed-provider clocks equals zero, so there
is no other physical zero-clock contribution
to the origin's actual scalar tap.

Rescale the row by the nonzero \(u\).
The monic polynomial on \(a_1/u,a_2/u,a_3/u\)
is the cubic \(P\) orthogonal for weight \(X\)
through degree two: multiply its zero donor
reads by \(X,X^2,X^3\), which also kill the
original zero donor. Paid Cauchy uniqueness gives
\[
             P(X)=X^3-\frac{12}{7}X^2
                         +\frac67X-\frac4{35}.
\]
The polynomial \(P^2\) is still of degree six
and kills all three proper providers. Its exact
row read is \(A_{u,o}P(0)^2=u\int_0^1P^2\).
The rational replay gives these last two factors
as \(16/1225\) and \(1/1225\), so the original
tap is \(A_{u,o}=u/16\).
No ordering or positivity is used.

## 3. The new first primitive

Write \(q(X)=Q(1-X)\) for the actual fit,
\(\theta=q(c)-w\), and \(D_k=I_{0,u}(X^kq)\).
For the multiplier \(X-\lambda\), the primitive
correction lies in \(F_7\) and vanishes at \(u\):
it uses the same genuine \(F_4\) lift and a
polynomial of degree at most five. This multiplier
kills both actual leakage source positions. The
other blind axes have zero taps and the original
seed reads of \(\theta\) are zero. There is no
earlier nonorigin true contrast.
The original origin is the only remaining source;
it has \(\theta_o=q(0)\) and actual tap \(u/16\).
Thus
\[
            D_1-\lambda D_0=-\lambda\,\frac{u}{16}\,q(0).
\]
The two unmasked actual forward ports already give
\(D_2=\lambda D_1\) and \(D_1\ne0\).
The following additional scalar gate is therefore
necessary in this exact physical cell:
\[
               D_1^2-D_2\bigl(D_0-uq(0)/16\bigr)=0 .
\]
It does not follow by silently assuming a zero
origin tap, and no claim is made that this gate
alone closes the cell.

Run the standalone rational cubic and weight check
with Python and python-flint:

    python3 replay.py
