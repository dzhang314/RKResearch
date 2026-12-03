# Width 25: positive fifth-fit rank is impossible in the original codimension-two band

Let \(K\) be a field with \(16!\ne0\). Suppose an original strict
explicit width-25 tableau has ordinary order sixteen. Grades are
rooted size minus one. With \(o,t\) its physical origin and terminal,
set \(c=A\mathbf1,\ y=1-c,\ N=A^T,\ d=2N(yb)-y^2b\) and
\(S=\{y_i:d_i\ne0\}\). Assume precisely the original band and
relative rank hypotheses
\[
 b_t\ne0,\quad c_t=1,\quad d_t=0,\quad |S|\ge8,\qquad
 E_8^\perp=d\,K[X]_{\le5}(y),\qquad
                     \dim E_8=\dim E_7+2 .
\]
The actual fifth-grade fit maps \(w\in F_5\) to its unique
\(dw=dQ(y)\), \(ybw=dP(y)\), with \(\deg Q\le5,\deg P\le4\).
Its rank must be **zero**, if this original chart occurs at all.
The proof below excludes positive rank in every paid field. It
does not exclude the rank-zero chart or earn the full annihilator
or the codimension-two step. It is a written scoped result with
exact arithmetic, not a new numeric stage-count lower bound.

## 1. Any positive fit rank is one or two

Write \(r\) for the rank of the fifth-grade fit, \(m\) for the
number of physical \(d\ne0\) rows, and \(h\) for the size of the
blind set \(G=\{i\notin\{o,t\}:d_i=0,\ y_ib_i=0\}\).
The blind carrier \(\mathcal H\) consists of columns supported on
\(G\cup\{t\}\) and of zero \(b\)-mass; it has rank \(h\).
The [rank-one ingress](../erk16-width25-codim-two-rank-one/README.md)
proves, independently of that branch's rank-one assumption, that
the fit kernel is \(F_5\cap\mathcal H\) and that \(m\ge15\), with
\(m\ge16\) if \(|S|\le14\). The
[actual paid fifth-rank bound](../erk-native-paid-fifth-surplus/README.md)
gives \(h+r\ge f_5\ge5\).
The fit is injective after projection onto its first polynomial:
if \(Q=0\), the pure column lies in the carrier and \(P=0\).

For any two pairs the cross product \(Q_1P_2-Q_2P_1\) vanishes
on the original seed labels. This follows by evaluating their
two actual fits on a physical \(d_i\ne0\) at each seed label.
With \(|S|\ge10\), degree at most nine already forces the
identity. Here is a paid replacement for the smaller seed count.

If \(|S|\le14\), the signed seed pool vanishes at every label in
\(S\), by the paid Lagrange test (multiplier degree at most
thirteen). There are at least eight nonzero signed \(yb\)-pool
labels by the same anchored \(X\)-Cauchy test as in §3 of the
[reflected-rank reduction](../erk16-paid-reflected-rank-small-band-jacobi/README.md).
At most \(24-m-h\) of these labels receive a nonzero physical
\(yb\) contribution off the seed, because those contributing
rows are disjoint from the \(m\) seed rows, \(h\) blind rows
and the terminal. At each of the remaining at least
\(m+h-16\ge h\) nonzero pool labels, all nonzero \(yb\)
contributors are on the seed. Summing the two fit evaluations
there gives \(Q\) times the nonzero \(yb\) pool equal to
\(P\) times the zero \(d\) pool. Thus \(Q\) vanishes there for
every fit. Each label has at least one physical \(d_i\ne0\)
and at that row the two fit equations show \(P\) also vanishes.
These are at least \(h\) common distinct roots of **both**
polynomials, not a count of physical seed rows.

If \(h\ge2\), the cross product has two of these roots with
multiplicity at least two. Counting the other seed roots
once, it has at least \(|S|+2\ge10\) roots with multiplicity
and is identically zero. If \(h=1\), then \(r\ge4\).
Three linear coefficient kills give a nonzero pair with
\(\deg Q\le3,\deg P\le3\): kill the degree-five and degree-four
coefficients of \(Q\) and the degree-four coefficient of \(P\).
Its cross product with *each* other pair has degree at most
eight, and at least \(|S|+1\ge9\) roots with multiplicity.
Again it is identically zero. A single nonzero pair suffices
to fix a shared ratio. If \(h=0\), then \(r\ge5\), so four
direct coefficient kills give a nonzero degree-three/two
pair. The latter is impossible by the all-paid cubic
two-stop argument of §§3–4 of the
[field-paid physical ingress](../erk16-paid-physical-weak-ingress/README.md).
That argument only uses the original full band and original
size-sixteen costs and does not need the width-24 census.

Whenever all pairs have a common ratio, reduce one nonzero
pair to coprime \((U,W)\) and write each pair uniquely as
\((UH,WH)\). If all \(P\) vanish, use \((1,0)\).
The multiplier space has dimension \(r\). Let \(j\) be
its largest possible degree. Killing its top two coefficients
in dimension at least three produces a nonzero degree-three/two
pair, again impossible. In dimension two one top coefficient
kill produces a nonzero degree-four/three pair. Applying this
to the cases above, \(r\le2\). If \(r=1\) use the separate
[width-25 rank-one exit](../erk16-width25-codim-two-rank-one/README.md).
Hence suppose \(r=2\) and fix the just-earned actual nonzero
degree-four/three pair, from some \(w\in F_5\).

## 2. The rank-two physical and scalar reductions

Let \(V=ybQ(y)-dP(y)\) be the true contrast of that pair.
Its nonzero physical entries again are disjoint from the
seed, blind and terminal sets. By the paid degree-four/three
Cauchy test in §4 of the rank reduction, there are at least
four distinct numerical contrast clocks. Since \(r=2\)
implies \(h\ge3\), the physical count
\(m+h+|\operatorname{supp}V|+1\le25\) leaves at most six
physical contrast rows. Take \(v=4,5,6\) to be the number
of their distinct numerical labels, and \(M\) to be the label
set.

The rank-two quotient, exact grid, dead-origin exclusion and
three reverse stops in §1 of the width-25 rank-one proof
use the full original annihilator and the numerical relative
dimension, not fit rank. They apply to this actual pair.
Thus all nonorigin contrast clocks are Jacobi roots, and if
the origin is not a contrast, \(Q(1)=0\).
With \(Z\) the degree-\(v\) hull on \(M\), use the
original moment multipliers \(ZX^j,\ 0\le j\le10-v\).
The costs are \(4+10+2\le16\), \(3+10+3\le16\).
The corresponding \(XQZX^j\) have degree at most fifteen.
The paid nine-clock quadrature and the same isolation as
in that proof give the same nodal factor \(Q_0\), of degree
\(8-v\), as its formula (2). All original zero/one terms
are killed in exactly the same way.

The four-label scalar case is a special case of the
already checked [rank-one four-label scalar replay](../erk16-paid-reflected-rank-one-full-band/README.md).
That replay excludes any degree-at-most-five \(Q\) of
the earned factor shape with the three actual reverse reads.
It requires a last active clock and a previous different
clock but not that the physical rows are all different.
In particular it also applies to this degree-at-most-four
\(Q\). For five labels, \(Q=Q_0(\alpha+\beta X)\) with
\((\alpha,\beta)\ne(0,0)\). The three reverse reads suffice;
they give three rows on this two-column system. A repeated
physical row is allowed: the second stop refers to the
latest different physical clock and its mask kills each of
the later copies. The other labels can be ordered arbitrarily
in the finite enumeration, because these tests depend
only on the set and those last two distinct clocks.

For six labels, all six physical rows are distinct and the
physical count forces \(m=15,\ h=3\), with every original
row accounted for. It forces \(f_5=5\) because \(r=2\).
Thus \(\mathcal H\subseteq F_5\). For the chosen actual
quartic/tertiary fit, construct the true compensated column
\(\theta=Q(1-c)-w-g\in E_5\), choosing \(g\in\mathcal H\)
to match the three blind values. It has support precisely
on the six original contrasts, with a possible additional
terminal value. This follows from the two original fits
and disjoint physical count as in §2 of the preceding
rank-one packet. The correction to the forward primitive
\(A(\theta R(y))\) for \(\deg R\le1\) is actually in \(F_7\).
Every \(F_7\) vector is zero on all live zero-seed rows by
the \(e_i-\lambda_i e_t\) quotient and the physical
\(b\)-product test of original size sixteen.

Consequently the same first forward reads hold:
if the origin is not in contrast, use \(R=1,Y\) at the
physical first contrast with reflected clock \(c_\ast\);
if the origin is a contrast, use \(R=Y-1\) at the first
nonorigin contrast to kill the only earlier supported row.
The scalar values are the genuine
\(\int_{c_\ast}^{1}R(Y)Q(Y)\,dY=0\).
Terminal support enters none of these earlier physical
reads. The true six-label scalar is now
\(Q=Q_0(\alpha+\beta X+\gamma X^2)\) with nonzero
coefficient vector, so the three reverse and one or
two forward rows have rank less than three.

## 3. Exact ranks in the five- and six-label systems

The replay uses the same finite free degree-48 Jacobi tower
and signed-permutation labels as the pinned width-24
scalar proof. It evaluates the minors on the earned
\(Q_0\) and its first one or two polynomial multiples.
In the five-label case the minors are \(2\)-by-\(2\)
of the three reverse rows. In the six-label case they
are \(3\)-by-\(3\) of the three reverse rows followed by
the actual forward rows. A genuine vanishing minor makes
its original paid-localized norm zero after specialization.
The norm uses the same monic tower, so there is no
characteristic-zero assumption in this implication.

The origin, when present, is physically first and has
clock \(1\), not one of the seven interior Jacobi nodes.
The five-label replay only uses the final two distinct
physical clocks, so its interior ordered list includes
all possibilities with repeats even though the labels
in the list are distinct. The six-label replay uses the
physical order, and every listed label occurs on just one
original physical contrast row. The exact coverage is:

| Numerical labels | Origin in contrast? | Interior ordered lists | Orbits |
|---:|:---:|---:|---:|
| 5 | yes | 840 | 25 |
| 5 | no | 2520 | 60 |
| 6 | yes | 2520 | 60 |
| 6 | no | 5040 | 105 |

In each orbit the relevant two, three or four norm
numerators have gcd one after stripping paid primes.
Their denominators are paid units; the replay checks each.
The direct \(48\)-by-\(48\) multiplication determinant
is checked for every used norm at the first orbit of
each family. No remaining prime or chronological exception
occurs in the positive-rank chart.

Run with python-flint and the pinned sibling
width-24 scalar packet:

    python3 replay.py
