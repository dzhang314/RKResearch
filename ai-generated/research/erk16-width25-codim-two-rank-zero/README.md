# Width 25: no characteristic-zero tableau in the full codimension-two quadratic band

Let \(K\) be a coefficient field with \(16!\ne0\). Suppose a
strictly explicit original width-25 tableau has ordinary order
sixteen. Grades are rooted size minus one. Write \(o,t\) for the
first and last physical rows, \(c=A\mathbf1,\ y=1-c,\ N=A^T\),
\(d=2N(yb)-y^2b\), and \(S=\{y_i:d_i\ne0\}\).
Assume exactly the following original unprojected hypotheses:
\[
b_t\ne0,\quad c_t=1,\quad d_t=0,\quad |S|\ge8,\qquad
E_8^\perp=d\,K[X]_{\le5}(y),\qquad \dim E_8=\dim E_7+2 .
\]
There is **no such tableau in characteristic zero**. Positive
fifth-grade fit ranks were excluded in the
[separate all-paid packet](../erk16-width25-codim-two-positive-fit-rank/README.md).
Here we treat the original rank-zero fit. All steps below hold in
every paid field except the last scalar termination at the clearly
identified two-contrast residual. No claim is made for the other
annihilators or relative ranks, or for width 25 in general.

## 1. The literal low quotient, with no repeat assumption

The full weighted band has rank six by the eight seed labels,
so \(\dim E_8=19,\ \dim E_7=17\). The actual paid separation
through grade seven, and the even midpoint rank formula at grade
eight, give \(f_7=\dim F_7=9,\ f_8=10\). The original row
\(\ell=dy^6\) annihilates \(E_7\) at cost \(7+6+3=16\),
and does not annihilate \(E_8\), since its weighted polynomial
cannot equal a degree-at-most-five polynomial on at least eight
different seed labels.

Let \(U_0\) be the coordinate subspace supported on the original
\(d=0\) rows. Its axes lie in \(E_8\) by the full annihilator, and
\(\ell\) kills every one of them. Thus the image of \(U_0\) in
\(E_8/E_7\) is inside the kernel line of \(\ell\) there. It is
exactly that line because its original \(e_t\) is outside \(E_7\)
by the paid live clock-one endpoint theorem. This selects, for
each actual \(d_i=0\), a scalar \(\lambda_i\) with
\[
                             e_i-\lambda_i e_t\in E_7.        \tag{1}
\]
In particular \(\dim(U_0\cap E_7)=\dim U_0-1\).
These are actual physical coordinate statements, not pooled reads.

For any \(f\in F_7\) the original paid product \(b^T(f\odot
e_i)=0\) holds at each \(d_i=0\), since \(e_i\in E_8\) and the
ordinary cost is \(7+8+1=16\). Thus every \(F_7\) vector is
zero at every live zero-seed coordinate. The pure containment
\(CF_7\subseteq F_8\) is the actual clock advance. If \(F_7\)
were clock-invariant, the paid outgoing gain from grade seven
would give \(f_8\ge f_7+4\), against \(f_8=f_7+1\).
Therefore
\[
                           F_8=F_7+CF_7                       \tag{2}
\]
by containment and the one-dimensional increment. Consequently
**both** \(F_7\) and \(F_8\) vanish at every physical live
zero-seed coordinate.

In particular, there are **no two different physical live
zero-seed nonunit rows at the same clock**. Suppose such \(i,j\)
have \(c_i=c_j\ne1\). In (1) for \(i\), the genuine \(E_7\)
column has a scalar model of degree at most seven, with
its correction in \(F_7\). The correction vanishes at both
rows by the paid product just proved. Since neither row is
\(t\), its original values are 1 at \(i\) and 0 at \(j\),
contrary to the same model clock. This argument does not
factor or identify coordinates. The replay below deliberately
keeps a redundant repeated-clock case.

Let \(T=\{i:d_i\ne0\}\), \(m=|T|\), let
\(G=\{i\notin\{o,t\}:d_i=0,\ y_ib_i=0\}\), and let
\(\mathcal H\) consist of columns supported on \(G\cup\{t\}\)
with zero \(b\)-mass. Its dimension \(h=|G|\) follows by
terminal compensation. It is clock-invariant since every
nonzero weight on that support sits at clock one. Every
\(g\in\mathcal H\) belongs to \(U_0\) and can be corrected
by \(\lambda e_t\) to lie in \(E_7\) by (1). Its eight
constant probes at powers zero through seven are then
\(-\lambda b_t\), because the probes of \(g\) are zero.
Its degree-at-most-seven model is anchored at zero, since
its pure correction and both physical terms vanish at the
origin. The paid constant Cauchy test forces that model
and \(\lambda b_t\) to vanish. Thus \(\mathcal H\subseteq F_7\).
Its clockwise invariance and the same paid outgoing gain
at grade seven now give \(h+4\le f_8=10\).

## 2. Earned sextic/quintic sixth-grade fits

The known rank-zero fifth fit means \(F_5\subseteq\mathcal H\);
the paid order-ten-or-higher fifth-rank result gives
\(f_5\ge5\). Thus \(h=5\) or \(6\).
The physical seed census gives \(m\ge15\), and \(m\ge16\) if
\(|S|\le14\), exactly as in the width-25 positive-rank proof.
The original \(F_6\) cannot be wholly blind: if it were,
the actual \(AF_5\) and all forward primitive defects through
grade six lie in the invariant target \(\mathcal H\), and the
paid incoming gain costs \(h\ge f_5+3\ge8\). The failed
blocks are supplied by the nonzero forward seed clocks,
at least seven distinct labels, all zero in \(\mathcal H\).

By (1), restriction of \(E_7\) to the physical seed \(T\)
has rank \(17-(25-m-1)=m-7\). Its annihilating rows
supported on \(T\) have dimension seven. They contain
\(dK[X]_{\le6}(y)\) by the original payments, and these are
seven independent vectors. Thus they are exactly this band.

For \(w\in F_6\), the rows \(dw,ybw,y^2bw\) annihilate
\(E_7\). The first uses the genuine numerical product at
grade \(6+7=13\), paired with \(d\); the others are true
pure output products through grade fifteen. The last two
rows are zero off \(T\) because of the original live-site
\(F_7\) vanishing in §1. Fit all three on the dimension-seven
band. Comparing the last fit to \(Y\) times the second
on at least eight seed labels refunds one degree, giving
the true original identities
\[
              dw=dQ(y),\qquad ybw=dP(y),\qquad
                    \deg Q\le6,\quad\deg P\le5.               \tag{3}
\]
The common fit kernel equals \(F_6\cap\mathcal H\) by purity
at the origin and for the mass, as in the fifth-grade proof.
Again projecting onto \(Q\) is injective on the fit image.
Let \(r_6>0\) be the fit rank.

For \(|S|\le11\), \(m\ge16\), and the pooled argument of
[the positive-rank proof](../erk16-width25-codim-two-positive-fit-rank/README.md)
forces at least \(m+h-16\ge h\) common seed roots of both
fits in (3); the pooled argument only uses the two pointwise
fit equalities. Thus \(r_6\le7-h\).
For \(|S|\ge12\), every cross product of total degree at
most eleven vanishes identically on the seed labels.
All pairs then have a shared reduced polynomial ratio.

If \(h=5\), \(F_5=\mathcal H\) is invariant. Outgoing Hermite
at grade five and strict growth to \(f_7=9\) give \(f_6=8\),
so \(r_6=3\). The smaller seed case is impossible by
\(r_6\le7-h\). In the larger one, kill the top two
coefficients in the shared multiplier space to obtain a
nonzero degree-four/three pair. Its contrast has at least
four numeric labels by the paid Cauchy test and at most
four physical sites by the count \(m+h+\#V+1\le25\).
Thus the all-paid scalar four-label gate of the prior
proof applies to these same fit degrees and original
reverse reads, a contradiction.

Now \(h=6\). If \(r_6\ge2\), the smaller seed case again
fails. In the larger case a one-coefficient refund in
the shared multiplier space gives a nonzero degree-five/four
pair, whose contrast has at least three distinct labels but
at most three physical sites. The prior paid three-label
scalar gate on the fixed Jacobi grid, with the same
degree-five/four costs and quotient, excludes it. Therefore
\(r_6=1\). If \(F_5\) were invariant, its paid outgoing gain
would give \(f_6\ge f_5+3\), impossible since
\(f_6\le h+r_6=7\). Consequently \(f_5=5\) (rank six would
equal the invariant \(\mathcal H\)), and \(F_5+CF_5=\mathcal H\)
by its strict noninvariant increment inside the carrier.
This earns
\[
                  \mathcal H\subseteq F_6,\qquad f_6=7 .
\]
Choose a nonzero actual pair \((Q,P)\) from this sixth-grade
fit for the rest of the proof.

## 3. Genuine forward/adjoint and Jacobi-cardinal reads

Use the original contrast \(V=ybQ(y)-dP(y)\). Its support
is disjoint from the original seed, blind and terminal
sets. It has at least two numerical labels: otherwise
the hull of zero or one label times all monomials through
degree seven is a multiplier of degree at most eight.
The actual moment law then gives the invertible eight-by-eight
anchored \(X\)-Cauchy test on \(Q\) times that hull (degree
at most seven), contradiction. The two costs are
\(6+8+2=16\) and \(5+8+3=16\). It has at most three physical
rows by \(m+h+\#V+1\le25\). Let \(v=2,3\) be the numerical
label count. All its labels are distinct physically by §1.

The fixed grid and non-dead origin are the same as in the
[rank-one quotient/grid proof](../erk16-paid-reflected-rank-one-quotient-grid/README.md).
This uses only the original quotient (1), not the fifth fit.
In particular a nonorigin \(d=0,\ b\ne0,\ c\ne1\) clock
is a root of the fixed monic degree-seven Jacobi polynomial
\(D\), in either orientation. If the origin is not a
contrast, \(Q(1)=0\): at a seed origin this uses purity in
(3), and at a zero-seed one it uses the non-dead origin
and its actual zero contrast. In the true contrast moment
law use the nodal hull \(Z\) of the \(v\) labels times
\(X^j\), \(0\le j\le8-v\). The exact nine-node quadrature
through degree fifteen isolates every missed internal root
of \(D\); there are at most six, and the endpoint terms
vanish. Including \(Q(1)=0\) if needed gives the same factor
\(Q_0\) as in the positive-rank proof, of degree \(8-v\).
Thus \(Q\) is a nonzero scalar multiple of the sextic
\(Q_0\) for \(v=2\), or is \(Q_0\) times a nonzero
linear-or-constant polynomial for \(v=3\).

At the last contrast row with reflected clock \(a\), the
improved reverse port from (1) pays the single test
\(\int_0^a YQ(Y)\,dY=0\) for this sextic/quintic pair.
Its two costs are \(7+6+3=16\) and \(7+5+4=16\);
no higher reverse multiplier is asserted. To obtain
the forward reads, compensate the actual \(w\in F_6\)
with \(g\in\mathcal H\subset F_6\) on the blind rows.
The true grade-six column \(\theta=Q(1-c)-w-g\) is
supported on the contrasts and possibly the terminal,
and equals \(Q(y_i)\ne0\) on each contrast.
For \(\deg R\le1\) its actual read \(A(R(y)\theta)\)
differs from the formal forward primitive of
\(R(1-X)Q(1-X)\) by an original \(F_{7+\deg R}\) column.
That correction vanishes at the contrasts by (2).
If the origin is not in contrast, the first true contrast
at clock \(b\) therefore gives \(\int_b^1 Q=\int_b^1 YQ=0\).
The second different physical contrast would also give the
first-clock masked test with \(Y-b\), killing every earlier
contrast, if used. If the origin is in contrast, the first
nonorigin contrast gives \(\int_b^1(Y-1)Q(Y)\,dY=0\);
its multiplier kills the only earlier support, the actual
origin. All these integrations are formal primitives
using paid denominators. Literal reflection follows by
differentiation in degrees at most eight.

There is a further physical scalar test, without using any
sixth-grade mask. Let \(j\ne o\) be any original live
zero-seed nonunit row. The actual model in (1) is
\(B_j(X)=\kappa_j X D(X)/(X-c_j)\), \(\kappa_j\ne0\),
by the beta-model argument in §4 of the quotient/grid
proof: the anchored model \(XM\) obeys the beta tests
on \((X-c_j)M\). The actual advance of the column
\(e_j-\lambda_j e_t\) is \(A e_j\), since the original
strict terminal column is zero. Its correction to \(J(B_j)\)
lies in \(F_8\), hence is zero at every original live
zero-seed row \(i\). In reflected coordinates, \(A_{ij}\)
therefore equals a nonzero scalar multiple of
\[
       T(y_i,y_j)=\int_{y_i}^1
                    (1-Y)\frac{D(Y)}{Y-y_j}\,dY.              \tag{4}
\]
The quotient here is a polynomial, not a rational carrier.
Thus \(T(y_j,y_j)=0\) by the original strict diagonal;
also \(T(y_i,y_j)=0\) whenever \(i\) is physically earlier
than \(j\). The argument uses physical axes independently
and no collapse of repeated coordinates.

## 4. Exact rank-zero exit and the remaining paid scope

The replay uses the existing finite free 48-row Jacobi
tower with norm specialization. It proves the following.
All gcds mentioned are after removal of paid primes from
the exact norm numerators, and all norm denominators are
paid units.

* For \(v=2\) with exterior origin, the fixed sextic
  \(Q_0\) has the last reverse and the first two forward
  tests. Their norms have gcd one in all four orbits
  of ordered distinct interior roots. The replay also
  checks the redundant choice that first and last clocks
  coincide despite two numerical labels.
* For \(v=3\) with exterior origin, the two-column fit
  is tested by one reverse row, the two first forward rows
  and the masked second forward row. The norm minors have
  gcd one in all ten orbits.
* For \(v=3\) with origin in contrast, combine the
  two-column determinant (one reverse row at the last
  interior clock \(a\), one origin-masked forward row at
  the first interior clock) with the **independent actual**
  diagonal \(T(a,a)=0\) from (4). Their norms have gcd one
  in all four orbits.
* For \(v=2\) with origin in contrast, suppose \(m=15\).
  There are exactly two physical contrast rows by §1; the
  original seed, blind, contrast and terminal count is
  \(15+6+2+1=24\). The spare physical row is not blind, seed,
  origin or terminal. Thus it is live, zero-seed and
  nonunit, and it is not a contrast. Its reflected clock
  \(b\) has \(Q(b)=0\), so is a different internal root
  from the true internal contrast \(a\). Combine the
  reverse test at \(a\) and the two diagonal tests from
  (4), with \(T(a,b)=0\) if \(a\) is earlier, or \(T(b,a)=0\)
  if \(b\) is earlier. Both physical directions have
  gcd one in each orbit.

What remains for this proof is **exactly** the original
rank-zero \(m=16\) census with one contrast at the origin
and one at an internal root \(a\). There is no spare site.
Here \(Q\) is proportional to \(D(Y)/(Y-a)\). The actual
last reverse and origin-masked forward tests are each
evaluated in the two orbits of a single interior label.
Their exact norms are nonzero in characteristic zero,
which finishes the stated characteristic-zero theorem.
The possible positive characteristics and residual roots
are a separate arithmetic reduction, not assumed excluded
here.

Run with python-flint and the pinned sibling rank-one
norm replay:

    python3 replay.py
