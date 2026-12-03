# The rank-one shifted nonliteral prefix is impossible in characteristic zero

Let an original strictly explicit 25-stage Runge–Kutta
tableau have ordinary rooted order sixteen, and \(f_8=9\)
in rooted grade (size minus one). Suppose its nonzero first
seed is supported on a single nonzero reflected clock, with
invariant rank one, and its original terminal is nonliteral.
Use the true strict 24-stage prefix and shifted weight of the
[actual weight shift](../erk16-width25-eighth-nine-nonzero-clock-first-seed-shift/README.md).
If the prefix fifth fit has rank one, this original chart
is impossible in characteristic zero.

All the arguments below except the last live-origin scalar
veto also apply in characteristic \(103\). The remaining
case at \(103\) has exactly four distinct **unweighted**
contrast labels including its true live offseed origin,
and its physical seed/blind counts \((m,h)\) are either
\((16,4)\) or \((15,5)\). This is not an existence statement
or an exclusion of that last characteristic-\(103\) case.

## 1. The unweighted three-contrast cell is already Gaussian

Use \(b,d,y,F_j,E_j\) for the actual shifted prefix
data, as in the [prefix fit proof](../erk16-width25-eighth-nine-shifted-nonliteral-prefix-fits/README.md).
Write \(S\) for the physical nonzero-\(d\) sites,
\(J_0=\{i\notin S:b_i\ne0\}\), and \(\mathcal H\)
for the literal \(b\)-zero nonorigin offseed
carrier. Put \(m=|S|,\ h=\dim\mathcal H\).
There are \(n\ge8\) numerical seed labels, \(m\ge15\),
and \(h\ge4\) by the signed seed moments and
the fifth fit kernel.
The paid ranks are \((f_5,f_6,f_7,f_8)=(5,7,8,9)\).
Both last single steps are true clock spans,
and \(F_8|_{J_0}=0\). Also \(\mathcal H\subset F_8\).

For the actual fifth pair \(Q,B\) with degrees
at most \((5,3)\), write \(V_0=bQ(y)-dB(y)\).
It is the **unweighted** true contrast, with
support in \(J_0\). Every physical axis at
\(J_0\) belongs to \(E_8\) by the full band; its
scalar model has its original cardinal reads
at all of \(J_0\) and the original origin
because the pure part lies in \(F_8\).
Thus all \(J_0\) labels are physically distinct;
the only one at reflected \(1\) is the
true origin, if present.

If the number \(v\) of numerical contrasts is
at most two, the ordinary Cauchy test on the
degree-at-most-seven product of \(Q\) and
the contrast hull contradicts the true
unweighted moments. At exactly three, the
actual cubic hull \(Z_3\) times powers through
seven in that same moment law makes \(QZ_3\)
orthogonal through degree seven.
It has degree at most eight and is nonzero,
so is proportional to the fixed monic
unweighted Legendre polynomial of degree eight.
The three contrast labels are among these
eight distinct roots, and \(Q\) has all unused
roots. At the actual latest \(V_0\)-row, the
two stopped laws with multipliers \(1,Y\)
are exactly the [unweighted Legendre tests](../erk16-unweighted-legendre-eight-three-four-contrast/README.md).
Their input degrees are at most six and the
signed partner degrees at most four. The
scalar tests exclude this cell in both
characteristic zero and \(103\).
This three-contrast argument uses no
hypothesis on the physical origin.

Consequently \(v\ge4\). Since the seed, blind
and contrast rows are disjoint at width 24,
\(m+h+v\le24\). The possible physical pairs
are \(m=16,h=4\) or \(m=15,h=4,5\).

## 2. Fifteen seed rows with blind rank four give a new saturated quartic

If \(m=15\), all fifteen seed labels are
singletons. Indeed a count \(8\le n\le14\)
would make every signed pool zero, forcing
at least sixteen rows.
The true \(E_8\)-restriction on these seeds
has rank exactly nine, because the annihilator
on the restricted bank is the rank-six
\(D_6\), and contains the entire degree-eight
polynomial trace. It equals that polynomial
trace. Descend the degree bound using
\(YE_j\subseteq E_{j+1}\): a representing
polynomial of degree at most eight, when
marked, agrees with a degree-\((j+1)\)
polynomial on the fifteen distinct labels;
comparison through degree nine proves
its degree is at most \(j\).
In particular \(F_6\) has a literal
polynomial trace of degree at most six.

The kernel of the \(F_8\) seed trace is
exactly \(\mathcal H\), by the actual zero
\(J_0\)-reads, pure origin, and literal
carrier membership. Each of the two single
clock steps \(F_6\to F_7\to F_8\) increases
the positive trace rank by one (the new
top degree separates on the fifteen
labels). Thus the \(F_6\) trace rank is
\(7-h\) and \(\mathcal H\subseteq F_6\).

If \(h=4\) that trace has rank three.
Its polynomials are \(Q_*K[Y]_{\le2}\)
by the one-advance top-degree argument,
with an actual base lift \(w_*\in F_6\)
and \(\deg Q_*\le4\).
For each \(w\in F_6\), \(bw\in D_6\)
by the order-fifteen product payment,
which the prefix actually has. Its true
first mark \(bYw\in D_6\) from \(F_7\)
refunds the partner to degree at most
four. On the three consecutive trace
polynomials the partners likewise are
consecutive literal marks, by comparison
on the fifteen actual seed labels.
Thus for the base \(B_*\) has degree
at most two. This is a new actual
\((Q_*,B_*)\) pair, not a degree
assumption on the original fifth fit.

Use its weighted contrast
\(ybQ_*(y)-dYB_*(y)\). The already paid
weighted weak-four argument from the
[rank-two comparison](../erk16-width25-eighth-nine-shifted-nonliteral-rank-two-exit/README.md#1-the-exact-physical-count-and-a-common-eight-pool-exit)
gives at least five numerical contrasts
using only the degree-\((4,3)\) bounds
and actual moment and primitive laws.
The count \(15+4+5=24\) is exact,
so there are five distinct physical
contrasts, the origin is seed or
contrast, and its actual pure base
read forces \(Q_*(1)=0\) if seed.
Apply the saturated-five reverse-only
gate of the same comparison. This
excludes \(m=15,h=4\) in both domains
without requiring a rank-two fifth fit.

## 3. The remaining four physical contrasts have true left tests

The remaining \((m,h)\) are \((16,4)\)
and \((15,5)\). In either case the
count with \(v\ge4\) is exact and
there are four distinct physical
contrasts. The origin is either a
seed or a true contrast. The removal
of the \(m=15,h=4\) branch is what
makes this last physical saturation
legitimate. Also \(\mathcal H\subseteq F_6\):
at \(h=4\) it already equals the
fifth fit kernel, and at \(h=5,m=15\)
this was proved by the seed trace
rank above.

Take the actual fifth lift \(w\) of \(Q\).
In forward clock \(X=c\), write
\(q(X)=Q(1-X)\). Subtract the literal
blind values by \(u\in\mathcal H\) to
form \(\theta=q(c)-w-u\), supported
only on the four physical contrasts:
on seeds the two true reads agree,
and at live offseed noncontrasts
both vanish. For every forward
polynomial mask \(R\) of degree at
most two, \(AR(c)u\in F_7\) by
clock invariance of \(\mathcal H\)
and its admission to \(F_6\).
Also \(AR(c)w\in F_8\), and the
degree-eight scalar primitive
difference belongs to \(F_8\).
All these pure reads vanish at
the true live offseed receivers.
Thus their actual equation is
\[
                 (AR(c)\theta)_i
                             = I_{0,c_i}(R q).
\]
This is a physical assertion about
the prefix matrix and its original
graded columns, not about an order-
sixteen unary output test.

If the physical origin is seed,
\(q=X L\) with \(\deg L\le4\).
At the first contrast \(u_1\) use
\(1,X\); at the second use \(X-u_1\)
to kill the first. The seven actual
unweighted hull moments of \(q Z_4\)
give seven weight-\(X\) moments of
\(LZ_4\), and these three physical
left stops give the
[all-paid weak-four scalar veto](../erk16-paid-weak-four-quartic-second-stop/README.md)
or its [lower-degree version](../erk16-paid-low-degree-weak-ports/README.md).
The argument is valid in both domains.

If the physical origin is a contrast,
the other three have distinct
nonzero forward clocks \(u_1,u_2,u_3\)
in physical order. At the first of
them the true masks \(X,X^2\) kill
just the earlier physical origin.
The two resulting left primitives
and the seven true weighted moments
of \(q(X)(X-u_1)(X-u_2)(X-u_3)\)
are precisely the
[characteristic-zero two-left quintic check](../erk16-first-seed-quintic-left-jacobi-norms/README.md).
This last scalar transfer is used
only in characteristic zero, as
asserted. In particular no unproved
characteristic-\(103\) continuation of
that check is treated as a theorem.
