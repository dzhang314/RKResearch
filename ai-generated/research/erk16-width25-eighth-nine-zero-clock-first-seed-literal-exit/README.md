# The reflected-zero extra first seed is incompatible with the literal quadratic band

Let an original strictly explicit 25-stage Runge–Kutta tableau
satisfy ordinary rooted order sixteen over a field of
characteristic zero or \(103\). Use rooted grades equal
to size minus one, the actual pure/full spaces \(F_j,E_j\),
\(c=A\mathbf1,\ y=1-c,\ N=A^{\mathsf T}\), and
\(s=Nb-yb,\ d=2N(yb)-y^2b\). Let \(Y\) multiply by \(y\).
Assume \(f_8=9\) and that the actual last stage \(t\) satisfies
\(b_t\ne0,\ y_t=d_t=0,\ e_t\in E_8\). Suppose
\[
        E_8^\perp=D_6+Ks,\qquad D_6=dK[Y]_{\le5}(y),
        \qquad \#\{y_i:d_i\ne0\}\ge7 ,
\]
where \(s\) is supported at reflected zero and has
a nonzero read at an original nonorigin, nonterminal
row \(g\) with \(d_g=0\).
Then the tableau is impossible. This is an original
literal-terminal transfer in which **the first seed is
nonzero**, not an invocation of a theorem assuming
\(s=0\).

## 1. The true ordinary fit and both paid sets of ports

Put \(S=\{i:d_i\ne0\}\),
\(J=\{i\notin S:y_i b_i\ne0\}\) and
\(G=\{i\notin S\cup J,\ i\ne o,t\}\), where \(o\)
is the physical origin. Let \(\mathcal H\) be the
zero-\(b\)-mass columns on \(G\cup\{t\}\); its rank
\(h=|G|\) follows from \(b_t\ne0\). It is clock
invariant since \(y_i b_i=0\) on its support.
The [paid literal double jump](../erk-written-even-literal-all-fields/README.md)
and pure growth give \(f_5=5,f_6=6,f_7=7\).
The paid forward outgoing gains make both
single steps exact:
\[
                 F_6=F_5+YF_5,\qquad F_7=F_6+YF_6.
\]
Otherwise the invariant space would pay at least
three new ranks in the next grade.

For \(w\in F_5\), the literal products \(dw,ybw,y^2bw\)
are in \(E_8^\perp\) by the original rooted order
budgets \(5+8+3,\ 5+8+2,\ 5+8+3\).
The first is seed-supported; the other two, outside
\(S\), are supported in \(J\), whereas \(s|_J=0\)
and \(s_g\ne0\) with \(g\notin S\cup J\).
Thus each product belongs to \(D_6\).
Comparing the last two weighted fits separates
polynomials through degree six on the actual
seven or more distinct seed labels. The actual
fifth fit is therefore
\[
                  dw=dQ_w(y),\qquad ybw=dP_w(y),
                              \qquad \deg(Q_w,P_w)\le(5,4).
\]
In particular \(F_5\), and hence \(F_6,F_7\) by the
actual marks, vanish on \(J\).

If every \(Q_w=0\), the two clock advances put
\(F_7\subseteq\mathcal H\) by the pure anchor and
zero ordinary mass. The dimension of
\(\mathcal H\cap E_8\) is at least \(h-1\): \(D_6\)
kills all of \(\mathcal H\). Its scalar model is
zero because its physical origin read and every
paid scalar \(b\)-moment are zero. Indeed its
live sites have forward clock one, so these
moments are all the zero mass; the anchored
degree-eight Cauchy system has zero solution.
Thus \(\dim(\mathcal H\cap F_8)\ge h-1\).
Restrict off \(G\cup\{t\}\) by \(\Pi\). Since
\(AF_7\subset F_8\),
\[
                     \dim\Pi(F_8+A\mathcal H)
                          \le 9+h-7-(h-1)=3 .
\]
The [four literal receivers](../erk16-width25-zero-fifth-four-literal-receivers/README.md)
use this one common image. Specifically, take
the first four distinct nonanchor labels retained
by \(\Pi\), available among at least seven seed
labels. Use the hull of the anchor \(y=1\) and
the first three labels times any polynomial of
degree at most three. Each earlier retained
source has zero read for the respective receiver.
The discarded source reads on \(G\) come from
one compensated column in \(\mathcal H\);
its compensation at \(t\) changes nothing
because \(Ae_t=0\). The genuine grade-eight
primitive difference is in \(F_8\).
The four primitive evaluations on this input
space are injective: a kernel primitive would
have degree at most eight and four double roots
plus one more distinct root. This contradicts
the rank-three bound. Thus the first fit is
positive.

For any true seed pair \(ybQ(y)=dP(y)\) on \(S\),
write \(V=ybQ(y)-dP(y)\). Its support is contained
in \(J\). For a polynomial multiplier \(R\), if
\(\deg(YRQ)\le6\) and \(\deg(RP)\le4\), both
the actual primitive discrepancy for \(bYRQ\)
and the actual row \(N(dRP)\) belong to \(L_6\).
The first uses the paid monomial law, and the
second the marked \(d\)-row followed by its
single actual transpose. Since \(L_6\subseteq
D_6+Ks\), both are zero at every physical
\(J\)-receiver. Thus the true stopped law is
\[
            (N(R(y)V))_i=b_i I_{0,y_i}(YRQ)
                                             \quad(i\in J).
\]
Independently, the ordinary \(yb\) moments
and \(d\in E_{13}^\perp\) give
\[
                       \sum_i R(y_i)V_i=I_{0,1}(YQR)
            \quad\text{if }\deg(QR)\le14,\quad\deg(PR)\le13 .
\]
Here every integral is a formal polynomial
primitive. In particular no zero-first seed
or terminal-zero-band assumption enters the
two actual port laws.

## 2. Exact fit rank and the extra blind read

The pure fifth seed kernel and the sixth
seed kernel coincide: the latter trace is
the \(Y\)-span of the former polynomial image,
and its highest degree gains precisely one
rank against the one-rank physical step.
The common kernel is \(U=F_5\cap\mathcal H\),
since the other live offseed reads and the
origin read are zero, and is clock-invariant.
If \(r\) is the fit rank, the outgoing gain
from \(U\) gives \(5-r+3\le6\), so \(r\ge2\).
Only the new top degree leaves the old
polynomial span at each mark; starting with
a least-degree polynomial consequently gives
a basis of consecutive \(Y\)-multiples.
The partners are their corresponding
multiples by pointwise comparison on the
seven seed labels. Thus the base degrees
are at most \((6-r,5-r)\).
If \(r\ge3\), the cubic pair has degrees
at most \((3,2)\), and the actual two latest
distinct reverse stops and genuine moments
give the [paid cubic veto](../erk16-width25-eighth-nine-terminal-band-positive-ingress/README.md#1-why-the-stopped-ports-survive-the-missing-terminal-axis),
which uses only the two port laws established
above. Therefore \(r=2\); fix its actual
base pair \(Q,P\) of degrees at most \((4,3)\).

The same port laws give at least five
numerical true contrast labels. With at
most three, the hull times \(Q\) is killed
by the weight-\(Y\) Cauchy Gram in degrees
at most seven. At four use the seven genuine
weighted hull moments and the two outer
reverse reads for the
[low-degree weak-four test](../erk16-paid-low-degree-weak-ports/README.md),
or also the earlier distinct reverse read
for the [quartic test](../erk16-paid-weak-four-quartic-second-stop/README.md).
Every such read is at a true \(J\)-receiver.

The nonzero original \(s_g\) is a nonzero
functional on \(\mathcal H\): its value at
\(e_g-(b_g/b_t)e_t\) is \(s_g\), since \(s_t=0\).
As \(U\subseteq E_8\), its rank three forces
\(h\ge4\). If \(m=|S|\), signed \(d\)-moments
through degree thirteen give \(m\ge14\):
for seven labels every signed fibre pool
vanishes and needs two physical rows; with
eight or more labels, either at most fourteen
are all zero-pooled or there are at least
fifteen physical seed sites. The physical
disjoint count with at least five true
contrasts and the terminal gives \(m+h\le19\).

## 3. Saturated and eight-pool exits

From the actual stopped law, the latest
contrast at \(a\) and the latest different
one at \(a'\) pay
\[
 I_{0,a}(YQ)=I_{0,a}(Y^2Q)
                        =I_{0,a'}(Y(Y-a)Q)=0 .                 \tag{1}
\]
The last mask removes all later original
repeats of \(a\).

If \(m+h=19\), there are exactly five distinct
physical contrasts and the origin is seed or
contrast. At a seed origin \(Q(1)=0\), and the
five-label hull times powers through five and
(1) give the [root-one scalar veto](../erk16-width25-five-contrast-root-one-reverse-only/README.md).
At a contrast origin its label is \(1\), the
other four avoid \(0,1\), and the hull gives
the same six true weighted moments for the
[direct 103 scalar test](../erk16-width25-five-contrast-reverse-only-103/README.md)
or its [characteristic-zero proof](../erk16-width25-five-contrast-reverse-only-charzero/README.md).
No forward stop is used.

The only remaining physical count is \(m=14,h=4\)
and exactly seven numerical seed labels.
All seven individual signed \(d\)-fibre rows
kill \(E_7\) by the actual degree-six Lagrange
payment. Their span intersects \(E_8^\perp\)
in exactly \(D_6\), since \(s_g\ne0\) is
offseed. Therefore their joint trace \(\Theta\)
has rank one at \(E_8\), and also at \(F_8\)
because the scalar columns have zero trace.
As \(F_7\) is seed-uniform, its true mark is
also killed by the separately zero signed
pools. The forward outgoing gain shows
\(W=F_7+YF_7\) has rank at least eight, so
\(W=F_8\cap\ker\Theta\) of rank eight.
It has zero reads on \(J\).

Every column supported offseed and killed
by \(s\) lies in \(E_8\), and its scalar/pure
decomposition has pure part in \(W\), since
both the column and its scalar model are
killed by \(\Theta\).
Thus its values on \(J\) and at the literal
origin agree with its scalar model.
Two physical \(J\)-sites at one clock would
make their difference a multiple of the
offseed row \(s\), impossible because \(s\)
is zero at every \(J\)-site. The same argument
compares any \(J\)-site with numerical \(y=1\)
to the physical origin, taking the origin
read as zero on an offseed column if it is
seed. Thus \(J\)-labels are physically
distinct, and only the origin can be a
\(J\)-site with \(y=1\).

The seed kernel of \(W\) is contained in
\(\mathcal H\cap\ker s\), of rank three. Hence
at least five seed labels are active for
\(Q\): the two marked spans and the last
mark have zero trace wherever \(Q=0\).
On each active label the seed-only \(yb\)
pool vanishes by the true fit and zero
signed \(d\)-pool. This leaves at most two
nonzero seed-only pools. Each true contrast
label gives a nonzero pool by the individual
unique \(J\)-contribution and the same active
seed cancellation. With five physical
contrasts there is at most one other offseed
live pool; with six none. Thus there are
at most eight nonzero \(yb\)-pools. The
weight-\(Y\) Cauchy test against any putative
hull with at most seven labels requires at
least eight, so there are exactly eight.

For five contrasts the eight-pool hull is
\(J_8+\mu J_7\) for weight \(Y\), by its seven
paid moments. The three noncontrast pools
are distinct roots of \(Q\). This is exactly
the scalar system in Section 2 of the
[five-contrast 103 check](../erk16-width25-seven-seeds-rank-four-five-dead-origin-103/README.md)
and its [characteristic-zero lift](../erk16-width25-seven-seeds-rank-four-five-dead-origin-charzero/README.md).
That scalar system does not use the dead-origin
hypothesis of its original physical application.

For six contrasts the total physical count
is saturated. If \(1\) is among the eight
pools, their hull is \(Y-1\) times the fixed
degree-seven Jacobi polynomial for weight
\(Y(1-Y)\), by the seven genuine weighted
moments. Sections 2–3 of the
[fixed-grid scalar check](../erk16-width25-seven-seeds-eighth-trace-grid/README.md)
apply to the six contrast hull and (1);
the true origin is seed or contrast, so
\(Q(1)Z_6(1)=0\) as needed there.
If \(1\) is not a pool, the origin is seed,
\(Q=(1-Y)L\), and the two missing pool
labels are distinct roots of \(L\).
The eight-pool hull lies in the weight-\(Y\)
\((J_8,J_7)\) pencil and the true six-label
hull gives five weighted global moments
with \(L\). These are precisely Sections 2–3
of the [ungridded eight-pool scalar veto](../erk16-width25-seven-seeds-rank-four-six-contrast-eight-pools/README.md).
All arithmetic arms use only the indicated
characteristic-zero or 103 scalar receipts.

Thus the literal ordinary-band chart with
this nonzero reflected-zero extra is excluded.
In particular, the reduction used no
nonliteral terminal repair, no \(s=0\)
assumption, and no nine-pool extension.
