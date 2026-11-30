# The delayed terminal marker closes minimum-backward rank three

**Result.** A strict real eighteen-stage ordinary order-twelve ERK
tableau cannot have exactly two zero weights, noninvariant \(f_6=6\),
forward one-escape rank \(r=3\), and minimum backward rank
\(\dim L_5=4\). The genuinely new case is \(k=2\), namely both
literal internal ghost axes in \(F_5\).
The [minimum-backward packet](../erk12-eighteen-two-ghost-f6six-minimum-backward/README.md)
and [origin-marker packet](../erk12-eighteen-two-ghost-f6six-q2-origin/README.md)
already exclude \(k=1\). Together with the
[full-backward rank-three exit](../erk12-eighteen-two-ghost-f6six-aligned-r3-full-complete/README.md),
this exhausts the forward \(r=3\) branch in this exactly-two-zero
noninvariant \(f_6=6\) stratum. Other pure ranks and higher zero counts
remain separate.

Use grade = rooted size minus one. Put \(C=\operatorname{diag}(c)\),
\(Y=I-C,\ B=\operatorname{diag}(b),\ G=\ker B\).
The
[two-ghost ingress](../erk12-eighteen-two-ghost-f6six-ingress/README.md)
and the minimum-backward orbit give
\[
\begin{gathered}
 U=G,\quad F_5=G+wP_2,\quad F_6=G+wP_3,\quad
 E_6=P_6(c)\oplus F_6,\quad W=\operatorname{Ann}(E_6),\quad \dim W=5,\\
 bA=bY,\quad c_{18}=1,\quad h=2bYA-bY^2,\quad
 L_j=hP_{j-2}(c)\ (2\le j\le5).
\end{gathered}
\]
Both raw ghosts are internal and \(b,h\) are zero on them.
Gauge \(w\) to zero on them by the true axes.
Write \(\lambda=Bw\), \(H=hP_3\), \(\beta=bA=bY\).
Here \(P_j\) is the scalar polynomial room through degree \(j\).
The width floor makes terminal live and the
[weighted effective-size-eleven floor](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md)
makes \(\beta_{17}\ne0\). In particular \(t=Y_{17}\ne0\),
\(h_{17}=-b_{17}t^2\), and \(h_{18}=0\).

## 1. Actual head and ghost support

There are at least five distinct living head labels, because
the four head powers in noninvariant \(F_6\) cannot already
form a clock-invariant space. In fact there are at least
**seven**. If there were at most six, the paid first and
square moments \(bwP_8=0,\ bw^2P_5=0\) would kill all
first and square pools. Here the true \(w,Cw,C^2w\in F_5\)
pay the first and square tests, distributing marks across
factors for the square. Then each localized nonzero
\(\lambda\) would kill \(E_6=P_6(c)+G+wP_3\).
Five such localized rows would already make \(W\)
invariant, and six would exceed its rank. This contradicts
the actual noninvariance of \(W\) from the ingress.

Both raw ghosts are at physical positions at most **12**.
Indeed \(d=Ac-c^2/2\in G\) by its three genuine shifts into
\(F_5\), and \(d_2\ne0\) by literal origin nonduplication.
The usual \(f_3\ge2\) floor used in the
[full backward split](../erk12-eighteen-two-ghost-f6six-full-backward/README.md#4-a-true-terminal-factor-from-a-cubic-head-independent-of-tightness)
makes a hidden \(F_3\) equal to \(G\). In that case the ghosts are physical 2,3: a living 3
would require zero \(Ad_3,d_3\), forcing \(A_{32}=0\)
and a literal origin duplicate. Otherwise a visible cubic
is a true \(u+wR\) through grade three with \(R\) a nonzero
constant, by its two shifts into \(F_5\). Normalize \(w\)
to be this cubic on living rows, still clearing its raw
reads. Its genuine square through grade six gives
\(w^2=wP(c)\) on living rows for \(P\in P_3\).
Then at an active label all head amplitudes equal \(P\).
With at most nine such labels, the first moments would
force at least two equal features per head label. Their
contrasts would kill \(E_6\) independently on at least
seven labels, impossible at rank five. Thus there are at
least ten active living labels. If the latest raw ghost
were \(g\ge13\), its true advance \(Ae_g\in F_6\)
has at least five preceding distinct head labels with
zero read (at most five physical successors).
The degree-three head coefficient is zero, and then
strictness kills the remaining pure raw part, since \(g\)
is the latest raw ghost. This zero-weight zero column
is deletable, contradicting the width floor.

Finally \(\lambda P_2\subset W\) and \(W/H\) has rank one.
Among numerical labels where \(h\) is entirely zero,
\(\lambda\) can be active at most once: two such labels
would give independent restrictions of \(\lambda,C\lambda\)
where the entire \(H\) is zero. Thus \(h\) uses at least
six labels.

## 2. The exact comparison to \(h\) at the two ends

If \(e_{18}\in E_6\) already, its literal model is the
fixed \(F_T=XD\). The nonzero-\(Q\) arguments of sections
1–2 of the [full-backward exit](../erk12-eighteen-two-ghost-f6six-aligned-r3-full-complete/README.md)
use only that genuine marker, the above forward flag and
rank, and the actual literal terminal, not full backward rank.
They close \(Q\ne0\) here as well. If \(Q=0\), the head
would use at most the six roots of \(XD\) (the literal
terminal head read is zero by its paid product with \(F_5\)),
contrary to the seven-label bound. Hence we need only
consider \(e_{18}\notin E_6\).

Write \(W=H+\mathbb R\rho\) with actual \(\rho_{18}\ne0\).
If \(\lambda P_2\subset H\), the two clock shifts and
at least six active \(h\) labels give \(\lambda=hR_1(c)\)
with \(\deg R_1\le1\).
Otherwise the classes of \(\lambda P_2\) span \(W/H\),
so \(\lambda_{18}\ne0\). The two-dimensional inverse
image of \(H\) in the \(\lambda P_2\) representation
is exactly \((X-1)P_1\) by evaluation at terminal.
Consequently \(\lambda(C-I)=hR_2(c)\), \(\deg R_2\le2\):
the extra \(C\)-shift of this row lies in \(H\) and
polynomial uniqueness on six labels removes the top degree.
In either case, on a nonendpoint clock shared by
two \(h\)-active living rows, \(w=(h/b)\) times a
common scalar coefficient. A zero coefficient would
make both head amplitudes zero, not a distinct feature.

The nonterminal living rows have no repeated
\((c,w)\) feature, and at most two physical peers
at each clock. Indeed a duplicate, or three peers
where the local \(E_6\) reads are only \(1,w\), gives
a localized nonzero annihilator with zero terminal
coordinate. It must belong to \(hP_3\) by
\(\rho_{18}\ne0\), impossible on at least six labels.

## 3. A late clock-one marker is forced

All actual physical rows 13–17 are living.
If one of these, \(i\), is \(h\)-silent at a nonendpoint
clock, its compensated axis
\(e_i-(\rho_i/\rho_{18})e_{18}\) belongs to \(E_6\).
For \(k=4,5\) its genuine \(bA^k\) reads are
\(b_iY_i^k/k!\), since the actual \(E_6\) tests
identify \(bA^k=bY^k/k!\) on that input and
\(Y_{18}=0\). Both are nonzero, contrary to the
[paid physical \(L=5\) penultimate theorem](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md#the-penultimate-tap-already-vanishes-at-budget-five)
on a true grade-six vector supported from physical 13.

Likewise a repeated nonendpoint clock in 13–17
is impossible. Both rows \(i,j\) are \(h\)-active
by the previous test, and their distinct actual
features give different \(h_i/b_i,h_j/b_j\) by
section 2. The \(h\)-balanced column \(e_i/h_i-e_j/h_j\)
compensated at terminal by \(\rho\) gives an actual
\(E_6\) vector. Its two nonzero \(bA^k\) reads,
\(k=4,5\), now have the common factor
\(b_i/h_i-b_j/h_j\ne0\), so the same penultimate
test applies.

Finally 13–17 cannot all be \(h\)-active with
distinct clocks. This is an adaptation of the
[actual Newton-tail argument](../erk12-eighteen-two-ghost-f6six-minimum-terminal-pair-complete/README.md#2-the-last-five-exterior-clocks-cannot-all-be-distinct),
with the following explicit terminal and support
differences. On all living rows except terminal,
form the principal normalized reverse \(M\) in
reversed physical order, using \(z=h/b, y=1-c\).
Only the positive scalar powers \(y^j\ (1\le j\le4)\)
and the inputs \(y^kz\ (0\le k\le2)\) are used.
Their identities (1) in the cited proof are paid
here by the exact minimum backward orbit. Terminal
has \(y=z=0\) and raw weights and \(h\) reads are
zero, so no omitted donor changes these identities.

The first three reverse leading coefficients
\(hA,\ h(Y-t)A,\ h(Y-t)(Y-u)A\) are nonzero, where
\(u=Y_{16}\). The proof in the cited packet applies
with the first **four** actual clocks distinct
and \(z\ne0\) there. In the linear-null argument
one selects the first clock zero with \(g=z+y^2\ne0\)
if any, skipping earlier silent zero clocks. Before
it \(g=0\) by strictness on \(Mg=yg/3\). If there is
no such clock, \(g=0\) globally and \(hY=-bY^3\)
is already impossible. Otherwise this supplies the
third root of the quadratic correction in \(M(yg)\)
as in that proof. Thus silent \(h\) at later rows
does not change the contradiction. The quadratic
and cubic null tests only use the initial distinct
rows: in the quadratic case three distinct clocks,
with at most one zero, already fail the single-donor
test. In the cubic case the first four give four
roots of the two-donor determinant if \(u\ne0\);
if \(u=0\), the third and fourth are distinct fresh
nonzero clocks, both forced to the same value by
the single nonzero donor test. Hence no subsequent
\(h\)-liveness premise is used.

On the actual last five \(h\)-active distinct exterior
clocks, let \(\nu\) be their monic hull and use the
original-order Newton coefficients
\(v_{j,i}=N_j(y_i)/(h_i\nu'(y_i))\)
with \(N_j(Y)=\prod_{a<j}(Y-y_a)\).
Start with the true grade-six vector \(v_0\)
including its terminal correction imposed by
\(\rho\); unlike the earlier pair, its \(A\)-advance
may have a terminal term. Every actual successive
advance remains in its true grade, and, on the
exterior, lies on the next Newton line by the
genuine \(h\)-moment tests and strict support.
Its last three exterior shift coefficients
\(\alpha_1,\alpha_2,\alpha_3\) are nonzero by the
just verified reverse pivots, read on the actual
lift by \(hY^j\) exactly as in the earlier proof.
Terminal contributions cause no problem for
either \(A\) or \(\beta\).

If the initial exterior coefficient \(\alpha_0=0\),
then \(Av_0\) is supported only at terminal. Thus
\(\beta Y^jv_0=(j+1)!\,\beta A^jv_0=0\) for
\(1\le j\le4\). If one of the five clocks is
reflected zero, the remaining four nonzero
distinct clocks give Vandermonde, contradicting
\(\beta_{17}\ne0\). If none is zero, those four
moments are a full one-dimensional barycentric
null test, forcing \(y_i(\beta_i/h_i)\) constant
on the five. Its physical 17 value is \(-1\).
Hence \(z=-y^2\) at the first two actual reverse
rows; the sole second-row \(My\) tap is zero,
forcing \(Mz=0\) there as well. The affine \(hA/h\)
already vanishes at the first distinct clock, so
is identically zero, contradiction.
Thus \(\alpha_0\ne0\), and the genuine top read
\(bA^5v_0\ne0\).

The paid \(L=5\) penultimate and geometric tests
give \(bA^4v_0=bA^3v_0=0\). With the nonzero
Newton shifts these are the differences of
\(\beta_i/h_i\) on the last two and three
exteriors. They give \(z=-t y\) on the first
three distinct reverse rows (hence these have
nonzero \(y\)). Comparing \(Mz=-t My\) and
\(M(yz)=-t My^2\) at those rows gives the
global identity \(M[y(z+t y)]=y^2(z+t y)/3\)
as in the earlier tail. At the first nonzero
\(y(z+t y)\) strictness is violated. Thus
\(hY=-t\,bY^2=-t/3\ne0\), a contradiction.
This completes the all-active distinct-tail
case without assuming the literal terminal
in \(E_6\).

## 4. A true late marker with zero advance

The remaining late tail has an \(h\)-silent
clock-one living row, or an \(h\)-active
clock-one repeated pair. In the first case
use its compensated axis as above. In the
second use the \(h\)-balanced pair, again
compensating by \(\rho\) at terminal. The resulting
\(T\in E_6\) is nonzero, entirely supported
at clock one in physical positions at least 13.
It cannot be pure: \(F_6=G+wP_3\) has no
nonzero living vector localized there, because
at least six other active labels would make
its degree-three head coefficient zero.
Its actual scalar model is consequently a
nonzero multiple of \(XD\), by the origin
anchor and the five ordinary \(1-X\)-marked
moments; normalize \(T\) so this model is
\(F_T=XD\).

There is at most one nonterminal \(h\)-silent
clock-one living row. Otherwise those two
and terminal have \(H=0\) and only the single
\(\rho\) test, giving a two-dimensional \(E_6\)
subspace supported there. Its scalar model
space is at most the line \(XD\) by the same
moments, so it would contain a nonzero pure
localized living vector, just excluded.

In either construction \(AT=0\). Indeed
\(AT\in E_7\) is supported strictly after the
first of its rows, and for \(0\le j\le3\)
all \(\beta Y^j AT=(j+1)!\,bA^{j+2}T=0\):
the genuine input \(T\in E_6\) is supported
at \(Y=0\). At most four surviving exterior
nonendpoint reads are possible; their clocks
are distinct by section 3 and their \(\beta\)
values are nonzero. Vandermonde kills all
these reads. There is at most one later
nonterminal endpoint read and it is
\(h\)-active by construction and the
silent-endpoint bound. The paid \(hAT=0\)
kills that one, and \(bAT=0\) then kills
literal terminal. There are no later raw
axes by the placement in section 1.

The genuine grade-six relation is now
\[
                         XD(c)=T+g+wQ(c),\qquad
                  g\in G,\quad \deg Q\le3 .
\]
If \(Q=0\), all living head labels are among
\(0,Z(D),1\). There must be exactly seven;
their first pools vanish, so numeric zero
needs two living nonzero-head rows in addition
to the literal origin (\(w_1=0\)). This is
three distinct physical nonterminal peers at
zero, forbidden by section 2.

If \(Q\ne0\), the first seven reveals of
sections 1–2 of the full-backward rank-three
proof can be taken before the earliest
support of \(T\). Through physical 12 there
are ten living rows including origin, and
there are no duplicate living features.
Before the support of \(T\), any ordinary
nonzero label contributes its single normal
read; at a common nonzero label the two
different amplitudes give two reads; numeric
zero contributes only its possible head
read after the anchor. A noncommon clock-one
peer before \(T\), if present, is an ordinary
read, and the genuine raw axes clear separately.
Thus there are at least nine relevant living
nonorigin reads in that prefix. The exact
fixed numerator is unchanged on every
tested predecessor.

For the common-root transversality guard at
an interior \(\gamma\), the actual grade-five
test \(XD/(X-\gamma)-wQ/(X-\gamma)\), with
raw corrections, differs numerically away
from \(\gamma\) by \(T/(1-\gamma)\).
Subtract this **numerical** term when checking
strict output, since \(AT=0\). The grade-six
nominal primitive still belongs to the
original genuine grade-five input; no degree
is spent on the subtracted marker. Thus both
a first missing head or an input that fails
to distinguish its first reveal give exactly
the previous contradiction via the nonzero
fixed diagonal primitive. In the singleton
case with no effective localized read, its
advance is numerically zero everywhere,
which now contradicts grade-six model
separation (the primitive polynomial is
nonzero), without assuming a pure-zero
read at literal terminal. This proves the
same nonzero first common ties. The fixed
cuts 5 and 6, including three common roots
and fixed ordinary dormants, apply unchanged
and finish the chart.

This is a rooted analytic proof with a
portable module for the protected grade
counts; it does not assert a native full
tableau theorem.

The module `DelayedTail.lean` checks the protected budgets on
first/square head moments, ghost placement, the late primitive, and
the early reveal cut. Replay it directly with stock Lean 4.34.1, 4.35.0,
4.36.0, or 4.37.0-rc1. The fixed integral entries and off-two-node
condition are replayed in the prerequisite rank-three full packet.
