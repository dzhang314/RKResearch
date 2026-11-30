# Four zero weights: the two active-raw grade-six spill charts

**Result.** A strict real eighteen-stage ordinary order-twelve ERK
tableau with exactly four zero weights cannot have \(f_6=7\).
Here the new cases are a nonzero actual raw \(h\)-read with either
\(k=\dim H_5=\dim H_6=2\), or \(k=\dim H_5=\dim H_6=3\) and
the small living spread. The
[silent raw exit](../erk12-eighteen-four-zero-h-silent/README.md)
and [active no-spill exit](../erk12-eighteen-four-zero-active-nospill/README.md)
cover all other exactly-four \(f_6=7\) cases.
The exactly-four \(f_6=6\) stable raw spans are separate, so the
unrestricted stage interval does not change.

Grades equal rooted sizes minus one. \(E_j,F_j,L_j\) are genuine
numerical, pure and adjoint spaces; let \(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(B=\operatorname{diag}(b)\), \(G=\ker B\),
\(G^\circ=G\cap\{x_1=0\}\), \(H_j=F_j\cap G\), and \(P_j\) denote
polynomials of degree at most \(j\). The
[exact rank ingress](../erk12-eighteen-four-zero-ingress/README.md)
gives \(f_5=5\), the sharp \(W=\operatorname{Ann}(E_6)=L_5=hP_3\),
\(h=2bYA-bY^2\), \(L_j=hP_{j-2}\), \(bA=bY\), and a single
numerical clock \(a\) where \(h\) has a nonzero raw read.
The actual terminal is living with \(c_{18}=1,h_{18}=0\),
and physical 17 remains living by the actual \(bA\) floor.
The lagged gain makes \(W\) noninvariant, so it has no
nonzero localized row and \(h\) has at least five numerical
labels, counting \(a\). No grade-six terminal purity is
deduced merely from the rank of \(W\).

## 1. Genuine base, low-label tests and the sole paired exception

The common ghost room is
\[
             K=H_5=H_6=\{g\in G^\circ:h g=0\}.
\]
It is clock invariant because all nonzero raw \(h\)-reads have
clock \(a\). In the \(k=2\) case there is an actual raw origin
marker of original read one (since \(\dim(E_6\cap G)=3\));
in particular the physical origin is a ghost.
In the \(k=3\) case there is no such raw marker.

On living rows put \(w=h/b\). The actual \(BF_5\subset h(C-a)P_2\)
has coefficient room \(S=P_2\) if \(k=2\), otherwise
\(S\subset P_2\) of rank two. The active no-spill result treats
\(S+XS=P_3\) in the latter case. Its only other dimension is
three, giving \(S=pP_1\) for \(p\in P_1\), by \(S\cap XS\).
Use the common notation \(r=3,p=1\) at \(k=2\), and
\(r=2,p\in P_1\) at \(k=3\). Set
\[
                 u=w(c-a)p(c)\quad\text{on living rows}.
\]
Choose a true \(F_5\) lift of \(u\). If an actual \(C^j u\)
with \(j<r\) has been so paid, its next shift, when still
of living head degree less than \(r\), matches a genuine
\(F_5\) lift on living rows; their difference is supported
on ghosts, in \(F_6\cap G=K=H_5\). Inductively all first
\(r-1\) shifts are genuine in \(F_5\), and the \(r\)-th
really lies in \(F_6\). On the regular labels where \(h\)
is active and \(x\ne a\), \(u\) has at least \(r+1\)
effective marks (at least four regular labels, and \(p\)
can lose at most one). Thus
\[
 F_5=K+uP_{r-1},\qquad U_*=K+uP_r,\qquad F_6=U_*+\mathbb R\eta .
\]
The rank of \(U_*\) is six. Every element outside \(U_*\)
has living projection outside \(uP_r\), since the whole
raw kernel is \(K\). Its raw correction is genuine,
not an arbitrary independently clearable stage read.

Let \(N\) be the number of distinct active \(h\)-labels.
For \(N\le10\), paid \(hP_9\) on constants kills every
first pool. At each regular label at least two living
active rows are needed, hence \(N-1\le6\) because there
are fourteen living rows and the terminal is \(h\)-silent.
Put \(\alpha_x=\sum_{c_i=x}h_i u_i\), now using the full
actual \(u\). Testing \(h(C-a)P_2\) against \(uP_r\)
gives the first \(r+3\) moments of \((x-a)\alpha_x\).
Consequently all regular \(\alpha\) pools vanish if
\(r=3\), or if \(r=2\) and at most five such pools can
be nonzero. Then \(h u=0\) also kills \(\alpha_a\);
in particular the raw part of \(u\) belongs to \(K\)
(its actual origin read is zero and its raw \(h\)-read
has just vanished). Gauge \(u\) zero on raw rows.
The localized \(h\) rows now all kill the true
rank-thirteen base \(E_6^0=P_6+U_*\), giving \(N=5\)
and making that base invariant. Each localized \(u\)
has true zero origin read and six zero ordinary moments
from the first \(h\) pools, so it is an actual pure in
\(E_6^0\cap F_6=U_*\). Their span is \(uP_r\) by dimension,
making \(U_*\) an invariant intermediate between
\(F_5,F_6\). This contradicts their paid increase-three
gain. In particular there is no untouched small-label
case for \(r=3\).

The sole small exception is \(r=2,N=7\), with all six
regular labels having \(p(x)\ne0\).
The genuine \(hP_3\) against \(uP_2\) gives six pooled
\(\alpha\) moments on the seven labels.
Not all pools can be zero (seven localized rows would
kill a rank-thirteen base); hence they fill the nonzero
barycentric line and each is nonzero.
In particular \(\alpha_a\ne0\).
This excludes a ghost origin in this exception: at \(k=3\)
such an origin would have all three internal axes in
\(K\), so \(h\) sees only the original origin at \(a=0\)
among raw rows; actual \(u_1=0\) and living \(u\) at \(a\)
is also zero. For a living origin its \(h\)-read cannot
instead be at a regular label, since actual \(u_1=0\).
Thus the only twelve available regular living slots are
all used by the six pairs. Both actual \(u\)-amplitudes
are nonzero on each regular pair. Their \(h\)-reads
oppose, and their distinct \(b/h\) ratios follow from
\(\alpha_x=(x-a)p(x)h_i^2(1/b_i+1/b_j)\ne0\).
This leaves only the high case \(N\ge11\) and this
explicit six-pair exception.

## 2. A late spill by the invariant raw quotient, or by its first failure

Begin with the actual tableau, and whenever appropriate
use the strict **paid** raw quotient from
[the active no-spill proof](../erk12-eighteen-four-zero-active-nospill/README.md#2-remove-any-invariant-late-raw-kernel-without-an-order-claim).
In a current width \(s\), inspect the last five exterior
slots \(s-5,\ldots,s-1\), and let \(S_{\mathrm{tail}}\)
be its raw coordinate kernel of the descended \(h\).
Every vector of this space has a true original \(K\)
lift: insert the latest representative of each already
merged raw group, strictly after original origin, with
the exact same \(h\)-pairing. The original lift is in
\(E_6\) and is pure by the raw moment/anchor test, hence
lies in \(H_6=K\subset F_5\). Its true advance is in \(F_6\).

If some \(A S_{\mathrm{tail}}\) has living projection
outside \(uP_r\), take \(\eta\) to be the **original**
advance of such a lift. It is a true extra grade-six
pure and zero throughout the original prefix before
the current suffix. Indeed it is supported strictly
after the first actual representative of its input.
If instead all those advances have living projection
in \(uP_r\), its degree-\(r\) coefficient is zero:
it vanishes at all preceding nonzero head labels.
There are enough: at \(N\ge11\) at least
\(N-1-\deg p\) living \(u\)-marks exist and at most five
successor slots, leaving more than \(r\) earlier.
In the small case at most two full living pairs can
be after the first suffix slot, so at least four
marks occur earlier. Then the whole advance is raw,
belongs to actual \(K\), and its projected strict
support is still within the suffix. Thus
\(A S_{\mathrm{tail}}\subset S_{\mathrm{tail}}\).
If nonzero, quotient by this invariant subspace:
drop silent raw axes and retain the \(h\)-pooled read
of the active raw group at its latest representative.
It is strict because the section inserts only that
latest physical input, no raw self-tap. Keep every
living row, the transported constant column and all
genuine paid words. The original consequence \(A S\)
pure through grade six was proved before making each
such quotient. No independent rooted order is claimed
thereafter.

Repeat if needed. Either a true late \(\eta\) was found,
or we reach a suffix with no silent raw and at most
one active raw. With \(W=hP_3\) in this quotient, five
active distinct rows give the paid Newton contradiction.
Any silent nonendpoint (necessarily living) gives the
paid fourth and fifth tap contradiction. Any active
repeat at a nonendpoint with different \(b/h\) gives
the same. A raw plus living repeat is of that kind.
The other repeats include a living row, and the
remaining silent possibility is at clock one.
Their true single-clock \(E_6\) column (silent axis or
\(h\)-balanced difference), with a terminal correction
at clock one if needed, is anchored and \(b\)-balanced;
lift it to original \(F_6\) as in the no-spill proof.
It has nonzero living projection at only one clock,
which cannot be in \(uP_r\) with the many effective
labels just proved. Thus it is a true extra \(\eta\)
and has zero read throughout the original prefix
before the current suffix. All support conclusions
refer to originals via the latest-representative lift.

## 3. The original early prefix and its missing raw detector

Use that original physical prefix. The current exterior
has five slots, let \(g\) of them be raw. Because no living
row was removed and the terminal is living, the prefix
has exactly \(14-(6-g)=8+g\) original living rows.
In the original \(E_6=P_6+K+uP_r+\mathbb R\eta\), these
early living rows have only local \(1,u\) reads.
Distinct numerical features there give independent local
conditions and at most two per clock: any dependence of
the genuine \(1,u\) restrictions would give a nonzero
same-clock annihilator in \(W\), since \(\eta=0\) early.
At clock zero, the true original origin already imposes
the anchor. Any extra early zero-clock row with \(u=0\)
would have the same true \(E_6\) read as original origin
and so is also forbidden.
Thus the number of effective living reveals is \(8+g\)
if original origin is raw and \(7+g\) otherwise.

This suffices for \(6+r\) reveals except \(g=0\) in the
\(r=3\) raw-origin branch or in the \(r=2\) live-origin
branch. In those two cases **all original raw \(h\)-active
actors are actually in the early prefix**: any removed
member is earlier than its current latest representative,
and each active group retains one representative.
The row \(h_G=h|_G\), supported on clock \(a\), kills
\(K\) and tests just the \(f(a),v(a)\) local reads.
If this condition were zero or dependent on the early
living reads at \(a\), subtract a suitable linear
combination of those actual rows. If \(a=0\), subtract
also a multiple of the true original origin read to
remove the possible unanchored scalar constant.
This gives a localized row annihilating true \(E_6\)
on the prefix representation. It is nonzero: when
origin is living the raw support is untouched; when
origin is raw and this extra test is needed, the true
raw origin marker with read one implies \(h_G\) is not
supported just on original origin. The contradiction
to no localized \(W\) gives the additional true reveal.
It does not require knowing its earliest physical index.

The entire actual \(e_{18}\in E_6\) has known scalar model
\(\beta XD\), where \(\beta=42b_{18}\ne0\) (use its
ordinary moments; no purity of \(F_6\) at terminal).
Thus
\[
        XD(c)=T+g_0+uQ(c),\quad
        T=(e_{18}+\alpha_0\eta)/\beta,\quad
        g_0\in K,\quad\deg Q\le r .
\]
Both \(T,\eta\) vanish on this original prefix.
At least \(6+r\) effective reveals have just been paid,
using the real invariant \(K\) for the local corrections.

## 4. Fixed delayed exit, including a zero numerator

If \(Q\ne0\), the
[delayed fixed central rule](../erk12-eighteen-three-zero-h-silent-complete/README.md#4-delayed-fixed-comparison-retaining-arbitrary-local-core-masks)
applies for \(r=2,3\). In particular if an early sole
common detector killed the localized input, the whole
early output would give at least \(6+r-t\) distinct
numerator zeros for degree \(5+r-t\); this is the delayed
case and does not ask for a late \(AT\) read.

If \(Q=0\), all measured living clocks are in \(0,Z(D)\).
At other nonzero clocks the formal constant reads all
clear by \(K\); the only possible foreign head condition
there is at the actual raw clock \(a\), since every
internal silent raw axis clears. Numeric zero adds at
most one further head-only mark, because \(f(0)=0\).
On any of the five model nodes \(\xi\), its first read
cannot be only constant: the true scalar cardinal at
\(\xi\) with zero head would otherwise have nonzero
fixed integral at a zero strict output. If the first
read is head-only, a later independent constant read in
this same early prefix is impossible by the same cardinal
test on the two detectors. A model node with only such a
read still has a free scalar cardinal at head zero, and
the only such unsettled raw node can be \(a\).
No completion can precede all five genuine model openings:
a free scalar axis at an unopened different model node
would have a nonzero primitive at the completed node.
Thus if fewer than five opened we would see at most
four openings, one possible extra raw head-only mark
and one zero-clock head mark, fewer than the paid
\(6+r\) reveals. Hence all five nodes open within the
prefix, each with a finite nonzero tie \(f=zv\).

There are now only at most two head-only exterior
marks throughout the tested prefix, at \(0,a\).
The whole
[rank-two zero-numerator flag calculation](../erk12-eighteen-two-ghost-f6six-aligned-r2-forward-quotient/README.md#3-zero-q-five-actual-openings-and-head-only-marks)
uses exactly these true scalar/head ties, the grade
shift \(P_1\) to \(P_2\), and the existence of three
events after the openings; it forces distinct nonzero
foreign marks at 1 and \(7/12\). We have at most one
nonzero foreign mark, contradiction.
For \(r=3\) the
[rank-three zero-numerator flags](../erk12-eighteen-two-ghost-f6six-aligned-r3-full-complete/README.md#4-closing-the-two-head-only-marks)
similarly exclude either one or two early marks.
With none early, the first two subsequent events must
be distinct marks 0 and 1 by full-support \(P_2,P_1\)
rigidity (neither may be an interior completion).
Their two multiplier profiles are incompatible by the
fixed derivative signs. If fewer marks are available,
the required steps themselves are impossible.
All these tested slot counts are within the proved
physical prefix. Thus \(Q=0\) is also impossible.

This closes both active spill cases and completes the
real exactly-four \(f_6=7\) branch. The portable module
checks the physical prefix and head budgets. No new
scalar replay is needed; all used fixed integral and
word receipts are the released ones.
