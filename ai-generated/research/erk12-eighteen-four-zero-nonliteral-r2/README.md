# Four zeros: the nonliteral aligned rank-two terminal core

**Result.** A strict real width-eighteen ERK tableau of ordinary
rooted order at least twelve, with exactly four zero output
weights, \(f_6=6\), \(k=\dim(F_5\cap G)=2\), forward length
\(r=2\), and \(bA=b(I-C)\), cannot have a nonliteral terminal.
The [literal exits](../erk12-eighteen-four-zero-both-raw-r2/README.md)
and the [nonaligned exit](../erk12-eighteen-four-zero-stable-first/README.md)
therefore finish **all** exactly-four \(f_6=6,k=2,r=2\).
Other nonliteral ranks and the unrestricted width bound are
separate. In particular two genuine unmatched raw exterior
stages, not one, are accounted for here.

Grades equal rooted sizes minus one. Let \(B=\operatorname{diag}(b)\),
\(G=\ker B,\ C=\operatorname{diag}(c),\ Y=I-C\), and use actual
\(E_j,F_j,L_j\). The [four-zero ingress](../erk12-eighteen-four-zero-ingress/README.md)
gives \(K=H_5=H_6\) of rank two inside the invariant three-room
\(U\), \(F_5=U+wP_1,\ F_6=U+wP_2\).
Here \(P_j\) denotes scalar polynomials through degree \(j\).
Actual \(E_6\) rank is thirteen. Alignment and nonliteral
terminal imply minimum backward rank four (full gives a
literal terminal) and
\[
       h=2bYA-bY^2,\quad L_j=hP_{j-2}\ (2\le j\le5),\quad
       c_{18}=1,\quad h_{18}=0 .
\]
Noninvariance of \(L_5\) by its lagged gain implies that \(h\)
has at least five distinct active labels.
As in the
[three-zero terminal-core proof](../erk12-eighteen-three-zero-f6six-r2-terminal/README.md),
\(F_3\subset U\subset F_4\), with either \(F_4=U=F_3+CF_3\)
or \(F_4=U+\mathbb Rw\). The living line \(\sigma=BU\) is
localized and genuine through \(\operatorname{Ann}(E_7)\).
Since \(hP_3\) has no localized row, \(W=\operatorname{Ann}(E_6)
=\mathbb R\sigma+hP_3\) by rank. The nonliteral terminal
condition now means \(\sigma_{18}\ne0\), so this line is at
clock one. At that clock the \(h\)-component, if present, remains
independent modulo \(\sigma\) by the terminal read.
Consequently \(\operatorname{Ann}(\mathcal E_{6+j})
=\mathbb R\sigma+hP_{3-j}\), \(0\le j\le3\), for the actual
clock-generated \(\mathcal E_j\). In particular
\(E_7=\mathcal E_7\) of rank fourteen and
\(\mathcal E_8=E_8\cap\ker\sigma\);
\(\mathcal E_9\) has only the localized row line \(\sigma\).
The genuine three-mask one-line argument in the cited terminal
core proof excludes \(f_4=3\) with precisely these ranks,
without using a bound on the number of raw axes.

## 1. Two literal raw axes and at most one unmatched raw at clock one

The subspace \(E_6\cap G\) with original origin read zero
equals \(K\) by its six ordinary moments and anchor.
Thus its rank is \(2+\epsilon\), \(\epsilon=0,1\), and the
raw restriction of \(W\) has rank \(2-\epsilon\).
Since \(\sigma\) is zero on all raw rows, \(h\) sees precisely
\(2-\epsilon\) distinct raw clocks. Therefore
\[
       K=\{q\in G:q_1=0,\ hq=hCq=0\}.
\]
This holds even for an original raw origin not in \(E_6\).
Choose an actual \(u\in U\) at clock one with \(Bu=\sigma\);
we now use \(f_4=4\). For \(q,q'\in K\), the true grade-eight
products \(qq',qu,qw\) remain raw and orig-anchored, and their
\(h,hC\) reads vanish by grades \(8+2,8+3\).
They therefore belong to \(K\).
In particular \(K\) is a coordinate algebra of two disjoint
uniform raw masks (interpolate their distinct nonzero readings),
each single-clock. Both \(u,w\) can be cleared on those
supports by the same products. If a raw mask had two members
their contrast would then annihilate \(\mathcal E_9\) and
be a raw localized row, impossible. Thus **both** masks are
literal axes, and every other internal raw read of \(h\) is
nonzero (otherwise that internal literal axis is an
anchored raw pure in \(K\)).

There are exactly two unmatched raw rows. If \(\epsilon=0\)
both are \(h\)-active at distinct clocks, by the rank two
raw restriction. If \(\epsilon=1\), one is original origin
and the other is internal (original origin cannot be in
\(K\)). In either case at most one unmatched raw can have
clock one, and that row is internally \(h\)-active.
The original raw origin, if present, still has true
\(w_1=0\) by anchoring. We do not infer its \(h\)-read.

Now the
[terminal-core normalization](../erk12-eighteen-three-zero-f6six-r2-terminal/README.md#2-uniform-opposite-pair-at-terminal-even-with-the-third-ghost)
applies. For the exact guards: set \(w_{18}=0\), clear the
two literal raw axes, and use \(Bw=hR,\ \deg R\le2\),
and \(\sigma A=hS,\ \deg S\le3\) from the actual annihilator
and terminal read. The grade-eight \(uw,w^2\) lie in
\(\mathcal E_8\) from \(h(u^2)=h(uw)=0\).
The only localized annihilator at clock one is \(\sigma\),
so multiplication by \(w\) makes \(w=0\) on the living
core. The possible single unmatched raw at clock one
cannot be in the nonzero \(u\) support: \(h(uw)=0\) would
make its \(w=0\), and with two supported lives
\(h(u),h(u^2)\) force the same \(u\), giving too many
localized contrasts; with three, there are four rows
reading only \(1,u\), also too many.
A possible nonuniform core triple then has exactly
thirteen exterior physical features after the two literal
axes are removed, here with two unmatched raw rows.
Its fixed \(XD\) indicator and square argument counts
all thirteen actual features and uses ordinary first
head moments only on living rows. In its zero square
leakage case, a dormant actual raw mismatch is also
pure-silent (off all masks and \(w=0\)).
Thus that entire triple is excluded exactly as in the
three-zero proof. The remaining core is a genuine
uniform opposite living pair \(s=e_p+e_{18}\), at one,
on which \(h=w=0\). The three total masks remain
actual donors; all fourteen exterior rows are retained.

## 2. The same exterior elimination, with the two raw guards

The genuine first comparison relation and actual square give
on the fourteen exterior features
\[
 F=wQ,\qquad w^2=H+wT,\qquad
       F=XP_*,\quad \deg Q\le3,\quad \deg T\le4 .
\]
Here \(P_*\) is the fixed orthogonal \(J_5\) or its pencil
\(J_6+\tau J_5\) for weight \(X\,dX\);
\(\deg H\le8\), reducible to six when \(\deg F=7\)
by the two actual aliases \(F,XF\).
Each feature \((c,w)\) is distinct and at most two
occur at one clock by the only localized comparison
row \(\sigma\). The actual \(\mathcal E_8\) square is
available because \(w=0\) on the entire core pair.

If \(Q\ne0\) and \(F^2-FQT-HQ^2\) is identically zero,
use the [already checked number-field/pencil exit](../erk12-eighteen-two-ghost-f6six-minimum-terminal-pair/README.md#2-identically-zero-case-actual-first-columns-and-the-pencil).
Each of its three physical mismatch axes is truly in
\(E_6\) by degree-two localization of the grade-four
contrast, so \(h\) vanishes there. Any unmatched internal
raw has \(h\ne0\), so cannot be a mismatch; if original
origin is raw and is a mismatch its true \(w=0\) already.
Thus all three mismatch sites are again pure-silent,
and the exact causal omitted-factor replay applies
with either ghost-origin placement.

If the displayed eliminant is nonzero, the same
degree-fourteen root/multiplicity saturation pays the
nonzero Jacobian and its exterior residue row \(1/\Delta\).
It annihilates \(\mathcal E_9\) and is supported outside
the pair and raw axes, so is proportional to \(h\).
Thus every exterior read is \(h\)-active, including both
unmatched raws. Every dormant exterior feature \(w=0\)
has clock a root of \(R\) from \(Bw=hR\), even if raw.
So there are at most two dormants including true origin.
We do not infer \(w=0\) at any raw merely from \(Bw=0\).

If \(Q=0\), fourteen features force seven doubled
roots of a degree-seven \(F\). The paid \(hP_9\) tests
make every first \(h\) pool vanish. At clock zero
true origin has \(w_1=0\); its other peer has nonzero \(w\)
and cannot be living, since then \(R(0)\ne0\) and
\(h_1=0\), contradicting balance and that nonzero head.
Thus the other peer is an unmatched internal raw
with \(h\ne0\); original origin may itself be the
other raw. Their \(hw\) pool is nonzero. From the
six genuine \(hwP_5\) moments on all seven pairs
(\(hP_3\) against \(wP_2\)), each pool is nonzero
by the barycentric line, so every exterior row is
\(h\)-active. At a nonzero doubled label with two living
peers both are nonzero heads: otherwise \(R=0\)
would make both \(w=0\). At a nonzero doubled label
with the second unmatched raw, its living peer has
\(w=0\) since \(R=0\) there; the raw has nonzero \(w\).
This yields at most one dormant besides true origin,
the same upper bound needed for the causal source count.

## 3. Original physical suffix and fixed forward cut

The
[three-mask source placement and physical six-slot suffix](../erk12-eighteen-three-zero-f6six-r2-terminal/README.md#4-actual-suffix-and-fixed-forward-closure)
now transfer exactly. Every source with nonzero affine
exterior flux is at most physical 5: its earlier head
reads are all at a single root, and the positive actual
dormant primitive and first same-clock repeat test
allow at most one earlier exterior head.
An unused later raw source deletes, and an unused
earlier pair actor later than 5 can be moved to
penultimate, violating the actual \(bA=bY\) floor.
The proof uses all fourteen exterior coordinates,
with no nonzero-weight premise for a particular
exterior reveal. Hence physical 13–17 are \(h\)-active
exteriors. The genuine Newton-tail contradiction for
five distinct clocks divides by \(h\), not by \(b\).
For a repeated nonzero clock the genuine localized
grade-six \(F/(X-\gamma)-wQ/(X-\gamma)\), with
the three masks cleared, has nonzero fourth and
fifth taps unless \(\gamma=1\), by the same real
Jacobi norm. The repeat cannot be clock zero, since
true origin is one of its at most two exterior
features. Thus both exterior clock-one peers are
late, \(F=X(X-1)D\) up to scale, and if \(Q\ne0\)
divide its clock-one factor to get \(XD=wq\)
off those late peers. At least eight nonorigin actual
exterior reveals occur before physical 13.

For \(q\ne0\), the same nonzero-numerator central
rule applies, including a zero ghost head which can
make \(q(0)=0\). At an early interior common root
the first actual amplitude cannot be zero, by the
true localized input \(XD/(X-\gamma)-wq/(X-\gamma)\):
all earlier predecessors including the raw ones clear,
both exterior endpoint peers are later, and the
fixed primitive at \(\gamma\) is nonzero. If the
second peer is dormant it still completes the same
genuine two-read flag; unequal features are saturated.
Thus both unmatched raw stages are handled without
assuming their head signs or discarding the actual
root on a raw/living shared clock.

For \(Q=0\), all early interior nodes again have a
nonzero first amplitude, even if the living peer
of the second unmatched raw is dormant: apply the
true grade-five anchored scalar cardinal to its first
read with head zero. All earlier exterior reads at
other model nodes and at zero vanish, real masks
clear, and the endpoint peers are later.
A zero first amplitude would force the fixed diagonal
primitive zero. Every later distinct amplitude
gives a genuine completion. There is at most one
early foreign head-only mark, at zero, regardless
whether its two peers include one or two raws.
The [same true fixed zero-numerator rules](../erk12-eighteen-three-zero-f6six-r2-terminal/README.md#4-actual-suffix-and-fixed-forward-closure)
now apply: all five openings precede completions,
no early zero mark is permitted, the first later
event could only be a zero mark, and its fixed
monomial integral profile forbids the necessary
next event. The identical eight-reveal count
pays all these cuts in the original physical tableau.

Thus the nonliteral rank-two chart is exhausted.
The portable module checks the protected raw-rank,
feature and physical budget arithmetic. No additional
scalar replay is required beyond the cited checked
three-zero terminal-pair packet.
