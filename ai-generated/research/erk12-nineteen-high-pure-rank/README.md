# The width-nineteen ERK12 rank ledger and its highest-quintic exclusion

**Result.** A strict real nineteen-stage ordinary rooted order-twelve
ERK tableau can have only
\[
          (f_5,f_6)=(5,6),(5,7),(6,7),(5,8).
\]
In the last case the actual first adjoint is aligned, the true
numerical ranks through grades six to ten are \(15,16,17,18,19\),
and there must be at least one repeated living clock and a
genuine living grade-six pure outside the living clock spread
of grade five. A repeated clock does not require equal rooted
values. No new unrestricted stage endpoint is claimed:
the real interval remains **19–21**.

All indices are original physical indices, unless an explicitly
intertwined strict linear quotient is used as a temporary detector.
Grades equal rooted sizes minus one. Write \(c=A\mathbf1\),
\(C=\operatorname{diag}(c)\), \(Y=I-C\), \(b\) for the ordinary
output row, \(B=\operatorname{diag}(b)\), \(G=\ker B\),
and \(E_j,F_j,L_j\) for the genuine numerical, pure, and backward
spaces. A living row has \(b_i\ne0\); a raw row has \(b_i=0\).
Put \(H_j=F_j\cap G\), \(P_j=\mathbb R[X]_{\le j}\), and let
\(J\) be primitive from numerical zero.

## 1. Adjoints and exact degree caps

By the [ordinary order-twelve flags](../../lower-bounds/paid-beta/05-PAID-ORDER-TWELVE.md),
\(E_j=P_j(c)\oplus F_j\) through grade six,
\(f_5\ge5,\ f_6\ge f_5+1\), and \(\dim L_5\ge4\).
Set \(W=\operatorname{Ann}(E_6)\); then
\[
    4\le\dim L_5\le\dim W=12-f_6,\qquad
    \dim(F_5\cap G)\ge f_5+f_6-12 .
\]
The latter inequality uses the true \(BF_5\subset W\) product
at cost \(5+6\le11\). The nineteen-stage lower bound already
proved for real coefficients means that \(b_{19}\ne0\) and
that \(c_2\ne0\): deleting a final zero weight needs no
condition on its former taps; if \(c_2=0\), the strict
second row is an exact all-grade copy of the first, so it
can be causally merged and their weights pooled. Neither
observation asserts deletion of a general internal raw row.

If \(bA-bY\ne0\), strict backward growth gives
\(\dim L_5\ge5\). Thus \(\dim L_5=4\) forces \(bA=bY\),
\(c_{19}=1\), and \(L_j\) of rank \(j-1\) for \(2\le j\le5\).
The genuine minimum orbit has \(h=2bYA-bY^2\) and
\(L_j=hP_{j-2}\); the one-dimensional invariant case is the
same order-twelve scalar chronology as in the
[minimum-adjoint proof](../erk12-eighteen-two-ghost-f6six-minimum-backward/README.md).
The
[width-independent invariant lagged lemma](../erk12-eighteen-invariant-backward-lagged-exit/README.md)
at \(n=5\) excludes invariant \(L_5\), since here its rank
gain from \(L_4\) is one, not two. Thus \(h\) has at least
five distinct active labels. If \(f_6=8\), all of \(W\)
equals this \(L_5\), and \(e_{19}\in E_6\) since the true
rows \(hP_3\) vanish at terminal. The actual weighted order-eleven row \(\beta=bA=bY\)
must reach physical position 17 by the
[paid weighted floor](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md).
This does **not** automatically protect physical 18.

**The unprotected penultimate branch.** If \(\beta_{18}=0\),
then \(h_{18}=-b_{18}Y_{18}^2=0\) by strictness
and \(\beta_{19}=0\). Hence both literal axes \(e_{18},e_{19}\)
are in \(E_6\). Also \(b_{19}A_{19,18}=(bA)_{18}=0\),
so the whole outgoing column 18 is zero. If \(b_{18}=0\),
deleting it contradicts the proven width-eighteen exclusion.
Thus \(b_{18}\ne0\), and \(\beta_{18}=0\) gives \(c_{18}=1\).
The genuine product tests of the two axes with \(F_5\) make
both \(F_5\) stage reads zero. Therefore all original rooted
vectors through grade five agree on these two physical rows.

If \(b_{18}+b_{19}\ne0\), replace only row 19 of the identity
by \((1-a)e_{18}^{\mathsf T}+a e_{19}^{\mathsf T}\),
where \(a=b_{19}/(b_{18}+b_{19})\), obtaining an invertible
lower triangular matrix \(S\). The tableau
\(A'=SAS^{-1},\ b'=bS^{-1}\) stays strict, and \(S\mathbf1=1\).
Its rooted vectors are precisely the old ones acted on by
\(S\) through grade eleven. Extension commutes by conjugation;
at a rooted sum (pointwise product) of total grade at most
eleven, at least one factor has grade at most five and
has equal reads on 18 and 19. The affine row therefore
commutes with that product. This proves the claim by rooted
induction, with no higher profile assumption. Now \(b'_{18}=0\)
by the choice of \(a\), and column 18 is still zero because
the original last two columns were zero and \(S^{-1}\)
preserves their coordinate plane. Deletion again contradicts
the width-eighteen theorem.

Consequently \(b_{18}=-b_{19}\). The actual indicator
\(s=e_{18}+e_{19}\in E_6\) is genuine pure by the origin
anchor and all ordinary moments at its one zero-pooled clock.
On these two rows its reads already span the diagonal scalar
line. Because the two individual axes are in \(E_6\), the
projection of \(F_6\) to these rows must have rank two,
not one. Its last-two-zero subspace then has rank six,
and contains all \(F_5+CF_5\). If \(f_5\ge6\), this is
impossible: in growth at most two \(F_5\) cannot be
clock invariant by the
[invariant intermediate gain](../erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate),
so its clock spread has at least seven dimensions.
Thus the unprotected branch forces \(f_5=5\) and
\(\dim(F_5+CF_5)\le6\). It already has a repeated
living clock and a genuine living spill, since its true
last-two-zero base cannot contain the living projection
of \(s\). Its actual weight \(\beta\) reaches exactly
position 17, not 18.

In the remaining protected case \(\beta_{18}\ne0\),
the last two original rows are living with distinct
clocks \(Y_{18}\ne0,\ Y_{19}=0\), and
\(h_{18}=-b_{18}Y_{18}^2\ne0\).

At \(f_6=8\), **also in the unprotected case**, successive
clock spans have annihilators \(hP_{3-i}\) for grades
\(6+i,\ 0\le i\le3\). Indeed \(q\) and its required
consecutive marks must lie in \(P_3\) on at least five
distinct active labels, so each mark drops one degree.
The genuine \(L_{5-i}\) cap makes these the actual spaces.
One further mark kills the last rank-one annihilator, so
\(E_{10}\) is full. In particular, for a genuinely paid
\(v\in E_j,\ 0\le j\le3\), the actual product row
\(h\odot v\) kills \(E_{9-j}\) at cost \(2+j+(9-j)=11\).
It follows that the restriction of every such \(v\) to
the \(h\)-active stages is a genuine numerical polynomial
in their clock of degree at most \(j\). No assumption on
repeated raw clock or signed ordinary weights is involved.

There is a second useful tight-band chart: at \(f_6=7\)
and nonalignment, \(W=L_5\) has rank five, \(L_j\) has rank
\(j\) through five, and \(W\) is noninvariant by the same
lagged debit. If the true \(\ell=bA-bY\) sees at least five
distinct clocks, then \(W=\ell P_4\); noninvariance forces
at least six. Its consecutive clock spans reach actual
ranks \(14,15,16,17,18,19\) at grades \(6,\ldots,11\).
In that case \(\ell\odot E_j\subset\ell P_j\) for \(j\le4\)
by the genuine \(1+j+(10-j)=11\) grade test. This assertion
does not discard the noncyclic nonalignment charts.

## 2. The no-spill transfer with two protected living positions

For this section and the remaining exclusions assume \(f_6=8\)
and the actual protected guard \(\beta_{18}\ne0\).
The
[protected three-pool lemma](../erk12-eighteen-f6seven-universal-nospill/README.md#1-the-strengthened-three-pool-bound)
works unchanged at width nineteen. For clarity the reason is
that it uses only the full \(W=hP_3\), two original living
positions with different clocks, and actual rooted payment.
In each current strict paid quotient, the raw local \(h\)-pool
kernel \(J_0\) on the last five exterior slots lifts by latest
representatives to actual \(H_6\). The suffix is after origin
as there are at least seven living rows: the positive
\(\int(1-X)p^2\) Gram on \(P_5\) requires six living clocks
off 1, in addition to physical terminal. The true advance is
pure through grade seven and has at most five possible
successors including the two protected living positions.
Degree-four ordinary tests kill all separate living pools.
At most three \(h\)-pools remain: if all three other slots
are raw the two protected live slots cannot make a same-clock
pair, and otherwise charge each possible pool to a raw slot
or to a pair of living successors. The true grade-seven
\(hP_2\) kills all three.

If the full living \(F_6\) projection equals the living
projection of \(F_5+CF_5\), then locally its pure portion is
generated by \(h_i/b_i\) (from \(BF_5\subset hP_3\)).
Two living peers there have distinct ratios, and a third
is impossible by the absence of localized rows of \(W\).
The two paid pools therefore kill the living advances.
The same is automatic when all living clocks are distinct,
without the no-spill premise. Thus \(J_0\) is invariant;
quotienting by latest representatives, keeping every living
stage and its true original order, terminates when no silent
raw or repeated active raw exterior slot remains. The actual
word tests and grades descend, as in that packet. These are
linear paid quotients with transported constant, not new
ordinary tableaux.

Five active distinct final exterior slots fail the
[unnormalized Newton tail](../erk12-eighteen-paid-h-tail/README.md).
A silent living nonendpoint, or an active repeat off unit
with different \(b/h\), fails the genuine fourth-tap theorem.
In the no-spill case all ratios at a living repeat differ;
a raw/live repeat always has different ratios. The unit
remainder gives an actual late \(E_6\) axis or balanced pair
with nonzero \(b\)-read at clock one. Subtracting that read
by literal \(e_{19}\) makes it genuine pure through six by
its ordinary moments and anchor, with a nonzero physical
terminal read. This contradicts the no-spill terminal-zero
condition: every \(F_5\) read there vanishes by the paid
test with \(e_{19}\), and so does its spread, hence so does
the full living \(F_6\) projection. With distinct living
clocks no unit exterior living row even exists.
Consequently the protected chart has a genuine living spill
and a repeated living clock.

In particular under protection \(f_5=7\) is impossible.
The true invariant-forward intermediate lemma forbids
\(F_5\) invariant in growth one, and therefore
\(F_6=F_5+CF_5\), the forbidden no-spill case.

## 3. Six quintic pures with a living component: one stable spill

Assume \(f_5=6\) in the protected chart. Write
\(k=\dim H_5,k'=\dim H_6,r=\dim BF_5>0\), and \(g\) for
the number of distinct active raw \(h\)-clocks. Because
\(W=hP_3\) and \(BF_5\) is raw-zero,
\(r+g\le4\). The nonzero \(BF_5\) cannot be clock invariant
(no one-clock row lies in \(W\)); its living \(C\)-spread
gains at least one. Another dimension must be a living spill
by section 2. The two-dimension actual growth gives
\[
 k'=k,\quad K=H_5=H_6,\quad k+r=6,\qquad
 \text{living spread gain}=1,\quad\text{living spill}=1 .
\]
The invariant \(K\) is the anchored raw \(hP_3\)-kernel.
Its rank \(k=z-g-\epsilon\) gives \(z\le2k-1\le9\).
Here \(\epsilon\) is the genuine raw-origin line dimension.

The payment for actual head marks follows the
[one-spill packet](../erk12-eighteen-five-zero-one-spill/README.md)
with the following explicit rank substitutions. The
coefficient space in \(P_3\) of the living image has dimension
\(r\) and spread gain one, so equals \(pP_{r-1}\),
\(\deg p\le4-r\). This standard one-escape identity for
polynomial multiplication follows by extending a maximal
chain \(p,Xp,\ldots\) in the space; there is no nonzero
finite \(X\)-invariant core. The polynomial \(p\) vanishes
at all \(g\) active raw labels. Pick a genuine \(u\in F_5\)
with \(Bu=hp(c)\). To pay each later mark \(C^j u\), \(j<r\),
compare with a grade-five lift of its living image after
marking the previous one. Their difference is an actual raw
pure in \(H_6=K\), hence already grade five. Thus the genuine
banks are
\[
 F_5=K+uP_{r-1},\qquad U_*=K+uP_r,\qquad
 F_6=U_*+\mathbb R\eta_0,\qquad \dim U_*=7 .
\]
The first two are terminal-zero; we do not claim this for
the last. The exact base annihilator
\((P_6(c)+U_*)^\perp\) has rank five, one above \(W\).

The one-spill proof of at least six \(h\)-labels still
applies, for all \(1\le r\le4\). If only five, the genuine
first \(hP_9\) and \(huP_{r+3}\) moments kill all separate
pools. They make the base annihilator exactly the five
independent localized \(h\)-rows. The raw part of \(u\)
then belongs to \(K\): it is anchored, and at any active
raw clock the living \(u\) was zero, so its separate
\(h\)-pool is zero too. Gauge it away. Each remaining
clock-localized \(u\) lies in that invariant base,
has zero \(b\)-moments from the separate \(h\)-pools,
and is therefore genuine pure in \(U_*\).
This makes \(U_*\) itself clock invariant; the actual
intermediate gain for \(F_5\subset U_*\subset F_6\)
would be at least three, not two. So there are at least
six \(h\)-labels and \(r+2\) actual living \(u\)-labels.
As in the old proof, at most one living fibre has a
dependence in its local \(1,u\) reads: two independent
localized dependencies in the rank-five base
annihilator would combine into a row in \(W\) at at
most two clocks, impossible for \(hP_3\).

The old late-spill selection now works with the same
true grades. The raw local suffix kernel is in grade-five
\(K\), hence its actual \(A\)-advance is through six.
If it leaves \(U_*\), choose that true advance as a
late \(\eta\). Otherwise the separate \(b,h\)-pool tests
clear living reads on every nonexceptional fibre (at
active raw labels \(p=0\), so no living \(u\)-read
there), and a nonzero \(uP_r\) cannot be confined to the
sole exceptional fibre. This proves the invariant raw
quotient until the actual late spill occurs. If no such
advance was found, the same final paid tail yields a
late same-clock grade-six pure with nonzero living
projection, via a nonendpoint equal-ratio contrast or
an endpoint compensation at literal terminal. This
pure is outside \(U_*\) by the \(r+2\) head labels.
All quotients preserve the two protected living slots
and use actual latest representatives.

## 4. Six wholly raw quintic pures: one late repeated living pair

Assume instead \(F_5\subset G\), still \(f_5=6\)
and under protection. Since a living spill is required,
\(\dim H_6\le7\). If it were six, \(H_6=F_5\)
would be invariant since \(CF_5\subset H_6\), contrary
to the intermediate debit. Thus it is seven.
Likewise \(H_6\) itself cannot be invariant (it is a
genuine intermediate), so there are at least five
active raw \(h\)-clocks. This gives \(z=11+\epsilon\)
and \(z\le12\) by the living score floor.
At \(z=12\) all seven lives would be on different
clocks, excluded in section 2. Therefore \(z=11\),
\(\epsilon=0\), eight lives with exactly one repeated
pair, and original origin is living: a raw origin
coordinate functional could not be in the raw
\(hP_3\) restriction with at least five active labels.

The true one-escape \(H_6=F_5+CF_5\) yields
\[
 F_5=U+wP_{r-1},\qquad
 H_6=U+wP_r,\qquad
 U\subset G,\quad \dim U=6-r,\quad 1\le r\le6 .
\]
It has at least \(r+2\) effective raw head labels.
Hence any localized raw pure lies in \(U\), which is
exactly the separate raw \(h\)-pool kernel. This
uses the true orthogonal \(hP_3\) condition and
anchored separation, not deletion of all raw coordinates.

The
[old all-raw late-spill selection](../erk12-eighteen-f6seven-complete/README.md#2-a-genuine-late-grade-six-pure-carries-both-living-peers)
applies in the following slightly stronger form.
A suffix raw-kernel lift is in actual grade-five \(U\).
If its genuine \(A\)-advance has a nonzero living part,
**take that advance itself** as \(\eta\), even if a
same-clock raw tap contributes to a separate \(h\)-pool.
Its ordinary pools are zero, so its living part is
precisely the sole repeated living pair, both physically
late. The raw portion need not be supported at that
clock. Otherwise all advances are raw; the separate
\(h\)-pool bound proves invariance and permits the same
strict raw quotient. If the spill has not yet occurred,
the last paid tail gives either a later same-clock
pure contrast or a literal-terminal compensation.
This makes \(\eta\) late, with both actual living
peers of the sole repetition among its living reads.
Only its early zero and living support will be used.

## 5. Shared delayed comparison, including length six

In both cases write \(K_0\) for the actual invariant
core (visible \(K\) or wholly raw \(U\)); its rank is
\(6-r\). Write \(v\) for the actual head (\(u\) or \(w\)).
The literal terminal has model \(\gamma XD\),
\(\gamma=42b_{19}\ne0\) (the anchor and five \(Y P_4\)
tests). Normalize \(T=e_{19}/\gamma\) and write the
true relation
\[
              XD(c)=T+k_0+vQ(c)+a\eta,\qquad
                    k_0\in K_0,\quad Q\in P_r .
\]
Both \(T,\eta\) vanish on the original measured prefix.
With \(m\) removed original raw coordinates at or
after its end there are \(13-m\) earlier originals.
Each later removal supplies an independent genuine
\(K_0\) vector \(e_i-S\pi e_i\) supported at or after
the cut by the latest-representative section. Thus
the rank of \(K_0\) restricted to the prefix is at
most \(6-r-m\). The local true \(E_6\) reads are
\(1,v,K_0\) since \(\eta=0\) here; no localized row
of \(W\) exists. After the original origin anchor
there are at least \((13-m)-(6-r-m)-1=6+r\)
actual effective nonorigin reveals.

If \(Q\ne0\), the
[delayed comparisons](../erk12-eighteen-five-zero-one-spill/README.md#3-the-true-early-rank-and-the-nonzero-numerator)
at lengths one and two and the
[larger central cuts](../erk12-eighteen-three-zero-growth-complete/README.md#2-nonzero-numerator-the-same-central-cuts-at-larger-length)
at larger length use only the actual flag on this
prefix. At a common root \(\xi\), the localized
grade-five input \(XD/(X-\xi)-vQ/(X-\xi)\)
clears every different earlier fibre by the invariant
core. A first detector cannot be head-silent by its
fixed nonzero diagonal primitive. If it kills that
localized input, a second independent local read
would likewise force the same impossible zero
primitive with two strict zero outputs. Thus the
only further concern is a lone degenerate detector.
It would clear the input on the whole prefix, and
produce at least \(6+r-t\) zeros of the output
numerator of degree at most \(5+r-t\), where \(t\)
is the number of common interior roots. For \(t<5\)
the zero numerator forces the impossible zero
primitive at a noncommon model root.

For \(t=5\) only the wholly raw case occurs.
At least two early living rows on different clocks
remain, since eight are retained and both members
of the only repeated pair are late. The displayed
relation with \(v,K_0\) raw puts those rows on
\(0,Z(D)\); at least one is a living interior
model row at \(\gamma_0\). Its actual read of the
localized input at its clock is nonzero, since
\(v,K_0\) are raw. A degeneracy at its first local
detector would require a second independent read,
already prohibited by the preceding two-output
test. Thus the \(\gamma_0\) tie is nondegenerate.
If a different node \(\xi\) is lone-degenerate,
its localized input's zero-output numerator
forces its scalar primitive at \(\gamma_0\)
to vanish by that tie, contradicting the fixed
nonzero off-diagonal. This earns the actual
nondegenerate first common ties before using
any of the central ranks.

The central derivation is unchanged at \(r=6\):
the true numerator degrees are \(r+4-t,r+5-t\),
the kernel has one free scalar axis for each
unbegun common root, and after \(m\) effective
reveals the polynomial exponent is \(r+4-m-u_*\)
for \(u_*\) unbegun common axes. At the central
cuts \(m=r+2,r+3\) the exponents are \(2-u_*\),
\(1-u_*\), independent of the length. All the
listed fixed rigidity or invertibility cases for
\(0\le u_*\le4\) therefore transfer (including
the next actual event), with no new scalar gate.
If five common axes are still free, only the
wholly raw case needs the extra exit. There are
at least two early living actors with different
clocks, as eight are retained and both peers of
the only repeated pair are late. All early living
clocks are in \(0,Z(D)\) by the displayed relation
and the wholly raw \(v,K_0\), so at least one is
an actual interior model constant. Such a read
forces a first common opening in the measured
prefix by the localized diagonal test. Before
it at least \(r+3\) normal roots already kill
both numerators (degrees \(r-1,r\) for \(t=5\)).
At the opening the input fills the five free
model values while output has the new vanishing
model coordinate by the nondegenerate tie.
The fixed invertible five-node primitive cannot
map into that four-coordinate space. This last
argument allows \(Q/D\) affine, as needed at
length six, and does not equate its leading
degree with the old length-five case.

If \(Q=0\), there is at least one early genuine
model constant: all early living clocks are in
\(0,Z(D)\), and at most two early lives can
share zero (only the base \(1,v\) reads at a
clock, no localized annihilator). In the visible
case \(z\le9\) leaves at least four early lives.
In the raw case early living clocks are distinct
and at least two survive the cut, as above.
A missing model constant leaves its actual
anchored scalar cardinal free on the whole
prefix. It forbids every completion by its nonzero
off-diagonal primitive. The \(6+r\) reveals then
leave at least \(r+2\) distinct head-only marks
besides the at most four observed model constants.
Their \(r+1\) roots kill the output head. Use that
free cardinal through these marks and one observed
model constant to contradict its nonzero fixed
off-diagonal primitive. Thus all five constants
are observed, and the diagonal and later-constant
checks give five mixed openings before any
completion, with the genuine same fixed scalar
flags.

For \(r=1,2\) use the
[one-spill zero-numerator exits](../erk12-eighteen-five-zero-one-spill/README.md#4-zero-numerator-and-the-five-actual-openings).
At length two the actual \(E_7=E_6+CE_6\) displays
only the extra \(\eta,C\eta\), both zero on the
measured prefix; the literal \(T\) pays the true
\((X-1)XD,J(XD)\) aliases. At length three use the
[all-early-mark rule](../erk12-eighteen-six-pure-complete/README.md#3-length-three-all-numbers-of-early-head-only-marks).
For the visible length four there is at most one
nonzero foreign head-only mark since \(r=4\) gives
\(g=0\), and \(\dim(G/K)=g+\epsilon\le1\).
Numerical zero gives at most one more. This is the
same at-most-two-mark input to the standard
[two-completion rigidity](../erk12-eighteen-five-zero-literal-growth/README.md#3-zero-numerator-and-a-missing-node-degree-two-rigidity).
For wholly raw \(r\ge4\) each nonzero foreign mark
spends one distinct dimension of the actual local
\(U\): all active raw peers there must be reached,
else the remaining one would permit every earlier
raw read to clear. Their pooled \(h\) on the
constant is zero, so at least two active raws
are needed, giving a nontrivial local kernel.
Thus there are at most \(6-r\) such marks plus
one anchored zero mark. At length four the
[existing three-mark case](../erk12-eighteen-f6seven-complete/README.md#5-zero-numerator-each-nonmodel-raw-mark-costs-two-physical-rows)
covers the only possible \(zP_0\) room; at length
five \(1\le s\le4\) always before the completion
when the full five-node input is \(zP_s\).
At length six there is at most one mark, so
\(s=4\) or \(5\); either numerical input is the
full five-coordinate space and cannot advance
into a space with a missing coordinate.
At every needed first completion its next event
is still measured, as there are at least \(6+r\)
events against five openings and at most \(7-r\)
marks. These contradictions finish all protected
\((f_5,f_6)=(6,8)\) cases.

## Verification and limitations

The stock module checks the preliminary rank ledger,
the stable-spill and cut refunds, and central event
arithmetic. The fixed polynomial certificates used
here are the already released five-node receipts.
The paid-tail exclusions in §§2–5 use two genuinely
protected different living successors; they do not follow
from the ordinary weighted floor at width nineteen alone.
The unprotected branch was handled separately in §1
and survives only at \(f_5=5\). This proof leaves the protected and unprotected
\((f_5,f_6)=(5,8)\) cases (with the stated constraints)
and all lower \(f_6\) dimensions open.
It does not exclude general width nineteen.
