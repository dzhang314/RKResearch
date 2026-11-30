# A cyclic first adjoint forces the forbidden late marker at ERK12 width nineteen

**Result.** In a strict real ordinary rooted order-twelve tableau of
width nineteen, the actual pure ranks \(f_5=6,f_6=7\) are incompatible
with a nonzero first adjoint residual
\(\ell=bA-b(I-C)\) seeing at least five distinct numerical clock
labels (counting active zero-weight rows). Equivalently, this
closes the genuine nonaligned cyclic \(W=\ell P_4\) case. Any raw
or living clock repetition is retained until an explicit paid
raw quotient; there is no weighted ordinary reversal assumption.
With the companion delayed-marker proof, the precise unresolved
\((6,7)\) branches are stated at the end. The real unrestricted
interval remains **19–21**.

Use grade equal to rooted size minus one, \(E_j,F_j,L_j\) for
actual numerical, pure and adjoint spaces, \(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(B=\operatorname{diag}(b)\), \(G=\ker B\), and
\(P_j=\mathbb R[X]_{\le j}\). The literal terminal is living
by the already-proved real width-nineteen floor. If its clock
is one, \(e_{19}\in E_6\) by full backward rank and the
[companion literal marker](../erk12-nineteen-six-pure-unit-marker/README.md)
excludes it. Hence assume the terminal reflected clock is
\(t=1-c_{19}\ne0\).

## 1. Genuine ingress and the raw invariant core

Ordinary anchored separation gives \(\dim E_6=14\). Nonzero
\(\ell\) and strict backward growth give exact ranks \(j\)
for \(L_j\), \(1\le j\le5\), with \(L_5=W=\operatorname{Ann}(E_6)\).
The hypothesis of at least five \(\ell\)-active clocks implies
\(L_j=\ell P_{j-1}(Y)\) by Vandermonde, since the genuine
consecutive clock marks are present at those degrees. The
[lagged invariant-adjoint debit](../erk12-eighteen-invariant-backward-lagged-exit/README.md#1-lagged-invariant-rank-inequality)
forbids invariant \(L_5\) with gain one, so there are at least
six such labels. In particular \(W\) contains **no** nonzero
row supported at one numerical clock, even after restricting
the support to active raw peers.

The actual one-escape ingress to the companion proof gives
\(F_5=U+wP_{r-1}\), \(F_6=U+wP_r\), \(\dim U=6-r\) and
\(2\le r\le6\). The genuine \(F_6\) is noninvariant:
otherwise the outgoing grade-six Hermite detector, applied to
the invariant \(F_6\), gives \(f_7\ge10\).
But \(P_6(c)\cap F_7\) has rank at most one (actual origin
anchor and the five paid ordinary tests of degrees \(0,\ldots,4\)
on \(XP_5\)). Hence \(\dim E_7\ge7+10-1=16\), contrary
to its \(L_4\)-bound of fifteen. Thus there are at least
\(r+2\) effective head labels modulo \(U\): with at most
\(r+1\), the true \(wP_r\) would already separate all its
quotient fibres and make \(F_6\) invariant. A single-clock
member of \(F_6\) therefore belongs to \(U\), since its
head polynomial of degree at most \(r\) has at least \(r+1\)
other effective roots.

The actual row image \(BU\) is invariant and lies in \(W\)
by the paid \(5+6\le11\) products. A nonzero invariant
image would have a localized spectral component, so \(U\subset G\).
Also \(Bw=\ell R(Y)\) for a polynomial \(R\in P_4\).
At a repeated living clock, two genuine physical \(w\)-reads
must be distinct: otherwise their numerical contrast kills
\(P_6(c),U,wP_r\), giving a forbidden localized row of \(W\).
Consequently two active living peers at a clock have unequal
\(b_i/\ell_i\) ratios. An active living/raw pair also has
unequal ratios, zero versus nonzero.

## 2. Six distinct active tail clocks are impossible, including raw rows

All formulas in this section also hold in any paid strict
quotient preserving the exact \(W=\ell P_4\), the literal
last coefficient \(b_s\ne0\), its clock \(t\ne0\), and the
transported ordinary moment constant. Write \(N\) for the
strict transpose in reversed physical order, and \(y=1-c\).
Use the actual adjoint identities
\[
 \begin{aligned}
 N(by^j)&=b\,y^{j+1}/(j+1)+\ell P_j(y) &&(0\le j\le4),\\
 N(\ell y^j)&=\ell L_{j+1}(y) &&(0\le j\le3),
 \end{aligned}
\]
where \(P_0=1\), and the named polynomials have degrees at
most their subscripts. The notation \(P_j(y)\) in this
display denotes one fixed polynomial, rather than a room.
The first reverse row is the true terminal, with
\(\ell=-bt\). Suppose the last six rows are \(\ell\)-active
and have six different clocks. No individual \(b\) in
these six other than the terminal is assumed nonzero.

**All four leading reverse coefficients are nonzero.**
For \(k=1,2,3,4\) take the input \(\ell\) times the monic
hull of the first \(k-1\) reverse clocks. Its advance is
\(\ell\) times a polynomial of degree at most \(k\) whose
leading coefficient is that of \(L_k\). Strictness forces
the first \(k\) roots. If the leading coefficient is zero,
the whole polynomial is zero. At the next reverse row
the only potentially nonzero donor on this input is the
\(k\)-th, \(\ell\)-active with a distinct clock, so the tap
from reverse row \(k\) to \(k+1\) is zero. Therefore on
the first \(k+1\) reverse rows only the first \(k-1\)
donors contribute, for every tested input.

On these first \(k+1\) rows write \(a_i=b_i/\ell_i\),
which is allowed to vanish. Scale the local strict
transpose on input and output by \(\ell\), obtaining a
local strict operator \(M\). For \(j=0,\ldots,k-1\)
interpolate \(a_i y_i^j\) on the first \(k-1\) donors
by \(q_j\in P_{k-2}\), using \(q_0=0\) when \(k=1\)
(no donors). By the donor identity, the polynomial
\[
        Z_j=(\textstyle\sum_d [y^d]q_j\, L_{d+1})-P_j
\]
has degree at most \(k-1\) and reads
\(a_i y_i^{j+1}/(j+1)\) on each of the first \(k+1\)
rows. In fact \(M q_j=M(a y^j)\) on this prefix, and
the formula for \(N(by^j)\) proves the displayed
identity even at a raw target. Consecutively,
\((j+2)Z_{j+1}=(j+1)Y Z_j\) as polynomials, by degree
at most \(k\) and \(k+1\) distinct roots. Thus
\(Z_j=Y^j Z_0/(j+1)\). Since \(Z_{k-1}\) has degree
at most \(k-1\), \(Z_0\) is constant; it equals \(-1\)
by the literal terminal. For \(k=1\) it is directly
the constant \(-P_0=-1\). Hence on the entire tested
prefix \(\ell=-by\), so all its \(b_i,y_i\) are nonzero.

For \(k\ge2\), compare \(N(\ell y)=-N(by^2)\) on
these at least three different clocks. Strictness pays
the equality since all earlier donors there satisfy
\(\ell=-by\). Dividing by \(\ell\) gives
\(L_2=Y^2/3-P_2\) as a polynomial by its degree cap.
Put \(G_0=\ell+by\). The full genuine identity now gives
\(N(yG_0)=y^2G_0/3\). This forces \(yG_0=0\) by the
first nonzero coordinate in strict reverse order,
since \(yG_0\) is itself zero wherever \(y=0\).
It contradicts the true moments \(\ell Y\mathbf1=0\),
\(bY^2\mathbf1=1/3\).

For \(k=1\) the failed coefficient instead gives
\(N\ell=0\). Comparison of \(N\ell=-N(by)\)
on the first two reverse rows gives \(P_1=Y/2\).
Hence \(N G_0=yG_0/2\) on the entire tableau.
If no \(y=0\) row has \(G_0\ne0\), strictness again
forces \(G_0=0\). If there is one, take the first such
row; the first identity and strictness make every
strict predecessor zero for \(G_0\). At this row
\(\ell=G_0\ne0\). The degree-two correction in
\[
       N(yG_0)-y^2G_0/3=\ell(L_2+P_2-Y^2/3)
\]
therefore has a root at zero in addition to the
first two distinct nonzero clocks (where \(G_0=0\)
and all strict predecessors in the prefix are zero).
The correction is identically zero, which again
forces \(yG_0=0\), contradicting the same true moments.
This proves all four nonvanishing assertions, using no
division by an actual zero output weight.

**The Newton path and the paid tap contradiction.**
Let \(\nu\) be the monic hull of the six actual tail
clocks in original physical order. The column
\(v_0\) with reads \(1/(\ell_i\nu'(y_i))\) on these
six rows, zero elsewhere, belongs to actual \(E_6\).
Write \(v_j\) for \(v_0\) with the first \(j\) original
physical clock factors inserted, \(1\le j\le5\).
For \(j=0,\ldots,4\), \(Av_j\) has only the last
\(5-j\) possible reads, and its \(4-j\) consecutive
\(\ell\)-moments vanish by their grades. Thus
\(Av_j=\alpha_j v_{j+1}\). For \(j=1,\ldots,4\)
test against \(\ell Y^{4-j}\) to obtain
\(\alpha_j=[Y^{5-j}]L_{5-j}\), by the normalized
leading barycentric read on the six actual clocks.
These coefficients are nonzero by the preceding proof.

If \(Av_0=0\), the true \(bY^j v_0\) vanish for
\(1\le j\le5\) by the ordinary grade-six word
identities. Vandermonde then makes \(a_i y_i\)
constant on all six (use the five tests on
\(a_i y_i/\nu'(y_i)\)), equal to \(-1\) by terminal.
On the second reverse row \(Nb=b y+\ell=0\)
then makes its tap from the sole preceding
living terminal zero. It follows that \(N\ell\)
is zero on the first two distinct clocks, already
excluded by the nonzero affine pivot. Hence
\(\alpha_0\ne0\) too.

The complete path makes \(bA^5v_0\ne0\).
The [paid budget-five penultimate/geometric gate](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md#the-penultimate-tap-already-vanishes-at-budget-five)
makes \(bA^4v_0=bA^3v_0=0\). These are the
first and second leading divided differences of
\(a_i=b_i/\ell_i\) at the last two and three
physical clocks. Thus \(a_i=-1/t\) on the first
three reverse rows, including any originally
unrestricted weights there. Comparing
\(N\ell=-t Nb\) and \(N(\ell y)=-tN(by)\)
on those three clocks now gives
\(L_1=Y-t\) and \(L_2=Y^2/2-tP_1\)
by their respective degree caps. Therefore
\[
             N[y(\ell+t b)] = y^2(\ell+t b)/2
\]
globally, and strictness kills \(y(\ell+t b)\).
This contradicts \(\ell Y\mathbf1=0\) and
\(bY\mathbf1=1/2\) since \(t\ne0\).
Every occurrence of \(\mathbf1\) in this section
means the transported original constant if a
quotient has been made. The proof used exactly
the ordinary paid word equations, strictness,
and the displayed true adjoints.

## 3. A strict raw-only quotient, and the genuinely delayed marker

At current width \(s\), take the final six physical
positions, with the original terminal living and fixed.
They never include the original origin: the original
ordinary scalar moments force at least six distinct
nonzero scored clocks, by the positive integral of
\(X\) times the squared hull if there were at most
five. All living rows, and the origin, are retained.

A silent living axis in this suffix, or a two-site
\(\ell\)-balanced column at a repeated active clock
with unequal \(b/\ell\) ratios, belongs to actual
\(E_6\) and has nonzero \(b\)-read. For an active
pair the column is \(e_i/\ell_i-e_j/\ell_j\).
If its clock is off unit, the original true
\(bY^j/j!\) identities give nonzero top fourth
and fifth \(bA\)-taps, contradicting the paid
budget-five gate. At unit this is the requested
marker. By §1 unequal ratios hold whenever an
active repeat contains a living row. Thus unless
the marker has already been found, every living
clock in this suffix is distinct, and each living
row is active. Repeats of raw clocks are permitted.

Let \(J_0\) be the space of raw columns supported on
the six suffix positions and killed by each separate
\(\ell\)-pool. The current latest-representative lift
of each single-clock part is real original \(E_6\)
by the exact annihilator, is anchored, and is raw.
The six original ordinary moments give it model zero;
it is genuine \(F_6\). Since it is single-clock it
belongs to \(U\) by §1. Thus **the lift is already
grade-five pure**, not merely grade six. Its true
\(A\)-advance lies in original \(F_6\), of model zero.
In the current strict projection at most five successor
positions are possible. The genuine grade-six \(bP_5\)
tests kill all separate living pools, and the living
clocks there are distinct, so every living read is
zero. The remaining raw \(\ell\)-pools also vanish
separately by the actual \(\ell P_4\) tests on at most
five successor labels. Therefore \(AJ_0\subset J_0\)
in the current paid projection. It is \(C\)-invariant
by its separate clock constraints.

If \(J_0\ne0\), drop each silent raw coordinate of this
suffix and replace each nonempty active raw group at one
clock by its pooled \(\ell\)-coordinate at the latest
active physical representative. A section uses just that
representative, scaled by its nonzero \(\ell\); the
projection can equivalently retain its old coefficient
by rescaling the pooled coordinate. It is strict in the
linear quotient: a grouped target has no contributor
later than its representative, while an input section
is supported only at its representative, so no target
uses an input at an equal or later representative.
The cumulative kernel lies in original \(U\), by the
preceding lift argument at every step. Each retained
basis coordinate lifts at its own original physical
representative, and an original removed coordinate
projects either to zero or to a representative no
earlier than itself. None of this alters living weights,
terminal, their clock values or physical order.

The projection intertwines \(A,C\); it factors \(b,\ell\)
and thus every original paid word and exact moment row.
It transports the constant, the genuine graded spans
and the commutator purity. Since each removed dimension
is in \(U\subset F_6\), the current width and rank \(E_6\)
drop by the same amount; its exact codimension five
remains the descended \(\ell P_4\). Active cyclic labels
are retained by their nonzero representatives. The
ordinary budget \(12-1-6=5\) depends on the grades,
not on the current width: the paid gate uses exactly
the final six of this **current** strict operator.
No ordinary order or width floor is reapplied to a
shortened space. These statements are independent of
possible changes in the raw constant coordinates.

The iteration terminates. If no marker has appeared,
the current last six have all active, different clocks
(otherwise \(J_0\ne0\) or a tested living axis or pair
exists), contrary to §2. The lifted marker \(T\) is
an actual original \(E_6\) column on the unit fibre
with \(bT\ne0\); its support is at or after the original
representative of the first of the current last six.
No assertion that \(AT=0\) is needed.

Let \(d\) be the number of eliminated original
coordinates at or after this physical cut. The original
strict prefix contains \(13-d\) rows. Each such removed
coordinate \(i\) gives an independent original
\(e_i-S\pi e_i\in U\) zero on the prefix, where \(S\)
is the composed latest-representative section.
Independence follows by their distinct reads on removed
coordinates; \(\pi e_i\) only uses a representative
at or after \(i\). Thus the restricted rank of \(U\)
on the prefix is at most \(6-r-d\). There is no
single-clock annihilator of original \(E_6\), so its
local read on each fibre of this original prefix is
surjective. That local read consists precisely of
\(1,w,U\). In particular the sum of local quotient
detector ranks (not a global polynomial equation rank)
is the number of original prefix coordinates minus the
rank of restricted \(U\). Anchoring the literal zero
read costs one. There are at least
\[
                    (13-d)-(6-r-d)-1=6+r
\]
true nonorigin reveals. The
[delayed unit-marker theorem](../erk12-nineteen-six-pure-unit-marker/README.md#1-the-precise-delayed-comparison)
applies on these original rows and excludes the
cyclic chart.

## 4. Exact residual scope and check

For \(f_5=6,f_6=7\), this packet and the literal-unit
packet leave only:
* \(bA=bY,\ \dim L_5=4,\ e_{19}\notin E_6\) (the
  remaining actual first-adjoint-aligned case always
  has \(c_{19}=1\));
* \(bA\ne bY,\ c_{19}\ne1\), and at most four distinct
  active first-residual labels (the genuinely
  noncyclic adjoint families).

Indeed alignment and full \(L_5\)-rank make
\(e_{19}\in E_6\) at unit, and nonalignment always
has full \(L_5\)-rank. The other width-nineteen
pure ranks \((5,6),(5,7)\) are untouched here.
[RawCyclicBudget.lean](RawCyclicBudget.lean) verifies the
event and raw-reimbursement arithmetic in stock Lean.
The underlying physical and scalar-model argument is
written, not a native all-tableau nonexistence theorem.
