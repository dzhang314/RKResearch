# Four balanced reverse marks with three uniform outgoing clocks: complete real exit

**Scope.** Let an actual strict order-ten fourteen-stage tableau be real,
with $4\le z\le7$ zero ordinary weights, $f_4=3$, $BF_4=0$,
only physical 2 quadratically dirty, and multiclock leading adjoint
$h=2bYA-bY^2$. If $r=Ae_2$ has at most five distinct active clocks,
there is no such tableau. In particular this covers *all* of this
multiclock normalized branch at $z=4,5,6$, and all but six distinct
outgoing clocks at $z=7$. The latter case is the independent
[distinct-six exit](../erk10-single-dirty-seven-zero-dense-live/README.md).
No eight-to-seven transfer is used here.

We use the exact [actual equality rooms](../ERK10-FOURTEEN-STAGE-EQUALITY.md)
and [full-row clock rigidity](../erk10-full-row-clock-rigidity/README.md).
Write $B=\operatorname{diag}(b)$, $C=\operatorname{diag}(c)$, $Y=I-C$.
The true $h$ kills $E_7$, $h_2=h_{14}=0$, and
$V_3=\operatorname{Ann}(E_5)=h\mathcal P_2$ has no eigenrow.
The only reversed constraints used are the six paid linear
masked-bank equations; no ordinary reverse order is asserted.

## Exact support census

The true old flags and literal contact are
\[
 F_3=\langle e_2,r\rangle,\quad F_4=\langle e_2,r,Cr\rangle,\quad
 F_5=K e_2+r\mathcal P_2+K Z,\quad Z=A(C-t)r,\quad
 c_3=t\ne0,\ c_4=c_5=p=2t,\ r_4=-4r_3\ne0,\ r_5\ne r_4 .
\]
Here $K$ denotes the scalar field only. The first two pure flags follow
from universal $f_3=2$, the incoming/outgoing noninvariance for
$f_4=3$, and the actual indicator $e_2$. The
[literal head contact](../ERK10-ZERO-INJECTIVE-INTERNAL-EXCLUSION.md#3-genuine-fifth-contact-and-use-of-the-pure-ghost-direction)
uses no score at old 3--5. The $r$-support needs at least three
labels, otherwise $F_4$ would be invariant, contradicting its
incoming gain. The four directions $e_2,r,Cr,C^2r$ are thus
independent; $Z$ vanishes at 4 but not at 5, so supplies the
last direction distinct from $r\mathcal P_2$ at their common clock.
Because $BF_4=0$, $r$ is supported entirely on ghosts other
than old 2. From the actual terminal marker $e_{14}$ with
model $30b_{14}H$, where $H=XL_4$,
$L_4=42X^4-84X^3+56X^2-14X+1$, the scored old sites satisfy
\[
                   H(c_i)=\eta Z_i                         \tag{1}
\]
for one constant $\eta$ (under any common nonzero scaling of $Z$).

Let $m$ be the number of physical $r$-active ghosts and $n$ their
number of distinct clocks ($3\le n\le5$).
Because true $h C^j r=0$ for $j\le4$, every local pool of $hr$
is zero. Any clock with some $h$-active $r$-ghost therefore uses
at least two such ghosts. Thus the number of these clocks is
at most $\min(\lfloor m/2\rfloor,m-n)\le m-3$.
Each other non-2 ghost can add at most one $h$-active label,
so the number $g$ of active ghost labels is at most $z-4$.

If the scalar $h$ pools were nonzero, there would be at least nine
active labels. Normalize the true strict reverse transpose by
$\Delta=b_i$ on lives, $h_i$ on $h$-active ghosts, and 1 elsewhere.
Set $\ell=b/\Delta$, $u=h/(2\Delta)$ and $y=1-c$.
Use the six
[masked linear tests](../erk10-two-zero-masked-unbalanced/README.md#a-strict-masked-13-row-bank-not-division-by-zero):
$\ell,y\ell,y^2\ell,y^3\ell,u,yu$.
As in the [literal deletion rule](../erk10-quartic-rank-zero-lobatto-exit/README.md#silent-ghosts-actual-reverse-representatives-and-the-last-four),
drop silent ghosts in this bank (all six inputs zero); at each repeated
active ghost mark keep its earliest reverse representative, since these
six normalized inputs are identical at its ghost copies. There are
$13-z+g\le9$ effective nonterminal rows. Nine active labels
would saturate them with distinct active marks, impossible by the
actual four-site masked entrance after physical 14.
The true 13 is retained with $\ell=1,y\ne0,u=-y^2/2\ne0$.
The first three ordinary calibrations lift unchanged to the
unmodified bank: any missing active ghost before them would have
an even earlier ghost representative, and a silent ghost has
zero calibrated input. Thus the actual full $h$ and $b$ moments,
not a compressed scalar measure, forbid the saturation.
It follows that $h$ is balanced.

If $\eta\ne0$, two true live old sites at the same clock would
have equal $Z$, hence equal all $E_5$ readings. This is forbidden
because their physical difference would be a clock eigenrow in $V_3$.
Balance would then force an active ghost at every active mark,
giving only $g\le3$, incompatible with multiclock rigidity.
Thus $\eta=0$. All older scalar live marks lie in
$S=\{0\}\cup\{L_4=0\}$. Positive tests
$(1-X)\mathcal L_j(X)^2$ for the five old degree-four cardinals
show every mark in $S$ occurs, with strictly positive pooled
weight. The physical terminal is the only scored clock 1.
Every old live mark has at most two true live rows
(local $E_5$ readings are spanned by $1,Z$, and any numerical
clock dependency would be a forbidden eigenrow). Since there
are $13-z$ nonterminal live rows, exactly $8-z$ marks are live doubles.

A balanced active mark with no active ghosts requires two
active lives, so at most $8-z$ such marks occur. Since
$g\le z-4$ and $h$ must have at least four active marks, equality
holds throughout: exactly four active marks, $g=z-4$, all live
doubles are opposing live $h$ pairs with no active ghost there.
The upper bound $g\le(m-n)+(z-1-m)$ likewise is equality,
so $n=3$. Each $h$-active $r$ group uses exactly two $r$ ghosts,
both $h$-active, with no extra $r$ entries; the remaining
$r$ groups are singleton $h$-silent ghosts. Every non-2
$r$-zero ghost is $h$-active at a distinct mark outside the
$h$-active $r$ groups. These statements follow because any
unspent $r$-group duplicate, or uncounted $r$-zero ghost, makes
the cap strict.

For each two-ghost $r$ group, the $hr$ pool is zero. The paid
tests $hr^2=h C r^2=0$ at grades six and seven show that the
$hr^2$ pools too vanish groupwise if there are at most two
such groups. If there are three and some pool is nonzero,
the two moments force **all three** pools nonzero.
Then each pair has different nonzero $r$ values and nonzero
total $h$ by its zero $hr$ pool. Only true lives can balance
these three marks (all six non-2 ghosts are already allocated).
In particular both $t,p=2t$ must be nonzero Lobatto interior
roots, impossible by the complete doubling certificate below.
Thus the paired $r$ amplitudes are equal at every $r$ mark;
each such pair is an opposing pure ghost $h$ pair. No $h$-active
live can occur at that same mark: any live there must be a
singleton, and the ghost pair's $h$ pool already vanishes.
The remaining $r$-zero ghosts have one $h$-opposing true
live singleton each at their marks.

Consequently the four $h$ marks are **exactly four literal
opposing two-state groups**. Each is two live rows, two equal-$r$
ghosts, or one $r$-zero ghost and its true live peer.
The only remaining non-2 ghosts are the $r$-active singletons.
Besides those and the two-state groups, every old numerical
row is a true scored singleton (with $h=0$).
Both members of any $h$ pair have equal $r$ and equal $E_4$
readings. Their literal difference has a nonzero $Z$ reading:
otherwise it would kill all of $E_5$ and be a forbidden eigenrow.

## True first fresh clock and the quartic cut

Use normalized forward variables $x=c/t$, $M=A/t$, $k=r/r_3$,
and now $Z=M(x-1)k$ (a nonzero rescaling). A tilde clears
the value at old 2 by its actual pure $e_2$.
At every other row $Mk=(1-x)k$ by the actual $F_4$ basis
and its reads at rows 3 and 4. All occurring nonzero $k$
at $p$ have value $-4$, while the literal fifth contrast
requires $k_5\ne-4$; hence $k_5=0$. It is either true
live or an $r$-zero mixed ghost at the same clock as its
true live peer, as the census just proved. Thus $p$ is
an interior Lobatto root, and $t=p/2$ is not a scored
clock (the exact doubling test also excludes $t=L_4$ root).
The actual old5 has Simpson taps to old 1,3,4
$(1/3,4/3,1/3)$ in normalized coordinates:
$M_{52}=0$, $M_{53}+2M_{54}=2$ and
$M_{53}+4M_{54}=8/3$ by the genuine quadratic and
ghost-cleared cubic equations. Therefore $Z_5=-4/3$.
No liveness of old 5 is assumed.

Put $f=X(X-1)(X-2)$ and $P=X(X-2)(X^2-6/5)$ in
normalized variables. The old $F_4$ computation gives
\[
 M\widetilde f=Jf(x)+(x-2)k/4,\qquad Jf=X^2(X-2)^2/4
 \quad\text{off old 2}.                                         \tag{2}
\]
The first literal stage after 5 with non-2 clock outside
$0,t,p$ exists by the ordinary hull. Its input to the strict
row in (2) is zero; its $k=-s^2(s-2)\ne0$ for $s=x_i$.
It is the third true $r$ mark $w=st$, and every $r$-active
stage there has that same $k$. The Simpson old5
corrects any monic quartic primitive by a $Z$ coefficient
$-1/5$: its degree-four error is $4/15$ and $Z_5=-4/3$.
It follows that $g_*=\widetilde P+(x-2)k/5$ satisfies
$Mg_*=JP(x)+kP_2(x)$ off old2. We use
\[
 P=\tfrac25(2X+3)f+\tfrac45 Jf,\qquad
 JP=\tfrac25(2X+3)Jf .
\]
Before the first non-2 $r$-dormant stage with clock outside
$0,p$, the two input columns $g_*,\widetilde f$ are
proportional with multiplier $\frac25(2s+3)$:
they vanish on old2 and at clocks $0,t,p$, and have that
ratio at the actual $r$-active $w$ rows. No $r$-dormant
$t$ clock occurs, since every non-2 $r$-dormant row
has a true scored clock and $t$ is not scored.
At the first such dormant fresh clock both advances have
no $k$ error; $Jf(x)$ is nonzero there, so the true
strict proportional advance forces $x=s$.
Thus $w$ is also a scored clock, distinct from $0,p$,
and its first $r$-dormant occurrence comes before the
first other nonzero score. It cannot be the physical
terminal 1: there are three nonzero old scored marks
outside $p$ before the terminal, and an $r$-zero ghost
at clock 1 has no active live peer there.
Therefore $p,w$ are two different Lobatto interiors.

Let $d$ be the first actual non-2 occurrence of either
of the two remaining scored interiors, at row $D$, and
$e$ the other. Every actual old physical label apart
from old2 lies among $0,t,p,w,d,e,1$. Define the true
grade-four nominal input
\[
                  B_*(X)=X(X-t)(X-p)(X-w)
\]
in physical units, clearing only physical old 2 by $e_2$.
It is zero before $D$, so $A\widetilde B_*$ is zero
through $D$. After rescaling to normalized form its error
has coefficient $-1/5$ along the true $Z$: the monic
quartic calculation at old 5 applies. Every $h$ pair
has equal $r$ and $c$, so its difference on this advance
is the nonzero $Z$ contrast times that coefficient and
the common nonzero scaling. **No $h$ pair can be complete
by row $D$.**

## Exact five-slot late window

Every $h$ pair except for a possible pair at $e$ has its
first physical member at or before $D$:
* For pure $r$ pairs their respective first $r$ marks
  $t,p,w$ occur before $D$.
* For scored pairs at $0,p,w,d$, respectively the
  origin, literal 5, the first $r$-dormant $w$ row, or $D$
  belongs to that pair. Indeed if a scored pair is active
  there, all $r$-dormant physicals at that mark comprise
  just that pair, with old 2 excepted. No weighted
  liveness of the early $r$-dormant row is needed.
An $r$ singleton is already at one of its first marks
before $D$. A dormant scored singleton at $0,p,w,d$
likewise occurs by $D$ even when at the same label
as a pure $r$ pair; it is the only $r$-dormant row
there. All other nonterminal sites after $D$ are
therefore exactly one completion per earlier-started
pair plus the one or two physicals at $e$. Ghost
compression is not needed in this literal suffix:
each pure $r$ pair has only one member after $D$.

Suppose $e$ is an unmarked singleton. There are four
late distinct active completions, and the dormant $e$
with a different mark from all of them. If the first
four after the physical reverse origin 14 do not contain
$e$, the masked four-site entrance contradicts them.
Otherwise its first event is this dormant $e$ with
nonzero reflected clock. It cannot be at ordinal at
most three: the $u,yu$ equations there kill the taps
from at most two distinct active donors, contradicting
its nonzero quadratic read. It is fourth. The local
three-donor recurrence shown below forces its mark to
match the third active, impossible. Thus $e$ is marked.

Now precisely five nonterminal physicals lie after $D$:
one completion from each of three other active marks
and the two active $e$ peers. They are all active and
have just the one repeated mark. On that repeated mark
the normalized ratios $\rho=y\ell/u$ differ. For the
mixed case one is zero and one is nonzero; for two
lives equality would make equal $h/b$, impossible
since $h$ opposes but the paired ordinary mass is
strictly positive. The common reflected clock is
nonzero (neither member is terminal). By the four-site
entrance the repeat is within the first four. For a
first repeat before ordinal four, the difference of
normalized rows kills $1,y$ with at most two distinct
preceding active donors, so is zero, but has different
$\rho$ outputs $y\rho/2+1$. This is impossible.
Thus the first repeat is fourth, and the same local
recurrence shows the other $e$ peer is third.

Here is the recurrence, valid for either the dormant
or repeat case. On the first three distinct active
sites normalize $N_{ij}=M^\vee_{ij}u_j/u_i$ and use
$\rho=y\ell/u$; the true origin contributes zero in
these power tests. Let $\delta_3$ be the highest
divided difference there, $c_*$ their third reflected
clock and $z_*$ the nonzero reflected clock of the
fourth event. The donor covector for the dormant
row, or the difference of normalized rows for a
repeat, is supported on the three preceding sites
and annihilates $1,y$. Thus it is a multiple of
$\delta_3$. The nonzero quadratic read and the
three power tests imply
\[
 B_j:=\delta_3(y^j\rho)=\gamma z_*^{j+1}/(j+2),
                \qquad j=0,1,2,\quad\gamma\ne0.
\]
For the dormant row the additional $z_*$ factor
in its prescribed outputs is absorbed into $\gamma$.
Also $\delta_3N$ is a multiple $\nu\delta_2$ on the
first two donors by strictness and its affine $N1$.
The first two power tests therefore give
$\nu(B_{j+1}-c_*B_j)=B_{j+1}/(j+2)$ for $j=0,1$.
Equivalently $\nu(2z_*-3c_*)=\nu(3z_*-4c_*)=z_*$.
Thus $\nu\ne0$ and $z_*=c_*$. This is a statement
about the genuine chosen literal rows and their real
test columns, not only pooled abscissas.

## Paid mixed square and the complete finite check

In the original masked linear reverse choose a
column $S=P_3(y)\ell+L_1(y)u$, with $P_3(0)=0$,
degree at most three, and $L_1$ affine. Vanish
on the four rows 13 downward through that actual
repeat. There are five coefficients and four homogeneous
conditions; any nonzero solution has $P_3\ne0$
by the first three distinct active clocks. The
terminal input vanishes as well. The two unequal
normalized readings at the repeated $e$ imply
$P_3(z_*)=L_1(z_*)=0$. Its actual advance is
$JP_3(y)\ell+uQ_2(y)$, zero at those four
and also the fifth late row by strictness.
The same repeat forces $JP_3(z_*)=0$.
Thus $JP_3$ is a nonzero multiple of
$y^2(y-z_*)^2=(1-X)^2(X-e)^2$.

This actual reverse advance is zero on all old rows
strictly later than $D$ and at the physical terminal.
The original $A\widetilde B_*$ is zero on all others
through $D$. Their weighted product in the true
diagonal metric $\Delta$ is zero. The term $\Delta uQ_2$
is an original $h\mathcal P_2$ row and kills all of
$E_5$ including this advance; $\Delta\ell=b$ and
$h_2=b_2=0$ even if old2 is left out of the linear bank.
The actual rooted grade-five model $JB_*$ paired with
the grade-four scalar costs exactly $5+4=9$.
Consequently
\[
          \int_0^1 JB_*(X)(1-X)^2(X-e)^2\,dX=0.                 \tag{3}
\]

Run python3 replay.py. It evaluates the doubled-root
guard and all $4\cdot3\cdot2=24$ ordered choices of distinct
Lobatto interiors $(p,w,e)$ in (3) at the full separate
split of $L_4$ modulo 227, roots $24,51,177,204$.
The products of all residues are 11 and 172, respectively.
These are nonzero symmetric permutation products, over
the rationals with 227-unit denominators. Because the full
quartic split has unchanged degree and distinct roots,
reduction of these products is their **complete** modular
inventory, not a probable/no-solution filter for one chosen
ordering. Thus the real cases in (3) are impossible.
BalancedFourMarks.lean is the independent stock kernel
receipt for the split and numerical guards.
