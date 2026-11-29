# Invisible quartic rank four: real Lobatto chronology exit

**Scope.** Take a strict real fourteen-stage order-ten tableau with
$f_4=4$, $BF_4=0$, and multiclock genuine leading adjoint
$h=2bYA-bY^2$. Write $C=\operatorname{diag}(c)$, $Y=I-C$,
$B=\operatorname{diag}(b)$. The separate quartic entrance excludes
a singleton $h$ in $f_4=4$; no such exclusion is assumed of other
ranks. There is no tableau in the displayed multiclock chart.

## Actual live cardinal replacement

The [equality ledger](../ERK10-FOURTEEN-STAGE-EQUALITY.md) and
[old outgoing Hermite gain](../erk10-all-ghosts-dirty-one-clock/README.md)
give $F_5=F_4+CF_4$ (otherwise $F_4$ would be invariant).
Hence $BF_5=0$, so all true live physical rows are point exact
through grade five. From the literal terminal model $30b_{14}H$,
with $H=XL(X)$, $L=42X^4-84X^3+56X^2-14X+1$, evaluation at
14 fixes $b_{14}=1/30$. All older live clocks are among
$S=\{0\}\cup\{L=0\}$ by $e_{14}-H(c)\in F_5$. Each site in $S$
must occur, using the true positive degree-nine test
$(1-X)\mathcal L_\lambda(X)^2$, where $\mathcal L_\lambda$ is
the degree-four cardinal on $S$. Repeated live physical rows
would have equal $E_5$ reads, so their difference would give a
single-clock eigenrow in the genuine $V_3=h\mathcal P_2$
forbidden by [full-row rigidity](../erk10-full-row-clock-rigidity/README.md).
The physical origin 1 is itself live: otherwise the live
zero-clock site would have the same $E_5$ reads as the original
origin (here all model constants agree at that point).
There are exactly six live physicals and eight ghosts.

The number of **distinct $h$-active ghost clocks** is at least four.
If $h$ is balanced, each active label needs an active ghost since
there is at most one live in the fibre (and $h_{14}=0$). If $h$
is unbalanced, its eight scalar moments force at least nine
nonzero pools, of which at most five can be on live-only labels.
Thus $h_G C^j$, $0\le j\le3$, restricted to the eight literal
ghosts $G$, are independent. Each $f\in F_4$ is ghost-supported
and killed by them, since $C^j f\in E_{4+j}$ and $h E_7=0$.
Consequently $F_4$ is exactly their four-dimensional common
kernel on those eight coordinates.

At any true live $i$, the actual row $A_i$ annihilates $F_4$
because $AF_4\subset F_5$ and $BF_5=0$. Its actual ghost
taps thus have the form
\[
              A_{ig}=h_g Q_i(c_g),\quad g\in G,\quad \deg Q_i\le3.
\]
For any $\deg P\le4$ the true original primitive is exact at $i$:
$A_iP(c)=(JP)(c_i)$. Replace the ghost sum in this right
action by the negative true live $h_iQ_i(c_i)P(c_i)$ sum using
all the scalar $h$ moments through grade seven. The terminal
contributes zero ($h_{14}=0$ and no later column tap).
Testing each cardinal on $S$ gives
\[
            A_{ij}-h_j Q_i(c_j)=(J\mathcal L_{c_j})(c_i)
            \quad (i,j\text{ old true live}).                   \tag{1}
\]
This is a signed correction, not an identification of ghost
stage profiles. The no-division sum identity is also recorded
in GhostPrimitive.lean when using the pinned Mathlib build.

Let $i_*$ be the earliest live interior in actual forward order.
At each of the four true interior live columns $j$, strictness
makes $A_{i_*j}=0$. All four corrected cardinal values on the
right of (1) are nonzero (real rationally certified below).
Hence both $h_j$ and $Q_{i_*}(c_j)$ are nonzero for all four.
For **every** active ghost $g$ at any of those four labels,
$A_{i_*g}=h_gQ_{i_*}(c_g)\ne0$; necessarily $g<i_*$.
In particular many repeated physical active ghosts are all
forced early, not merely one representative.

## Silent ghosts, actual reverse representatives and the last four

Use the strict normalized weighted transpose under literal
reversal with $\Delta_i=b_i$ on live rows, $h_i$ on active ghosts,
and 1 on all remaining ghosts. Write $\ell=b/\Delta$,
$u=h/(2\Delta)$, $y=1-c$. Its six tested inputs are
$\ell,y\ell,y^2\ell,y^3\ell,u,yu$, with the
[masked linear equations](../erk10-two-zero-masked-unbalanced/README.md#a-strict-masked-13-row-bank-not-division-by-zero)
from the full rooms $V_j=h\mathcal P_{j-1}$. The formulas
are general for this nonzero scaling and are not reverse
ordinary order.

At **every dormant ghost** ($b_i=h_i=0$) all six inputs and
their prescribed outputs are zero, since they are multiples of
$\ell$ and $u$. Remove its donor column and its input row only
in this tested strict bank; the retained equations retain their
literal outputs. The ghost axis also lies in the original
$F_4=\operatorname{Ann}(h_G\mathcal P_3)$ model, but the six-input
deletion does not rely on a forward deletion. At an active ghost
$\ell=0,\ u=1/2$. At a shared ghost label all the normalized
test inputs and prescribed outputs agree. Keep the latest
literal ghost in forward order (earliest in reverse) at each
active ghost clock, and redirect the taps of every omitted copy
to that representative. It is no later than the old donor in
reverse chronology, so strictness is preserved. All live rows
are kept regardless of $h$. Retain the physical terminal as a
distinguished reverse origin, not its numerical clock class.

Four actual live interiors remain, all $h$-active, with all
their active ghost peers strictly before the earliest among
them in forward order. No such ghost can therefore be among
the final four effective old positions, as there are four
retained interiors after it. The live physical origin is
earlier still as far as exclusion from those final four is
concerned: each of the four interiors is after it. Thus among
the final four effective nonterminal rows every live is active,
every retained ghost is active with a mark different from
all the interior live marks, and two such ghost representatives
have different marks. A ghost at numerical terminal clock is
physically separate and is allowed in this conclusion.
This is **not** an inference from a lower bound on the number
of effective slots.

This contradicts the actual four-distinct masked entrance.
For its global propagation one must go back to the unmodified
bank, not assume a recurrence on deleted rows. The local lock
forces its first three calibrated nonterminal representatives
to be ordinary lives (as $y_i\ne0,\ u_i=\lambda y_i^k\ell_i\ne0$,
$k=1,2$). The original first old physical 13 was retained and
has $\ell=1,\ y\ne0$ by true ingress. A deleted active ghost
cannot have preceded any of those three, because its retained
earliest reverse representative would itself precede them
and would be a ghost. Every omitted dormant ghost is zero in
the calibrated column $y(u-\lambda y^k\ell)$. Thus this column
is zero up to the final calibrated representative in the
**original** bank. The original strict recurrence and scalar
ordinary and $h$ moments produce the standard four-site
contradiction. No new recurrence is asserted at an omitted ghost.

## Exact cardinal audit

Run python3 cardinals.py. It uses only exact rational
arithmetic. Four disjoint initial sign-change intervals
exhaust all degree-four roots of $L$ inside $(0,1)$. Each is
bisected 70 times; interval-aware products of the four cardinal
numerator factors and the separated denominator enclose each
of the 20 actual integrated cardinals at the four target
interior roots. All enclosures have strict sign. The script
also computes the independent complete $4\times5$ split-prime
nonzero certificate modulo 251, used by the balanced grid.
