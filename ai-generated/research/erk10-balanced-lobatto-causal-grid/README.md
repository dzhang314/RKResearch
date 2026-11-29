# A balanced quartic live line cannot occur at real width fourteen

**Scope.** Actual real strict fourteen-stage order-ten tableau,
$f_4=4$ and $\operatorname{rank} BF_4=1$.
The true leading $h=2bYA-bY^2$ is balanced: each clock pool is
zero. The independent [singleton exit](../erk10-quartic-rank-forces-multiclock-head/README.md)
makes $h$ multiclock. This proof covers all active ghost
multiplicities; it replaces the longer separate pairs/triples
casework with one extra paid reverse test.

## The exact Lobatto grid and actual singleton donors

By the [equality ledger](../ERK10-FOURTEEN-STAGE-EQUALITY.md),
$F_5=F_4+CF_4$ because $F_4$ cannot be invariant by its
outgoing gain. Thus all $F_5$ reads at the physical terminal
are zero, and its true $e_{14}$ model $30b_{14}H$ fixes
$b_{14}=1/30$. Here $H=XL$, $L=42X^4-84X^3+56X^2-14X+1$.
By [full-row rigidity](../erk10-full-row-clock-rigidity/README.md),
$V_3=\operatorname{Ann}(E_5)=h\mathcal P_2$, with at least
four active marks and no clock eigenrow.

Take $x\in F_4$ with nonzero $Bx=hP_2(c)$.
The live rank of $F_5$ is two: if the rank were one,
$K Bx$ would itself be an eigenline. Consequently
\[
 K=F_4\cap G=F_5\cap G,\quad \dim K=3,\quad CK\subset K,
 \quad F_5=K+\langle x,Cx\rangle ,
\]
where $G$ is the entire ghost coordinate space, not a count
of its clock labels. Let $g$ be the number of ghost clocks
with any nonzero $h_i$, and $z=\dim G$. Since all those ghost
clocks are roots of $P_2$, $g\le2$. The rank of the restriction
of $V_3$ to $G$ is exactly $g$ by Vandermonde.
Moreover $E_5\cap G=F_5\cap G$: an actual ghost-supported
$E_5$ vector has model $P$ with five zero scalar moments
against $\mathcal P_4$ and $P(1)=0$ by terminal point
exactness. The one-dimensional degree-five shifted Legendre
line has nonzero endpoint, forcing $P=0$.
Hence $z-g=3$. Spectral masking and exact dimension now give
\[
           K=\{ k\in G : \sum_{g:c_g=\lambda}h_g k_g=0
                         \text{ for each active ghost mark }\lambda\}.
                                                               \tag{1}
\]
Every dormant actual ghost axis in particular belongs to $K$.

Since $e_{14}-H(c)\in F_5$, every old live clock has
$H(c_i)=T(c_i)x_i$ with affine-or-zero $T$. At most two
old live rows can share a clock, where $E_5$ evaluations
are spanned by $1,x$. Any repeated live pair has distinct
$x$ values: otherwise its physical difference row would be
a forbidden eigenrow in $V_3$. If $T$ were nonzero then
any such repeat requires $T=0$ at that mark, so at most
one live mark could repeat. A balanced active label with
no active ghosts needs a repeated live pair. There would be
at most $g+1\le3$ active marks in all, impossible.
Thus $T$ is identically zero.

All old true live clocks therefore lie in $S=\{0\}\cup\{L=0\}$,
and each of these five marks occurs with strictly positive
pooled mass. Indeed the degree-nine test $(1-X)\mathcal L_j^2$
for the degree-four cardinal on $S$ has positive integral
and a nonzero quadrature read only at $j$. This does not
assign signs to the two individual live weights at a double.
A doubled live mark cannot have an active ghost: its
presence would give $P_2=0$ and identical $x=0$ readings.
The double thus has two opposing nonzero $h$ entries by
balance and distinct $x$. A singleton scored mark has $x=0$:
if it has active ghosts then $P_2=0$, and otherwise its
solitary $h$ must vanish.

Physical origin 1 is a true live. If it were a ghost,
there would still be a true live zero clock. For a singleton
zero live its $x=0$ makes its entire $E_5$ state identical
to the origin. For a double zero live, the three $E_5$
reads at that clock (including origin) lie in dimension
at most two, because nominal powers are constant there,
both live profiles are in $\langle1,x\rangle$ and all origin
pure reads vanish. In either event a nonzero clock eigenrow
in $V_3$ would result.

At any **interior** singleton $i$, all $F_5$ reads vanish,
so its actual primitive $A_i P(c)=(JP)(c_i)$ for each
$\deg P\le4$ and $A_i K=0$. By (1) its literal ghost
restriction has the form $\lambda_\xi h_g$ on every active
ghost label $\xi$, and no dormant ghost donor tap. For a
ghost-only label $\xi$ not in $S$, its full $h_G$ pool is
zero by balance (the physical terminal at clock 1 has
$h_{14}=0$); hence its pooled $A_i$ tap is zero.
No later terminal tap is available. Consequently the actual
pooled $A_i$ taps on $S$ are the integrated cardinal reads
$(J\mathcal L_j)(c_i)$. In particular its **own** pooled tap
is nonzero by the
[exact real cardinal audit](../erk10-quartic-rank-zero-lobatto-exit/cardinals.py).
The singleton cannot read itself, so that tap is
$\lambda_{c_i}\sum_{g:c_g=c_i}h_g\ne0$. Therefore it is $h$-active
and all active ghosts at its clock precede it in forward order.
This treats a group of any size, with no assumption of a
literal two-site ghost tap or uniform rooted profiles.
The only possibly $h$-dormant live old site is physical 1.

## Every first repeat is impossible using the fourth reverse room

With $f_4=4$, the terminal-zero part of $\operatorname{Ann}(E_4)$
has dimension four, since $\dim E_4=9$ and $e_{14}\notin E_4$.
It equals $h\mathcal P_3$, which it contains by the paid
grades and whose dimension is four by the number of active
marks. In particular the true $h Y^2 A$ belongs to this part,
as $Y^2 A E_4\subset E_7$. The analogues $hA,hYA$ are
already in $h\mathcal P_1,h\mathcal P_2$.

Normalize the literal strict reverse transpose by
$\Delta_i=b_i$ on lives, $h_i$ at active ghosts, 1 elsewhere,
so $\ell=b/\Delta,\ u=h/(2\Delta),\ y=1-c$.
In addition to the actual six input tests
$\ell,y\ell,y^2\ell,y^3\ell,u,yu$, we now use
\[
                        M(y^2u)\in u\mathcal P_3(y).             \tag{2}
\]
This is just the preceding paid row, not a reverse ordinary
or mixed-order assumption. As in the [strict ghost rule](../erk10-quartic-rank-zero-lobatto-exit/README.md#silent-ghosts-actual-reverse-representatives-and-the-last-four),
all seven inputs vanish at every dormant ghost; at active
ghosts of the same mark all seven inputs agree. Drop the
dormant ghosts and retain just the earliest actual reverse
active ghost of each mark, redirecting every donor tap to
it. The seven equations on retained rows are exact, and
strictness is unchanged. The seventh right side likewise
has the required value at each retained row.

True 13 is retained and $y_{13}\ell_{13}\ne0$ by literal
equality ingress, supplying the first nonzero normalized
power read. The first four effective nonterminal sites are all
$h$-active: each of the four interior scored marks has both
a retained live and a second retained active site or another
live, and any $h$-dormant live can only be the last old
physical row (origin 1). Four different marks are impossible
by the [actual masked four-site entrance](../erk10-two-zero-masked-unbalanced/README.md#a-strict-masked-13-row-bank-not-division-by-zero).
Its first three local ordinary calibrations lift to the
unmodified bank exactly as in the cited rank-zero chronology:
the representative of a prior dropped active ghost would
have been earlier still and hence among the supposed ordinary
calibrated sites. The final recurrence uses all original
physical coordinates.

If there is a repeated mark among the four, take its first
repeat. An active repeated mark is either two true lives
or a singleton live plus its active ghost representative.
There cannot be a ghost-ghost repeat after coalescence.
Both cases have a common **nonzero** reflected clock
($c$ is in $S$, not the physical terminal clock), and
different normalized $\rho=y\ell/u$. In the mixed case one
$\rho$ is zero and one is not. In the live double, equality
would give equal $h_i/b_i$ and thereby $b_i+b_j=0$ by the
opposing nonzero $h$ values, contradicting its positive
pooled Lobatto weight.

Normalize the active prefix by $N_{ij}=M_{ij}u_j/u_i$,
deleting the true reverse terminal just from these tests
(it has zero $u,y\ell$). The two equal-clock normalized
rows agree on $N1,Ny,Ny^2$, the last by (2).
Their difference has at most three distinct preceding
active donor clocks because the first repeat has index at
most four. The Vandermonde tests on $1,y,y^2$ force the whole
row difference to be zero. But $N\rho=y\rho/2+1$ has
different target values at the two repeated rows.
Contradiction. This completes the balanced rank-one exit
including the cases with several active physical ghosts
at a matched or unmatched clock, and without any pair
or triple determinant depending on the number of ghosts.

MarkedRepeatThreePure.lean checks the denominator-free
three and two donor Vandermonde cancellation in stock Lean.
The rooted and chronological reductions are the mathematical
proof above, not a full tableau Lean theorem.
