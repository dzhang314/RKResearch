# Three zero weights and quartic rank four: the unbalanced leading row is impossible

**Scope.** Strict rooted order ten, physical width fourteen, exactly
three zero ordinary output weights, and \(f_4=4\), over a
characteristic-zero field. Together with the
[balanced exit](../erk10-three-zero-quartic-balanced/README.md) this
excludes **all** such quartic-rank-four tableaux, without an extra
hypothesis on the original quadratic vector. It does not exclude
\(f_4=3\).

Write \(H=XL_4\), \(L_4=42X^4-84X^3+56X^2-14X+1\). The
[initial rank proof](../erk10-three-zero-quartic-balanced/README.md#actual-ranks-on-ghosts-and-live-rows)
(up to and including the terminal trace, before any use of balance)
gives the actual spaces
\[
 \begin{gathered}
 V_3=h\mathcal P_2(c),\quad h=2bYA-bY^2,\quad
 K=F_4\cap G=F_5\cap G=\ker(h|_G)\subset G,\\
 Bv=(C-\lambda)h,\quad F_4=K+\langle v,Cv\rangle,\quad
 F_5=K+v\mathcal P_2(c),\\
 b_{14}=1/30,\qquad H(c_i)=T(c_i)v_i\quad(i\ne14\text{ live}),\quad
 \deg T\le2.
 \end{gathered}
\]
Here \(G\) is the entire three-coordinate ghost space,
\(B=\operatorname{diag}(b)\), and \(\lambda\) is the unique
numerical label of the individually active ghost reads of \(h\).
In fact \(H(c)-Tv\) equals \(e_{14}\) modulo \(K\) on **all**
physical rows, by the actual fifth-grade terminal marker.
Full-row rigidity forbids an eigenrow in \(V_3\); in particular
more than two live old rows on one clock cannot occur (their \(E_5\)
readings are spanned locally by \(1,v\)); two such rows with equal
\(v\) are forbidden. If a live nonterminal row at clock zero has
\(v=0\), it agrees on \(E_5\) with the actual physical origin, so
can only be that origin.

## 1. Two exact linear representatives

**Reverse.** Use the [normalized masked six-test reverse bank](../erk10-two-zero-masked-unbalanced/README.md#a-strict-masked-13-row-bank-not-division-by-zero)
on the actual transpose. Its nonzero coordinate scale is \(b_i\)
at lives, \(h_i\) at active ghosts and 1 at silent ghosts.
Merely for the tested bank drop silent ghosts; all its inputs are
zero there. At \(\lambda\), active ghosts' normalized inputs are
identical: keep the latest physical active ghost and direct all
omitted donors to it, preserving reverse strictness. Keep every
true live and the distinguished terminal. Thus there are exactly
eleven *effective nonterminal slots*: ten physical lives and one
ghost representative. Call an effective site active when its
\(h\)-input is nonzero, and let \(q\) count all distinct active
marks, including a mark with zero pool if any.
The [four-distinct reverse gate](../erk10-unbalanced-quartic-live-line/README.md#exact-pure-ghost-mask-and-the-effective-reverse-bank)
excludes four distinct active sites immediately after the
terminal. Its three calibrated ordinary rows lift to the original
bank by the indicated first-representative rule; this is not an
assumption of reverse ordinary order. Consequently a **loss**
(dormant site or two active copies of a label) occurs in the final
four effective old slots. The eight paid scalar \(h\)-moments say
\(q\ge9\), so \(q=9\) or 10. The total number of losses is
\(11-q\), counting one per dormant and excess active copy.

A true live dormant with nonzero reflected clock cannot occur
within the first three reverse positions if all earlier sites are
active and distinct: the two pure inputs \(u,Yu\) force all its
at most two active donor coefficients to zero, contrary to its
quadratic power read. If dormant is fourth with three active
distinct predecessors it must **share the third predecessor's
clock**. This is the exact [fourth-dormant recurrence](../erk10-single-dirty-balanced-four-marks/README.md#exact-five-slot-late-window),
which uses only the six masked tests and not the balance
hypotheses of that application. A dormant with reflected clock
zero is excluded here: an old live at \(c=1\) with \(h=0\) has
\(v=0\), in conflict with \(H(1)=1\) away from physical 14.

**Forward.** Let \(g_*\) be the retained ghost, and
\(\mu=\sum_{g\in G}h_g\). For a genuine grade-four input
\(P(c)+a(C)v\) with \(\deg P\le4,\deg a\le1\), add an element
of \(K\) to clear every ghost except \(g_*\), leaving the value
\[
 \frac{\mu P(\lambda)+a(\lambda)\sum_{g\in G}h_gv_g}{h_{g_*}}
\]
there. On the output use the true live reads and, at \(g_*\),
the row evaluation \(\sum_{g\in G}h_g f_g/h_{g_*}\).
This gives a single lower strict bank on the very same effective
chronology: each original row in the aggregate is no later than
\(g_*\), has no taps at or after itself, and all other ghost
donor positions have been cleared. Silent ghost rows have
coefficient zero in this aggregate. The precise virtual input
amplitude at \(g_*\) is
\(v_*=(\sum h_gv_g)/h_{g_*}\) and the virtual power input for
\(P=X^k\) is \(\mu\lambda^k/h_{g_*}\). The virtual pure output
uses the same \(v_*\) factor; the prescribed primitive uses the
factor \(\mu/h_{g_*}\). Therefore wherever \(v\) or \(v_*\) is
nonzero, dividing by that row amplitude realizes the exact six
forward inputs \(1,X,r,Xr,X^2r,X^3r\), \(r=X/v\) at a live
and \(r=\mu\lambda/(h_{g_*}v_*)\) at the ghost. The outputs
have the same prescribed primitive ratios modulo quadratics, as
in the [six-site front](../erk10-adjacent-ten-label-exclusion/README.md#1-a-local-six-row-statement-and-the-actual-transfer).
Before division the actual origin, when live, has all six inputs
zero and can be dropped. A virtual ghost at numerical zero with
\(v_*=0\) also has all six inputs zero and can be dropped. No
division by a zero \(\mu\) is used.

If the origin is a ghost, \(h_1\ne0\): otherwise its indicator
is in \(E_5\) and the ghost-origin Legendre alias contradicts the
terminal-zero \(F_5\). Then \(\lambda=0\), and since \(K\)
has dimension two and every pure vanishes at the origin, \(K\)
is the full two-axis space on the internal ghosts. The sole
active ghost is the origin itself. Its positive powers and \(v\)
are zero. If the origin is **live**, it consumes a separate
forward-earliest loss: either its \(h\) is zero, or \(\lambda=0\)
(as \(v_1=0\)) and it shares its active mark with the retained
ghost. This loss cannot account for the reverse-last-four gate,
so a live origin implies \(q=9\).

## 2. Exact pooled polynomial identities

Use the monic hull \(D\) on the \(q\) active marks. The pools
of \(h\) and \(hv\) have the barycentric forms
\(W/D'\) and \(Z/D'\), with
\(\deg W\le q-9,\deg Z\le q-5\), \(W\ne0\).
The second bound uses \(h C^jv=0\) for \(j=0,\dots,3\),
as \(v\) costs four and \(h\) kills \(E_7\).
At every active mark, including the ghost label, multiply the
true full terminal relation by \(h\) and pool: the term in
\(K\) has zero ghost pool, no live reads, and \(h_{14}=0\).
Thus \(HW=TZ\) at all \(q\) labels, hence as polynomials
(the larger possible degree is 7). No division at a zero pool
is needed. In particular \(T\ne0\).

If \(R=H/T\) is a polynomial of degree at most four, the
genuine grade-four input \(R(c)-v\), after the \(K\)-correction,
has model \(R\), equals \(R(1)\) at 14, and can have old
nonzero values only at roots of \(T\). This includes the
effective ghost: the full terminal relation there implies the
trace after multiplying by its nonzero normalizer.
Each root \(a\) of \(T\) needs a nonzero **ordinary live**
weighted discrepancy of \(R-v\). Indeed the degree-nine
Lobatto rule on \(0,1,\{L_4=0\}\) evaluates
\(\int_0^1 R(X)P(X)\,dX\) for \(P\) a degree-five
cardinal, with nonzero weight at \(a\) and \(R(a)\ne0\).
The true paid grade-four model gives the same value from
\(b(R(c)-v)P(c)\), supported on these marks. Thus each such
root uses a loss: if its only effective active row is live its
pool is nonzero and determines \(v=R\); if only a ghost is
active a live discrepancy requires a dormant or another active
row. Away from the roots, all discrepancies vanish. At a
relative late loss consisting of one dormant plus an early
active singleton at that mark, the early singleton also agrees:
its true nonzero \(h\) pool gives \(v=R\) (or the corresponding
aggregate at a ghost with nonzero pool). These uses require a
nonzero singleton pool, not division by every \(W\) value.

## 3. Ten marks

Exactly one loss occurs, in the last four effective positions.
The first seven effective positions are active distinct singletons;
the first is the ghost origin, and the next six are physical
lives at nonzero distinct clocks. A singleton pool is nonzero.

* If \(T\) is constant, or \(W\nmid Z\) and \(\deg T=1\),
  then \(T\) is coprime to \(H\). In the latter case the linear
  \(W\) divides \(T\), and if it divided \(H\) it would divide
  \(Z\), contrary to this case. The six live sites have
  \(v\ne0\), are off \(L_4\), and have forward \(r=T/L_4\).
  The old six-site front excludes them.
* If \(W\mid Z\) and \(T\) is quadratic, \(R=Z/W=H/T\) is
  cubic; its two complementary roots need two separate losses
  by §2, impossible.
* If \(W\mid Z\) and \(T\) is affine nonconstant, use
  \(G_*=R(c)-v\), corrected by \(K\), with model the quartic
  \(R\). Its old discrepancies must be in the unique late loss
  (a repeat wholly late, or a late dormant beside at most a
  settled early singleton). Strictness gives zero advances up
  through the first seven effective positions; evaluating all
  active full pools there gives \(JR+R Q_2=0\) at their seven
  distinct clocks. The advance error is genuinely \(K+vQ_2\).
  This polynomial has degree at most six and is identically
  zero. At the four distinct roots of \(R\), \(JR\) then has
  double zeros, impossible.
* Otherwise \(W\nmid Z,\deg T=2\). Write \(T=W U\) with
  affine nonconstant \(U\); then \(H=UZ\), so \(Z\) is a
  quartic with four simple roots. Take the grade-four input
  \(Z(c)-W(c)v\) corrected by \(K\). It vanishes at every old
  clock except possibly the root of \(U\), by the full terminal
  relation, and its \(h\)-pool is zero at every mark, **without**
  dividing by \(W\). Its unique late loss contains the one
  possible old discrepancy: the Lobatto cardinal at that root
  pays a nonzero ordinary mismatch, and any early active
  singleton has zero mismatch by the zero \(h\) pool of the
  input. Thus its advance is zero at the first seven complete
  earlier active fibres. The exact fifth-grade model and error
  give the polynomial \(W JZ+ZQ_2\), zero at these seven
  labels, even if a pool were zero. Its degree is at most six.
  At at least three roots of \(Z\), \(W\ne0\); the polynomial
  identity would make \(JZ\) vanish doubly at all three, which
  is impossible for its nonzero degree-five primitive.

When an earlier effective ghost is used for the advance
statement, every original active ghost coordinate of its fibre
is no later than its representative, and the compensated
input vanishes there prior to the cut. Thus these are reads of
the true forward advance, not reads of a shortened rooted tableau.

## 4. Nine marks and quadratic terminal multiplier

Now \(W\) is a nonzero constant and \(R=Z/W=H/T\) is at
most quartic. \(T\) is not constant. For quadratic \(T\) the
three simple roots of \(R\) and two distinct roots of \(T\)
partition the roots of \(H\). Both roots of \(T\) must carry a
live mismatch (§2) and use both losses. The reverse gate
therefore identifies a loss belonging to a root \(b\) of \(T\)
wholly in the last four effective positions, as either a
dormant there or two active copies there. In the dormant case
an earlier active singleton has zero discrepancy by §2.
Let \(a\ne b\) be the other root. The true grade-four input
of model \(P=(X-a)R\) obtained from
\[
                         (C-a)(R(c)-v)
\]
and the same grade-four \(K\)-correction has all old
discrepancies at the identified late loss. In particular no
new origin discrepancy is introduced by the correction (all
\(K\) elements vanish there). Strictness forces its advance to
vanish through the first seven effective old positions.
There are at least six complete active fibres among these
seven: the other loss can be an early dormant, an early repeat,
or an active copy paired with a late site; each reduces the
complete count by at most one. At every such fibre, pool the
true output \((JP)(c)+k+vQ_2(c)\) over all original active
coordinates. Every pool of \(h\) is nonzero, giving
\(JP+R Q_2=0\) there. This nonzero-model expression has degree
at most five, so is identically zero. At each of the three
distinct roots of \(R\), \(JP\) would then have a double zero
because its derivative is \(P\). This is impossible.

## 5. Nine marks and a nonzero affine root

Scale \(T=X-a\) with \(a\ne0\), so \(a\) is a root of
\(L_4\) and \(R=H/(X-a)\), \(R(0)=0\).
For **every** root \(x\) of \(L_4\) and every interior
choice \(a\), the exact finite certificate below gives
\(JR(x)\ne0\), including \(x=a\). The corrected input
\(R(c)-v\) has effective old support only at \(a\).
Before its first discrepancy a real live zero-\(v\) row at
nonzero \(x\) would require \(JR(x)=0\), since its advance
is zero by causality and its \(F_5\) error is zero there.
Likewise a virtual forward ghost with \(x=\lambda\ne0\),
\(v_*=0\), and \(\mu\ne0\) would require \(JR(x)=0\)
by the aggregate formula. In either case the trace implies
\(H(x)=0\). A virtual ghost with \(\mu=v_*=0\) can simply
be dropped. A virtual ghost at zero has \(v_*=0\) since
the \(hv\) mean there is \(R(0)=0\) and all live zero reads
of \(v\) are zero; all six of its positive inputs are zero.
No extra active forward clock zero can occur.

If the origin is live, one loss is already consumed by the
origin (dormant or sharing its ghost label zero). The
independent mismatch at \(a\ne0\) consumes the other loss.
The reverse gate puts that \(a\)-loss wholly late; as in §2
an early singleton in the dormant alternative has zero
discrepancy, and no earlier original ghost mismatch survives
the correction. Thus in the first seven effective slots,
removing the origin and the at-most-one zero or silent virtual
ghost leaves at least five distinct active forward reads
with no clock zero. Any other dormant nonzero read there
was excluded by the preceding primitive check. On their
regular rows \(r=T/L_4\), with any actual nonzero entry at
the removable root allowed by the
[five-site fresh-root gate](../erk10-adjacent-fresh-root-front/README.md).
That exact gate forces the fifth forward clock to be zero,
contradiction.

If the origin is a ghost, \(\lambda=0\) and it is the only
effective ghost. At \(a\) there must be two active live
copies: a sole active singleton has \(v=R(a)\), so a lone
dormant mismatch would be the first discrepancy and violate
\(JR(a)\ne0\). Two dormant copies or three live copies
on that fibre violate the local \(E_5\) rank. Off \(a\)
no repeated live label is possible, by equality of \(v\)
and the eigenrow obstruction. The other loss is therefore
one actually dormant live at a distinct nonzero root \(\beta\)
of \(R\) (no additional true live zero read exists).
If the late loss is the two copies at \(a\), the dormant
cannot precede any discrepancy, by \(JR(\beta)\ne0\).
The first five effective lives then contradict the same
fresh-root gate. Otherwise the late loss is the dormant
\(\beta\). It has to be fourth in reverse and to match the
third active clock by §1. But no \(h\)-active live can have
that label (off \(a,\lambda\) it has \(v=R(\beta)=0\)),
and the only effective ghost has label zero. Impossible.

## 6. Nine marks and affine root zero

Normalize \(T=X\), \(R=L_4\). A ghost origin is impossible:
then it is the only active ghost and \(\lambda=0\), so all
true \(v\) readings at active mark zero vanish, contradicting
the nonzero pooled \(h\) there and the mean \(R(0)=1\).
The live origin thus consumes one loss as in §1. No other
true live clock-zero site can have \(v=0\), and at most one
other such true live site, with nonzero \(v\), is possible
by the two-dimensional \(E_5\) local rank. If \(\lambda=0\),
all true live \(v\) at zero vanish, so there is no other such
live site at all. In that case the only possible repeat is
the already accounted origin/ghost repeat; any further late
loss is a nonzero dormant, forced to share the third active
reverse clock, whereas all live peers at its nonzero root of
\(L_4\) are \(h\)-silent and the ghost is at zero.

If \(\lambda\ne0\), distinct live sites at the same nonzero
clock off \(\lambda\) have the identical \(v=L_4\) and are
forbidden by the eigenrow obstruction (also true at \(\lambda\)
for two lives, since their \(v=0\)). Thus a late repeat
must be mixed at \(\lambda\), putting the retained ghost
within the last four. A late dormant is fourth after three
active distinct sites and must have their third clock. If
that clock is not \(\lambda\), it is a nonzero root of \(L_4\)
with no possible active peer; if it is \(\lambda\), precisely
the active ghost must furnish the peer. Indeed an additional
active live there and the required active ghost would already
cost another loss beyond origin plus dormant. In every
permitted case the ghost lies in the last four. The first six
effective old sites after dropping the live origin are then
distinct active lives off \(L_4\). At a live clock zero their
response is still \(r=0=X/L_4(0)\) since the actual \(v\)
is nonzero (and the mean fixes it). The genuine six-site
forward gate excludes them.

## Exact finite primitive receipt

Run `python3 replay.py`. Polynomial division of \(H\) by
\(X-a\) and exact formal primitive evaluation give a 4-by-4
table, checking **all** \(a,x\) at the distinct complete split
of \(L_4\) mod 59. Its simple roots are \(14,23,37,46\);
the product of the 16 residues is 47. Indeed the product of
all ordered evaluations over the roots of \(L_4\) is symmetric,
and its rational denominators (powers of 42 and of the
primitive denominators) are 59-units. The split retains
degree four and distinct roots, so the nonzero reduction proves
that exact characteristic-zero product nonzero. The accompanying
stock Lean scalar file independently checks the same fixed
finite nonzero receipt. The tableau ranks, chronology and
existing linear-bank transfers are mathematical dependencies,
not a native end-to-end Lean theorem.
