# Original and reverse multiclock dirt with nonzero common reading: complete real exit

**Scope.** An actual strict real fourteen-stage order-ten tableau,
$f_4=3$, $BF_4=0$, with multiclock original quadratic defect $d$ and
multiclock leading adjoint $h$, cannot have $h\circ d\ne0$.
If $h\circ d=0$, each dirty physical axis lies in $F_5$; that separate
pure-axis residual is not counted here.

Use the [true width-fourteen ledger](../ERK10-FOURTEEN-STAGE-EQUALITY.md)
and [spectral rigidity](../erk10-full-row-clock-rigidity/README.md).
Write $C=\operatorname{diag}(c)$, $Y=I-C$, $B=\operatorname{diag}(b)$,
$d=Ac-c^2/2$, and $h=2bYA-bY^2$. Since $f_3=2$ and $d,Cd$ are
independent, $F_3=d\mathcal P_1$ and $F_4=d\mathcal P_2$ by the
clock noninvariance of $F_3$. There are at least four dirty numerical
labels, otherwise $F_4$ would be clock-invariant against the incoming
gain. In particular $U=d\mathcal P_3$ has dimension four and lies in
$F_5$. The true pure $d^2$ belongs to $F_4$, so a quadratic-or-less
$G$ satisfies $d_i=G(c_i)$ at every nonzero $d_i$. Every dirty stage has
zero ordinary weight. The full $V_3$ is $h\mathcal P_2$ with no
eigenrow. The actual coordinatewise row $h\circ d$ kills $E_5$
because $dE_5\subset E_7$. Thus $h\circ d=h Q(c)$ for some
quadratic-or-less $Q$, nonzero in this chart. At each individually
$h$-active dirty row $G(c_i)=Q(c_i)$, and at each $h$-active clean
row $Q(c_i)=0$. There are at most two **active clean marks**.

Let $H=XL_4$, $L_4=42X^4-84X^3+56X^2-14X+1$, and let
$g=e_{14}-30b_{14}H(c)$, the actual grade-five terminal
correction in $F_5$. We retain the literal distinction between
$g\in U$ and $F_5=U+K g$.

## Zero-base-safe local clock return

Use the actual normalized strict transpose. Initially choose
$\Delta=b_i$ on lives, $h_i$ on active ghosts, and 1 otherwise;
then $\ell=b/\Delta$ and $u_R=h/(2\Delta)$.
Write $y=1-c$. All used equations are the
[paid masked linear recurrences](../erk10-two-zero-masked-unbalanced/README.md#a-strict-masked-13-row-bank-not-division-by-zero)
on $y\ell,y^2\ell,y^3\ell,u_R,yu_R$, with no full reverse order.
For the local entrance remove all ghosts or dormant live rows
where $y\ell=u_R=0$ since all five **tested power/pure**
sources vanish there. This is not a claim to preserve $M\ell$ when
a live zero-clock site is skipped. Keep the actual terminal as the
distinguished starting row. At active sites one can normalize by
nonzero $u_R$; retain one earliest reverse representative of each
equal tested state $(y,\ell/u_R)$, rerouting taps only to earlier
equal donors. Such normalized duplicates have equal input and
prescribed output readings for these tests. Original 13 remains
and has $y\ell\ne0$ and $u_R\ne0$.

Four distinct active labels immediately after the true reverse
origin are forbidden by the masked local lock. That lock extends
to the unmodified bank: an omitted active duplicate has the
same calibrated ratio as its earlier representative, and every
omitted dormant row has $y(u_R-\lambda y^k\ell)=0$ already.
The original recurrence and true scalar moments give the
contradiction exactly as in its proof. A genuine repeat of
active unequal tested states at a common nonzero $y$ cannot
occur in the first three: the normalized difference kills
$1,y$ on at most two preceding distinct active labels, yet
its two first-power target values differ. Likewise an
ordinary dormant $y\ne0$ with at most two preceding distinct
active labels is impossible by the $u_R,yu_R$ laws and its
nonzero quadratic target. In the applications below, any
repeat retained after compression has a nonzero reflected
clock: active zero-reflected ghosts have only the single
zero-base state, and no active ordinary zero-reflected state
occurs in a repeated active label. At least four active labels
exist, so the first event must be ordinal four.

In either genuine fourth event the first three active reflected
clocks are distinct $A_0,B_0,C_0$. Put $z$ for the nonzero
event clock and $\rho_i=y_i\ell_i/u_{R,i}$ at the preceding
active sites. The fourth (dormant) pure tests, or difference
of the active repeated normalized rows, have a donor
covector proportional to the highest divided difference
$\delta_3$ on these three sites, since it kills $1,y$.
Its three power target values give
\[
  B_j:=\delta_3(y^j\rho)=\lambda z^{j+1}/(j+2),\quad
  j=0,1,2,\quad\lambda\ne0 .
\]
At a dormant site the extra nonzero factor $z$ in its
prescribed targets is absorbed in $\lambda$.
On the first three active rows $\delta_3N=\nu\delta_2$
(by strictness and the affine true $N1$), so the first
two power tests give
$\nu(2z-3C_0)=\nu(3z-4C_0)=z$. Hence $z=C_0$.
Inverting the three divided differences on the quadratic
interpolant gives the numerical $\rho_i$ proportional to
\[
  \mathcal B(Y)=6Y^2+(4z-6\sigma_1)Y+3z^2-4z\sigma_1+6\sigma_2
\]
with elementary $\sigma_i$ on $A_0,B_0,z$. In particular
\[
  \mathcal B(B_0)=z(2A_0-z),\qquad
  \mathcal B(z)=3z^2-4(A_0+B_0)z+6A_0B_0.                       \tag{2}
\]
Both second and third ordinary power bases cannot be zero:
the first equality would set $A_0=z/2$, and the other becomes
$z(z-B_0)\ne0$. This uses the actual zero-base ghost slots;
a ghost with $y=0$ at a different label causes no omitted equation.

## The actual Lobatto exits

If $g\in U$, every old **clean physical** clock is in
$S=\{0\}\cup\{L_4=0\}$, since $g$ vanishes at it. In particular
no old true live has clock 1. At a nonuniform retained repeat
at least one row has nonzero ordinary base; otherwise the
states would already have been merged. Its mark is therefore
in $S$, as is a dormant ordinary event's. Only two distinct
clean ordinary marks are active, so at least one of the second
and third entrance states has zero base. If the second does,
the first and third are ordinary and (2) forces the forbidden
doubling of two nonzero reflected Lobatto values. If the third
does, the first two are ordinary and (2) vanishes at three
distinct forward sites $a,b,q$ of $S$. The corresponding
polynomials $2a-1-b$ and
\[
       3(1-q)^2-4(2-a-b)(1-q)+6(1-a)(1-b)
\]
are nonzero for **every** indicated distinct ordered assignment:
the exact products of residues over all 20 and 60 assignments
are 223 and 9 modulo 227. This is the full split of the quartic,
so the symmetric rational products are nonzero in characteristic
zero (denominator 42 is a unit there). It closes $g\in U$.

If $g\notin U$, any two old clean same-clock rows would
agree on the actual profiled $E_5$ by $F_5=U+K g$.
Similarly any two dirty same-clock rows agree (since
$d=G(c)$ there). Both are impossible by no eigenrow.
There is at most one clean and one dirty at any mark, and
they cannot **both** be $h$-active because $Q(c)$ cannot
equal both zero and nonzero $d$. Hence every active label
is an individual singleton. The $h$ measure cannot be
balanced, and its eight paid scalar moments require at
least nine active labels. At most two are clean, so at least
seven dirty actual stages occur. Real ordinary precision
and terminal 1 force at least six distinct live abscissae
by testing $(1-X)$ times the square of the nodal product
on the other labels if at most four. Thus at most eight
zero weights, and only seven or eight are possible here.

No active repeat is possible. The first nonzero dormant
ordinary event (after zero-power sites are set aside)
must be fourth and match the third active clock.
A clean matched dormant cannot share its old clock with
any other old clean physical row. Thus the third donor is
a dirty ghost, hence zero base. The first two are both
actual live clean actives by (2), and their reflected
clocks are nonzero (the second's $\rho$ cannot be zero).
The event clock also has nonzero $y$. In the case of an
old active live at clock 1, its zero $\rho$ would place
it outside the first two, which are the only two active
clean marks; hence that old state cannot be active.
These observations justify the local return also in the
presence of a possible excluded endpoint duplicate.

If the genuine scalar live hull is Lobatto, the third-ghost
equation of (2) is excluded by the same 60-case residue,
with all three of these true live clocks in $S$.
In particular at exactly six distinct live labels and with
both endpoints present, no solution survives (Lobatto
uniqueness: the four interiors are orthogonal under
$X(1-X)$ to degree at most three). This removes eight dirty
rows, since all remaining six sites include the true origin.
It also removes a live old endpoint duplicate at 1:
with total live count at most seven, that forces at most
six distinct labels and, if feasible, exactly six incl
the origin (seven live needs exactly seven dirty rows).

The residual has exactly seven dirty stages. At seven
zeros the physical origin is genuinely live and all true
lives have distinct labels. At eight zeros the extra clean
ghost must be the physical origin, since otherwise the
six live labels would include both endpoints. In either
case the six distinct **older clean physical** clocks
are $0,a,b,u,v,w$. Here $a,b$ are the first two active clean
marks of the actual reverse and $w$ the dormant fourth.
The rest $u,v$ are the first and second nonzero nonroot
clean sites in original chronology: $w$ is the last such
old site since all others are dormant and it is the first
nonzero one seen from the other end. The true old origin
is earliest even if unscored. At least seven distinct
active dirty sites make $G=Q$ identically. Thus $G$ is
genuinely quadratic, with its two different simple roots
$a,b$ (both distinct from 0 because physical origin is
not either late active row in this residual). Rescale by
its nonzero leading coefficient and use monic $G$ below.

## True scalar and two actual forward reads

The real rule of precision nine has actual live hull
$X^\epsilon(X-1)G(X)(X-u)(X-v)(X-w)$, where $\epsilon=1$
at seven zeros, and 0 when the origin is unscored at eight.
The label list has the distinctness above and excludes
old clock 1. The quartic-or-less actual primitive
$A[C(G(c)-d)]$ has model $J[XG]$, with pure error
in $F_4=d\mathcal P_2$; here $d$ is divided by the same
leading scale used for monic $G$. At physical $u$ its
input is zero on every predecessor: the dirty reads
vanish, both roots vanish, and $X=0$ at the origin.
The receiver is clean, so
\[
               J[XG](u)=0 .
\]
Equation (2) at the third ghost, expressed in physical
clocks, is exactly $\int_w^1(1-X)G(X)\,dX=0$ after
extracting its nonzero square factor in $1-w$.
Both statements use actual physical marks, not their
assumed numerical sorting.

The grade-four input $C(C-u)(G(c)-d)$ has model
$P=X(X-u)G$. Its true advance is grade five with model
$JP$ and pure error in $U+K g$, hence its error on
old clean receivers is a common scalar multiple of
$H$ there. The actual input is zero until $v$ inclusive
of all its predecessors, so this advance is zero at
both $u,v$. Consequently the division-free gate is
\[
                   H(u)JP(v)-H(v)JP(u)=0 .                    \tag{3}
\]
No division by either $H(u)$ or $H(v)$ is made.

## Exact regular eliminants, with singular slope separated

Write monic $G=X^2-sX+p$. The two scalar primitives give
$6p=4su-3u^2$ and
\[
      (4u-2-4w)s=3u^2-1-2w-3w^2 .
\]
When $D=4u-2-4w\ne0$, replace $G$ by
$\widehat G=DG$ without changing any necessary vanishing.
With
\[
 A_j=\int_0^1 X^{j+\epsilon}(X-1)
             \widehat G(X)(X-u)(X-w)\,dX ,
\]
precision nine gives $A_{j+1}=v A_j$ for
$j=0,\ldots,3-\epsilon$.

The pivot $A_0$ is genuinely nonzero. If zero, moments
$A_0,\ldots,A_{4-\epsilon}$ vanish. For $\epsilon=0$,
the degree-four polynomial $\widehat G(X)(X-u)(X-w)$
then contradicts the positive $(1-X)$ Gram against itself.
For $\epsilon=1$ it must be a scalar multiple of the
unique quartic $L_4$ by orthogonality through three under
$X(1-X)$. But then $a,b,w$ are three distinct Lobatto
interiors, contradicting the exact last equality of
(2). This same argument works for the monic singular
calculation.

Use $v=A_1/A_0$ in (3) after removing its obvious
factors $uv(u-v)$ (nonzero); preserve the other factor
and clear powers of $A_0$. The replay uses the minors
$A_0 A_j-A_1 A_{j-1}$ for $2\le j\le4-\epsilon$,
and the substituted cross. Taking pairwise resultants
of the first minor with the other constraints does not
claim sufficiency of their projected roots. For
$\epsilon=0$ the common projection factors have degrees
1 (multiplicity 4) and 14. For $\epsilon=1$ the common
factors have degrees 1 (multiplicity 4), 4 and 10.
At the degree-one $u=3/4$, the exact joint gcd in $w$
is $(w-1/4)^2$, so $D=0$, excluded in this case.
In each nontrivial exact number field the actual joint
gcd in $w$ is linear and divides $A_0$. These are
exact common-fiber computations, not overlapping
projection coincidences.

For $D=0$ the numerator equation forces $u=3/4,w=1/4$
and $G=X^2-sX+s/2-9/32$. The ordinary scalar minors
in $s$ alone have gcd one for each $\epsilon$; no division
by the former slope is made there. This completes all
regular nonzero-common-reading branches.

Run python3 -B local.py with SymPy and python-flint.
It re-derives both eliminants, checks the exact factor
inventories and joint gcds, and includes the finite
Lobatto double/triple checks. TwoMulticlocksLobatto.lean
separately checks the latter with the four split residues.
The full flags and physical steps above are mathematics,
not a native end-to-end tableau proof.
