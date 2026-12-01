# Four living pure dimensions forbid the two-phase full-spread ERK12 coupling

**Result.** At strict real width nineteen and ordinary rooted order
twelve, take \(f_5=5,f_6=7\), full spread \(F_6=F_5+CF_5\),
clock-invariant true \(K=L_2\), and a nonzero first residual
\(\ell=bA-b(I-C)\) on exactly two numerical labels.
The already reduced coupled case cannot have phase rank two
when \(\dim(BF_5)=4\), \(B=\operatorname{diag}b\).
Thus the rank-four living survivor, if any, has two supports
of size exactly three, with one true grade-five phase at each.
The proof permits actual raw support, including physical origin.
Living rank at most three and the one-phase case are not excluded.
The unrestricted real interval remains **19–21**.

Use true grade rooted size minus one, \(W=\operatorname{Ann}(E_6)\),
and the known actual \(W=L_5=K+\rho P_2(C)\) with true
\(\rho\in L_3\). The [local phase graph](../erk12-nineteen-five-seven-unit-free-local-products/README.md#3-the-exact-two-clock-phase-graph-in-full-spread)
gives the physical supports \(D_a,D_{a'}\) of the local parts
\(k_a,k_{a'}\) of \(\ell\), with
\[
 K=\mathbb Rk_a+\mathbb Rk_{a'},\quad
 E_5|_{D_a}=E_6|_{D_a}=k_a^\perp,\quad
 E_5|_{D_{a'}}=E_6|_{D_{a'}}=k_{a'}^\perp .
\]
Modulo the independent constants, their joint \(E_5\) reads
are the graph of an isomorphism between the two true phase
spaces. Their common dimension is \(k=|D_a|-2=|D_{a'}|-2\le2\).
The local phase image of actual \(F_5\) is the same graph,
since the actual scalar polynomial part is constant at each
clock. In particular if one phase of a true \(F_5\) vector
vanishes, both do. Suppose \(k=2\), so both supports have
four physical entries. We show this is incompatible with
the actual living rank four.

Put \(M=BF_5\subset W\); the inclusion is the true product
cost \(5+6=11\). It has rank four, and the pure raw kernel
\(H_5=F_5\cap\ker B\) has rank one.
The real invariant-intermediate debit used in the
[dense unit cut](../erk12-nineteen-five-seven-dense-unit-prefix/README.md#2-at-most-one-late-dimension-with-actual-nilpotent-advance)
has the following independent consequence: for any actual
clock-invariant \(V\subset F_6\),
\[
                          \dim(V/(V\cap F_5))\le1 .
\]
Otherwise \(F_6=F_5+V\), since \(f_6-f_5=2\), and then
\(CF_5\subset F_6,\ CV\subset V\) would make \(F_6\)
itself invariant, forbidden. The following argument tracks
this invariant rank on original raw coordinates.

## 1. Both residual supports are actually living

First suppose \(b_i\ne0\) for every \(i\in D_a\cup D_{a'}\);
raw rows elsewhere are unrestricted.
Decompose each \(R\in W\) uniquely as
\[
                  R=\lambda_a k_a+\lambda_{a'}k_{a'}+\rho P(C),
                                       \qquad P\in P_2 .
\]
On the respective physical support, dividing by its nonzero
ordinary weights says that the phase of a genuine \(F_5\)
lift of \(R\in M\) is
\[
        \lambda_a\,\kappa_a+P(a)\,\omega_a,\qquad
        \lambda_{a'}\,\kappa_{a'}+P(a')\,\omega_{a'},
\]
where \(\kappa_x\) is the phase of \((k_x)_i/b_i\) and
\(\omega_x\) the phase of \(\rho_i/b_i\) on \(D_x\).
These are purely supported evaluations, not a division at
any raw row. Since the real phase has rank two at each
support, \(\kappa_x,\omega_x\) must be independent there.

Dimension four of \(M\) inside rank-five \(W\) implies
\(\dim(M\cap K)\ge1\). If it contained a nonzero local
\(k_a\) alone (or \(k_{a'}\) alone), a true \(F_5\) lift
would have zero phase on the other support and a nonzero
phase on this one, forbidden by the graph.
Therefore \(M\cap K\) is a line with both local coefficients
nonzero. The graph maps the \(\kappa_a\)-line to the
\(\kappa_{a'}\)-line (apply it to that actual line).
Now \(M\) projects onto all \(P_2\) in \(W/K\), since
its kernel has rank one. Choose a \(P\) with \(P(a)=0\)
and \(P(a')\ne0\), and an actual \(F_5\) lift of a row
in \(M\) above it. Its \(a\)-phase is in the
\(\kappa_a\)-line, but the \(a'\)-phase has a nonzero
\(\omega_{a'}\) coefficient, contradicting the graph.
This rules out phase rank two in this case.

## 2. One of the actual residual supports meets a raw row

Suppose \(i\in D_a\) is raw, with \(b_i=0\).
Evaluation at \(i\) is a nonzero functional on \(W\),
because \((k_a)_i\ne0\). Its kernel contains \(M\),
so by dimensions \(M=\ker(\operatorname{ev}_i|_W)\).
Every other raw coordinate of \(D_a\) also has
nonzero \(W\)-evaluation, and the corresponding
functional is a multiple of this one, with the same
kernel. No coordinate of \(D_{a'}\) can be raw:
its evaluation is nonzero on \(k_{a'}\) whereas the
functional at \(i\) kills \(k_{a'}\).
Thus all actual \(D_{a'}\) positions are living.

In the decomposition above, the single condition defining
\(M\) is
\[
                    \lambda_a=-qP(a),\qquad
                          q=\rho_i/(k_a)_i .
\]
The parameters \(\lambda_{a'}\) and \(P\in P_2\) are free.
On \(D_{a'}\), phase rank two requires that
\(\kappa_{a'},\omega_{a'}\) as in §1 are independent.
Even if \(P(a)=0\), the free \(\lambda_{a'}\) and \(P(a')\)
still give all two independent \(a'\)-phases. A true
pure \(F_5\) lift of each such row has zero original
read at every **living** point of \(D_a\): both its row
components are zero there and its individual \(b\) is
nonzero. It also has zero literal origin read, regardless
of whether original row \(1\) is raw and in \(D_a\).

Let \(R_a\subset D_a\) be its set of raw coordinates
and \(r=|R_a|\). The local values of all these genuine
pure lifts on \(D_a\) are supported on \(R_a\), kill \(k_a\)
and have zero origin read. Write \(\epsilon=1\) if
physical origin is in \(R_a\), zero otherwise. Since the
two \(a'\)-phases are independent and the phase graph
has injective opposite projection, their \(a\)-reads must
supply at least two independent dimensions. The space of
values supported on \(R_a\), anchored, and killing \(k_a\)
therefore has dimension at least two. For \(r\ge2\) its
dimension is exactly \(r-1-\epsilon\): the anchor, when
present, is independent of the \(k_a\)-read since
all its support coefficients are nonzero and there is
another coordinate. For \(r\le1\) the dimension is zero.
In particular the genuine phase rank two needs
\(r-1-\epsilon\ge2\).

Realize this entire anchored raw space as original vectors
supported on \(R_a\), with zeros elsewhere; call it \(V_a\).
It is actually in \(E_6\): all \(W\)-evaluations at the
raw \(D_a\) coordinates are proportional to the same
nonzero functional on \(W\), with proportionality constants
proportional to their \(k_a\)-entries. So a vector with
zero \(k_a\)-read kills all \(W\).
It is genuinely in \(F_6\) by actual anchored scalar separation,
since its ordinary marked reads are zero at all raw positions.
It is clock-invariant, supported at the one clock \(a\).
As \(\dim V_a\ge2\), the general invariant bound above
forces \(V_a\cap F_5\ne0\). Its members are raw, so this
intersection is the actual one-dimensional \(H_5\).

But any vector in this intersection has zero \(a'\)-phase
(by its disjoint support) and thus zero \(a\)-phase.
It is constant on all of \(D_a\). If there is a living
coordinate there, that constant is zero because it is
supported on the raw subset. If physical origin lies
there, its anchor likewise gives zero. In either case
this makes the vector zero everywhere, contradiction.
The only case not handled by those two zero coordinates
is all four \(D_a\) coordinates raw with no origin there.
Then \(\dim V_a=3\), at least two beyond the rank-one
\(H_5\), forbidden by the invariant bound. This completes
the true raw-origin and repeated-stage audit.

Therefore \(k=2\) is impossible at actual living rank four.
Together with the
[maximal living-rank exit](../erk12-nineteen-five-seven-two-label-maximal-living/README.md),
the genuine two-phase chart requires \(\dim(BF_5)\le3\).
The remaining rank-one phase requires both support sizes
to be three; it is not shown impossible here.

[CoupledRankCosts.lean](CoupledRankCosts.lean) checks the
finite support and rank arithmetic on stock Lean. The
original support, real phase-graph and pure-raw deductions
above are written.
