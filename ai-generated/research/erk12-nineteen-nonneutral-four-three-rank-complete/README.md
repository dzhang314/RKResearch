# Every escaping nonneutral four/three tableau has eighth and ninth ranks 17 and 18

**Result.** Retain the actual protected real strict
nineteen-stage ordinary rooted ERK12 hypotheses
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad(f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad(\dim L_4,\dim L_5)=(4,5),\quad
 (r,q)=(4,3),\quad BF_6\not\subset K .
\]
Here \(C=\operatorname{diag}(c)\), \(Y=I-C\),
\(B=\operatorname{diag}(b)\), and \(U,K\) are
the invariant pure and dual cores. Suppose the actual
\(w=Ad\notin U\), where \(d=Ac-c^2/2\).
Then, with true grade equal to rooted size minus one,
\[
 E_8\not\subset\mathcal H,\qquad
 \dim E_8=17,\qquad
 E_9=\ker h,\quad \dim E_9=18,\qquad h=2bYA-bY^2,
 \qquad \mathcal H=K^\perp .
\]
The true \(h\) has singleton clock \(\kappa=c_{18}\).
The previously open larger localized redundancy at
the later fixed failure is retained. Except in a
specific five-distinct-amplitude case described below,
\(h\,\operatorname{diag}(w)=w_{18}h\).
These are rank and support restrictions, not an
exclusion of the protected \(r=4,q=3\) chart.

## 1. The actual escaping product

Use the original
[complementary fixed-cubic theorem](../erk12-nineteen-nonneutral-four-three-escaping-square/README.md)
and its
[firstness theorem](../erk12-nineteen-nonneutral-four-three-fixed-cubic-firstness/README.md).
Thus \(F=QP\), the later positive fixed failure
has clock \(a\) with \(Q(a)=0\) and \(p=P(a)\ne0\),
its strict prefix does not match \(g=P(c)-w\)
by the local pure core, and
\[
 F_5\cap U=\langle d,u_*\rangle,\quad
 U=\langle d,u_*,Cu_*\rangle,\quad
 U_1=w^2-P(c)w\in U .
\]
The actual \(u_*\) is genuine grade five.
Separate the \(d\)-supported block if \(a=c_2\)
by the original
[four-peer block splitting](../erk12-nineteen-nonneutral-four-three-four-peer-escape/README.md#1-the-actual-supported-d-block-separates).
The proof of that splitting uses no assumption on
the nondirty rank: the actual \(dw\) and \(du_*\)
have grades five and seven, respectively; \(w=0\)
on the \(d\)-block; and \(du_*\in U\) by clearing
the true terminal \(JF\) direction and comparing
the other nine effective labels.
The local nondirty carrier at \(a\) is
\(\langle1,w,u\rangle\) of rank three, with
\(u=u_*|_{\mathrm{nondirty}}\ne0\).
The nonmatch and the nonzero fixed/head pairing
that earned this local rank are the original ones.
The actual \(BU\subset K\) makes \(u\) radical
for the diagonal \(B\) form on this local carrier.
The exact local masses from the Cauchy and square
theorems are
\[
          b1=\omega+\nu,\qquad bw=p\nu,\qquad bw^2=p^2\nu,
                  \qquad \omega=\omega_a>0,\quad \nu\ne0 .
\]
Removing the \(d\)-block changes none of these
actual pools. In particular this carrier is not
just a collection of unweighted scalar values.

The local square correction is either
\(U_1|_{\rm nondirty}\ne0\), in which case
\(u\) is a nonzero scalar multiple of \(w(w-p)\),
or it is zero. In the former case there are
**at least four distinct actual \(w\)-amplitudes**.
Otherwise the grouped row \(b_i w_i(w_i-p)\)
has at most three nonzero groups and vanishes
at moments \(1,w,w^2\) by the local radical
identity. Vandermonde forces its every group to
be zero. The only possibly nonzero ordinary
pools are then at \(0,p\); their masses must be
\(\omega,\nu\), so both amplitudes occur.
There is at most one remaining, nonmodel
amplitude. On the strict prefix of the actual
constant failure, no \(w=0\) row is possible
because both \(w,u\) would be zero there.
At \(w=p\), both \(p-w,u\) are zero; at the
at most one nonmodel amplitude, \(p-w\) is
a fixed multiple of \(u\). Thus \(g\) would
match the core on the whole strict prefix,
a contradiction. Consequently \(wu\) is a
true cubic with nonzero leading coefficient
on at least four distinct values, not in
the local span \(\langle1,w,w^2\rangle\).

If the local square correction is zero,
\(w=0,p\) pointwise. Before the failure,
a match of the constant is possible on the
zero group only with nonzero \(u\) there.
The actual nonmatch of \(p-w\) requires
both amplitude groups to have appeared
before the failure, and a nonzero \(u\)
on the \(p\) group there as well: if
only the zero group had appeared, scale
its constant match by \(p\); if only the
\(p\) group appeared, the zero core matches
\(p-w\). If both appeared but \(u=0\)
on all the \(p\)-predecessors, the
zero-group matching multiple of \(u\)
would also match \(p-w\) globally.
Since each actual group has nonzero
ordinary mass \(\omega,\nu\) and zero
weighted \(u\)-mean (test the radical
on \(1-w/p,w/p\)), this nonzero earlier
\(u\) forces variation within each entire
group. This is valid with arbitrary
individual coefficient signs and zero
weights. Now \(wu\) cannot be in
\(\langle1,w,u\rangle\): variation in
the zero group forces its \(u\)-coefficient
to be zero, versus coefficient \(p\ne0\)
in the \(p\) group.

Thus in all cases the genuine product
\(wu_*\in F_8\), paid at \(3+5=8\), is
outside the actual invariant \(\mathcal H\).
This argument does not promote an isolated
localized accessory to genuine grade five.

## 2. Full width ranks and location of the true adjoint

The true twofold clock spread of \(E_6\)
has rank sixteen, lies in \(\mathcal H\),
and is contained in \(E_8\).
The exact protected cap is \(\dim E_8\le17\)
by the paid independent \(h,Bw\) reads.
Indeed \(h\in K\) by the paid order-two
residual and its actual marks in \(L_5\),
and \(h_{18}=-b_{18}(1-\kappa)^2\ne0\)
by protection. The true \(Bw\) kills
\(E_8\) at cost \(3+8=11\), is not in
\(K\) by the nonzero constant coupling,
and is therefore independent of \(h\).
The escape proves equality and the actual
\(\operatorname{Ann}(E_8)=\langle h,Bw\rangle\).
If \(h\) saw two numerical clocks then
\(h,hC\) would be independent rows in
\(K\) killing \(E_8\) at true costs two
and three. Together with \(Bw\) that
contradicts this rank-two annihilator.
Thus \(h\) sees exactly \(\kappa\).

The third true clock spread of \(E_6\)
is \(\mathcal H\), of rank seventeen
by the actual adjoint head count.
The genuine \(E_9\) contains it and
the previous escape, and \(h E_9=0\)
at cost \(2+9=11\).
Therefore \(E_9=\ker h\) has rank
eighteen. Every claim here concerns
full original numerical spaces.

## 3. Exact one- and two-redundancy alternatives

The local nondirty carrier has rank
three and its redundancy is nonzero
by the fixed-root firstness theorem
and the disjoint \(d\)-block.
Since \(\dim K=2\), its actual number
of peers is four or five.

With four nondirty peers, the
[four-peer theorem](../erk12-nineteen-nonneutral-four-three-four-peer-escape/README.md)
gives the precise chronology.
If \(\kappa\ne a\), the
[different-clock inlet](../erk12-nineteen-nonneutral-four-three-four-peer-reverse-inlet/README.md)
shows \(h\) is supported at one actual \(w\)
amplitude. If \(\kappa=a\), \(h\) kills
the mixed product which the one nondirty
relation detects, so it is entirely on the
separate \(d\)-block. This forces \(c_2=a\)
and \(w=0\) at all its support. Moreover on
that block the local pure room is just the
\(d\)-indicator, since the other local pure
line is on the nondirty complement. Its
one remaining redundancy means that this
block consists of precisely original 2
and 18. The actual \(Bd\in K\) and common
nonzero \(d\)-amplitude give \(b_2+b_{18}=0\).
No deletion of that pair is asserted.

With five nondirty peers, both dimensions
of \(K\) are on this block at \(a\), so
\(\kappa=a\), and \(h\) is supported
there. If the square is binary \((0,p)\),
both amplitude groups have \(u\)-variation,
so their sizes are two and three.
The true \(h\) kills \(1,w,u_*,wu_*\)
through their stated grades. Its
restriction to each amplitude group
therefore kills both \(1\) and \(u\),
and the two-peer group's two unequal
\(u\)-values give zero restriction.
Thus \(h\) lies on the three-peer group,
at a single \(w\) amplitude.

In the nonzero-square case there are
at least four distinct amplitudes as
proved above. With exactly four,
\(h\) kills \(1,w,w^2,w^3\) through
their genuine grades, so its grouped
sums at each amplitude are zero.
Only one amplitude is repeated;
thus \(h\) is a multiple of its
literal two-peer contrast.
With five distinct amplitudes, the
true \(h\) is instead the nonzero
one-dimensional barycentric relation
annihilating \(1,w,w^2,w^3\).
It has no zero coefficient on these
five peers, since any four would
give an invertible Vandermonde
matrix. In this last case one cannot
claim the amplitude eigenrow
identity. The actual other local
relation can be chosen as
\[
                 k=h(\operatorname{diag}(w)-w_{18}I).
\]
It kills \(1,w,w^2\), is independent
of \(h\), and \(k_{18}=0\).
This algebraic choice does not
change any original reads.

This is an exact written rank and support
proof. It extends the rank conclusion of
the four-peer result, not its detailed
four-peer chronology. The full width
nineteen question remains open.
