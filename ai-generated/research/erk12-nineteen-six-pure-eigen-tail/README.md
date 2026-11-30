# A nonaligned first eigenline cannot support six quintic pures at ERK12 width nineteen

**Result.** No strict real width-nineteen ordinary rooted order-twelve
tableau with \(f_5=6,f_6=7\) has a nonzero first adjoint residual
\(\ell=bA-b(I-C)\) which is a clock eigenrow and whose true
\(L_2\) is noninvariant. This retains all zero-weight positions,
any possible same-clock peers, and both actual penultimate
support statuses. Together with the [unit-marker](../erk12-nineteen-six-pure-unit-marker/README.md)
and [cyclic-tail](../erk12-nineteen-six-pure-cyclic-tail/README.md)
packets, this leaves only invariant \(L_2\) on the nonaligned
side of \((f_5,f_6)=(6,7)\). The aligned mixed-core case and
the two lower pure-rank patterns remain separate. No new
unrestricted stage bound is claimed.

Use true grades, \(Y=I-C\), \(B=\operatorname{diag}(b)\),
and actual \(F_j,E_j,L_j\). The physical terminal is living
by the real width-nineteen floor. At \(c_{19}=1\) the full
actual \(L_5=W=\operatorname{Ann}(E_6)\) makes \(e_{19}\)
a literal unit marker. Hence write \(t_*=Y_{19}\ne0\).

## 1. The first eigenline is a literal duplicate contrast

The full true nonaligned ranks are \(\dim L_j=j\) through
five. By the lagged Hermite debit \(L_4,L_5\) are noninvariant;
by the two-detector outgoing Hermite debit into the one-rank
increase \(L_4\), \(L_3\) is noninvariant. With the assumed
noninvariant \(L_2\) and initial rank \(E_6=14\), each next
\(E_j+CE_j\) gains at least one and saturates its actual
backward cap. Thus
\[
       E_j=P_j(c)+U+wP_{r+j-6}(c),\qquad
       \dim E_j=j+8,\qquad 6\le j\le10 .
\]
Use the already
[proved one-escape flag](../erk12-nineteen-six-pure-unit-marker/README.md#1-the-precise-delayed-comparison)
\(F_5=U+wP_{r-1}, F_6=U+wP_r\), \(\dim U=6-r\).
The [invariant-intermediate debit with \(V=F_6\)](../erk12-nineteen-six-pure-aligned-raw/README.md)
also makes \(F_6\) noninvariant, so any single-clock member
of \(F_6\) lies in the actual \(U\).

At each clock the local numerical read of \(E_5\) is the
same as that of every \(E_j\), \(6\le j\le10\): it is
\(\operatorname{span}(1,w)+U_x\).
This local space is a unital coordinate **subalgebra**.
Indeed choose arbitrary actual \(E_5\) lifts for two of
its local reads; their pointwise product is truly in
\(E_{10}\), with the same local numerical room.
On a finite set any such real subalgebra is exactly the
space of all vectors constant on its feature classes:
take a member that distinguishes the different classes
(a generic linear combination of its finite basis)
and interpolate to obtain each class indicator.
There is no grade-four head or bounded raw-count premise.

Any single-clock row of \(W\) lies in \(L_2\) because
it kills all true clock shifts through \(E_9\).
Since \(\mathbb R\ell\) is invariant, a second
independent localized row in \(L_2\) would make \(L_2\)
invariant. Thus \(\mathbb R\ell\) is the entire local
annihilator, and the subalgebra description makes it
exactly the contrast of one actual duplicated pair.
The pair includes original terminal because
\(\ell_{19}=-b_{19}t_*\ne0\). Let \(i<19\) be its fellow
copy. Every genuine input through \(E_{10}\) has equal
reads on this actual pair. Put \(\rho=\ell A\).
It is nonzero, since otherwise their two entire incoming
rows are identical, their profiles agree at all grades,
and the later row and its weight can be merged at
ordinary order twelve, forbidden by width eighteen.
Strict nilpotence also prevents \(\rho\) a nonzero
multiple of \(\ell\). Noninvariance and exact
one-step ranks now give
\[
               L_j=\mathbb R\ell+\rho P_{j-2}(Y)
                                   \quad(2\le j\le5).
\]

## 2. Actual cloned prefix: two paid measures, and rank-four cyclic row

Choose \(\Pi\) retaining original 1–18, and let \(S\) copy
the earlier physical read \(i\) into original slot 19.
Then \(\bar A=\Pi AS,\ \bar b=bS,\ \bar c=\Pi c\)
is a genuine strict width-eighteen tableau of **ordinary
order eleven**, not claimed to have order twelve.
All rooted reads through grade ten are precisely those
of the original retained rows by induction using their
equal reads at the pair. In particular projection is
injective on each original \(E_j\) through grade ten.
The exact additional weighted row
\[
                  \bar\beta=bAS=bYS=\bar b\,\bar Y
\]
has effective rooted order eleven for \(\int(1-X)P(X)\,dX\);
it is the original genuine output for one outer extension.
The equality \(bAS=bYS\) holds since \(\ell S=0\).
By the original order-eleven weighted floor its support
reaches at least original physical 17; its coordinates
through 18 are unchanged by the copy because \((bA)_{19}=0\).

On the compressed rows the actual first adjoint discrepancy
is \(d=(\rho S)/t_*\). To see all exact reverse payments, take
an original weighted input row \(bY^j\), aggregate it, and
insert at the earlier copy. The inserted row differs from
the original by \(t_*^{j-1}\ell\), by checking the removed
coordinate and the common clock. Its genuine advance changes
by \(t_*^{j-1}\rho\). Hence, in compressed reverse order
with transpose \(N\) and \(y=1-\bar c\),
\[
 \begin{aligned}
 N(\bar b y^j)&=\bar b\,y^{j+1}/(j+1)+dP_j(y)
                                             &&(0\le j\le3),\\
 N(d y^k)&=d L_{k+1}(y) &&(0\le k\le2),
 \end{aligned}
\]
where \(P_0=1,\ \deg P_j\le j-1\) for \(j\ge1\),
and \(\deg L_{k+1}\le k+1\).
For the second line the replaced input differs by a
multiple of \(\ell\) again, so its advance correction
is a multiple of \(\rho\); the genuine original next
row lies in \(L_{k+3}\). These are actual primitive
identities, with \(dY\mathbf1=0\) transported from
the original \(L_3\), and the exact scalar moments.
The true compressed grade-six annihilator is \(dP_3\)
and consecutive annihilators through grade nine are
\(dP_{3-j}\). They are the original \(L_{5-j}\) with
its literal contrast removed. At least five distinct
\(d\)-active clocks remain: an invariant \(dP_3\)
would pull back to invariant \(W\) under the
clock-commuting row aggregation.

The genuine compressed \(U\) is wholly raw relative to
\(\bar b\). In fact the original invariant \(BU\)
is confined to \(\mathbb R\ell\), the only localized
line in \(W\). For any \(u\in U\) the two duplicate
values agree, so the compressed product \(\bar B\bar u\)
is exactly the aggregation of \(Bu\), which kills
\(\ell\). Also \(\bar B\bar w\in dP_3\) by the same
actual product argument. Thus at a shared clock any
two living compressed peers have different \(w\)-values
(no localized annihilator), and if both are \(d\)-active
they have different \(\bar b/d\). An active raw and
living peer also has different ratios.

At the last compressed coordinate \(s=18\), if
\(\bar\beta_s=0\) then \(d_s=-\bar b_s y_s=0\).
Its literal coordinate axis actually belongs to
\(\bar E_6\). If \(\bar b_s\ne0\), this coordinate
is at unit whereas the original duplicate is not,
so its original copy lift is a wholly unit-supported
marker. The first original seventeen rows lose exactly
one anchored \(E_6\) dimension, since the copy projection
is injective on \(E_6\); modulo restricted \(U\) they
give at least \(6+r\) reveals. This closes it. If
\(\bar b_s=0\), the lifted axis is anchored and has
six zero ordinary moments, hence is original \(F_6\)
at one clock and belongs to \(U\). Its final outgoing
column in the compressed operator is zero; delete it
as an invariant raw direction. The exact codimension
four and all paid data descend. The weighted row then
reaches the literal last position, 17, by its original
support floor. We now have a protected last coordinate
in either case, with a nonunit clock and both
\(\bar b_s,\bar\beta_s\) nonzero.

The six ordinary moment tests just used are valid
even though the cloned tableau has only ordinary
order eleven: \(C^j\) times an actual grade-six
input still agrees on the original clone pair, so
the sums \(\bar b \bar C^j\) on that input are
the actual original \(bC^j\) for \(0\le j\le5\).
Equivalently combine the two exact measures on
\(P_4\) marks, using \(\bar b\bar Y=\bar\beta\).
This identifies the true original model through
grade six, not a shortened-tableau grade-seven model.

## 3. Four-budget paid tail and raw folds

At current protected width \(s\) inspect its last five
physical positions. A true grade-six input there cannot
have a nonzero fourth ordinary tap. This is precisely
the [two-measure path obstruction](../erk12-eighteen-three-zero-f6six-nonaligned-eigen/README.md#2-the-two-scalar-measures-forbid-the-four-edge-top-tap):
a nonzero four-edge path is complete, its last row
is scored by both paid measures, and the two actual
formulas for the first off-diagonal clock coefficient
give
\[
        z_j=4+m-j-y_j a_m,\qquad m=0,1.
\]
They imply \(y_j(a_1-a_0)=1\) simultaneously and
equal first clocks. The diagonal operator would then
give \(z_0=z_1=0\) on the first two equal-clock
adjacencies, whereas the ordinary formula makes
\(z_0-z_1=1\). These word costs are only four from
grade six with the two effective order-eleven rows;
no identity \(\bar b\bar A=\bar\beta\) is needed.

An active distinct five-site tail is impossible.
Use the [raw-safe pivot proof](../erk12-nineteen-six-pure-cyclic-tail/README.md#2-six-distinct-active-tail-clocks-are-impossible-including-raw-rows)
through \(k=3\) with \(d\) in place of \(\ell\).
It needs only its displayed upper degree bounds for
\(P_j,L_{j+1}\), the protected nonunit terminal, and
the genuine \(dY\mathbf1=0\); the tighter
\(\deg P_j\le j-1\) is harmless. If a pivot failed,
all measured reads would have \(d=-\bar b y\),
and the same strict moment contradiction follows.
A starting five-site barycentric column, with
denominator \(d_i\nu'(y_i)\), is actual \(E_6\).
Its true next Newton lines have \(dP_{3-j}\)
annihilators, and the last three nonzero shift
coefficients are the preceding pivots. The first
cannot vanish either: if it did, the four positive
ordinary \(Y\)-moments vanish, so
\(y_i\bar b_i/d_i=-1\) on all five. The sole second
reverse tap would be zero by the scalar equation,
contradicting the affine pivot. These four nonzero
shifts produce the forbidden top tap.

A \(d\)-silent living axis or active same-clock pair
with unequal \(\bar b/d\) belongs to the exact
current \(E_6=\operatorname{Ann}(dP_3)\) and has
nonzero ordinary read. Offunit both would have
nonzero fourth ordinary tap by the true paid
identity, impossible. At unit it gives the desired
nonzero-b marker. Hence in the absence of the
marker, all late living clocks are distinct, and
all late living sites are \(d\)-active.

Apply the same latest-representative raw-fold
argument as in the cyclic-tail proof, now with
the current last **five** positions and separate
\(d\)-pools. Each single-clock part of its raw
kernel lifts to original \(E_6\), has zero origin
and ordinary moments, and therefore lies in \(U\).
Its genuine advance is already grade six. With at
most four successors its separate ordinary pools
are zero; late living clocks are distinct, so the
advance is raw, and the four \(dP_3\) tests clear
the separate \(d\)-pools. Thus this raw kernel is
invariant and the quotient remains strict, with
kernel in old \(U\). The constant and both
effective weighted flags are transported; the
protected last living, nonunit slot remains.
The suffix excludes the origin: there are at least
six distinct numerical nonzero scored clocks by
the ordinary \(X\)-squared hull test, and raw
folds do not delete any scored row. Thus each
new raw lift is truly anchored. When no such raw
kernel remains, distinct active final five would
contradict the previous test unless a unit marker
has already been found.

## 4. Original cut and exact scope

Lift the marker back through the raw projections
and the earlier duplicate; all lifts are clock
equivariant. The duplicate's clock is nonunit,
so it contributes no old terminal read to this
unit marker. Its ordinary b-read remains nonzero.
Its strictly earlier original prefix has \(13-d_0\)
rows where \(d_0\) is the number of raw eliminated
original retained coordinates at or after the cut:
the compressed width started at 18, the current
suffix is five, and original 19 is excluded from
the count. The \(d_0\) kernels supported late
reimburse the corresponding dimensions of \(U\);
this includes the possible initial final-axis
deletion. Any localized early row relation in
the original \(W\) would be the literal duplicate
contrast, impossible since that contrast sees
physical 19. Thus the true effective local reveal
count after anchoring is at least
\(13-d_0-(6-r-d_0)-1=6+r\).
Now apply the original delayed unit-marker proof.

Finally, any remaining nonaligned \((6,7)\) must have
invariant \(L_2\). If \(\ell\) is not an eigenrow
and \(L_2\) is noninvariant, its two first clock
marks fill \(L_2\), and the subsequent noninvariant
rooms \(L_3,L_4,L_5\) force the full cyclic flag
already excluded. If \(\ell\) is an eigenrow and
\(L_2\) noninvariant, the present packet applies.
[EigenTailBudget.lean](EigenTailBudget.lean) checks
the two-measure scalar calibration and rank/debit
arithmetic in stock Lean. The tableau proof is
written.
