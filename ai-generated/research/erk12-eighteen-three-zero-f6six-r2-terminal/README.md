# The last aligned minimum rank-two core with three ghost weights

**Result.** A strict real width-eighteen ERK tableau of ordinary rooted
order at least twelve cannot simultaneously have exactly three zero
output weights, \(f_5=5,\ f_6=6\), the forward one-escape length \(r=2\),
\(\dim(F_5\cap\ker B)=2\), minimum backward rank \(\dim L_5=4\), and an
invariant living pure line whose support contains physical terminal.
This closes the nonliteral terminal alternative in this aligned minimum
chart. The [literal alternative](../erk12-eighteen-three-zero-f6six-r2-literal/README.md)
covers all remaining aligned \(r=2,k=2\) cases, including full backward
rank. The unrestricted stage interval is not improved by this packet.

Grades are rooted sizes minus one. Use actual numerical and zero-model
banks \(E_j,F_j\), actual adjoint-defect rows \(L_j\), \(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(B=\operatorname{diag}(b)\), \(G=\ker B\), and scalar
polynomials \(P_j\) of degree at most \(j\). Write \(J\) for the scalar
primitive from zero; write \(\mathcal E_j=E_6+\cdots+C^{j-6}E_6\).
All spaces refer to the eighteen original physical rows.

## 1. Actual comparison ranks and the two literal raw axes

The [three-zero \(f_6=6\) rank ingress](../erk12-eighteen-three-zero-f6six-pure-core/README.md)
gives \(K=F_5\cap G=F_6\cap G\), invariant of dimension two,
\[
 F_5=U+wP_1,\quad F_6=U+wP_2,\quad \dim U=3,\quad K\subset U .
\]
The [minimum orbit](../erk12-eighteen-two-ghost-f6six-minimum-backward/README.md#1-minimum-rank-fixes-the-backward-orbit)
gives \(bA=bY\), \(c_{18}=1\), \(h=2bYA-bY^2\), \(h_{18}=0\), and
\(L_j=hP_{j-2}\) of ranks \(j-1\), \(2\le j\le5\).
The derivation of these identities uses the minimum true backward ranks,
not the number of ghosts. The forward shifts put \(F_3\subset U\);
either \(f_4=3\) and \(F_4=F_3+CF_3=U\), or \(f_4=4\) and
\(F_4=U+\mathbb Rw\). In particular the living line \(\sigma=BU\)
kills true \(E_7\) by grade \(4+7=11\).
In the branch here \(\sigma_{18}\ne0\); choose a generator \(u\in U\)
at its single numerical clock 1 so that \(\sigma=Bu\).

The actual \(E_6\) has rank 13. Its annihilator \(W\) contains the
independent row \(\sigma\) and \(hP_3\), hence equals their sum.
The full \(W\) cannot be clock invariant: its paid degree-five backward
Hermite gain would be at least three, but the true annihilator ranks
of \(E_6,E_5\) differ by only two. Thus \(h\) uses at least five
different clocks. None of its local reads is lost modulo \(\sigma\):
off clock 1 this is immediate, and at clock 1 check physical terminal
where \(h_{18}=0\ne\sigma_{18}\). Polynomial comparison gives
\[
 \operatorname{Ann}(\mathcal E_{6+j})
       =\mathbb R\sigma+hP_{3-j},\qquad 0\le j\le3 .
\]
At \(j=1\) both terms are genuine annihilators of true \(E_7\), so
\(E_7=\mathcal E_7\) of rank 14. The next comparison ranks are 15 and
16. Since genuine \(L_3=hP_1\) kills actual \(E_8\),
\[
              \mathcal E_8=E_8\cap\ker\sigma
\]
whether or not true \(E_8\) is tight. The only localized row of
\(\operatorname{Ann}(\mathcal E_9)\) is on the line \(\sigma\).

The [one-line three-mask primitive](../erk12-eighteen-two-ghost-f6six-full-backward/README.md#2-tight-band-exits-and-the-remaining-literal-pairs)
excludes \(f_4=3\) at exactly these measured ranks: it uses
\(F_4=F_3+CF_3=U\), its actual localized grade-seven products, and the
one-shift leakage in \(E_7,\mathcal E_8\). None of these hypotheses
requires raw axes. To check its formal-kernel guard, the first clock
relation has nonzero scalar part since the noninvariant \(F_6\) has at
least four effective head labels. This relation and its next shifts
exhaust the formal kernels by the just computed ranks, so there are
at least six effective head labels in \(\mathcal E_9\).
The resulting three uniform masks and two off-mask labels contradict
ordinary quadrature on the square of the at-most-five label hull.
We may therefore use the genuine \(F_4=U+\mathbb Rw\).

If \(h\) has any raw read, its restrictions \(hP_3|_G\) have rank one:
their kernel contains \(K\) of codimension one, while different
active raw clocks give independent reads. Thus \(K=\ker(h|_G)\) in
this case. True grade-eight products give \(h(k_1k_2)=h(ku)=h(kw)=0\)
for \(k,k_1,k_2\in K\). Consequently \(K\) is a pointwise algebra
on its raw support and \(u,w\) can be cleared on its uniform masks
by a \(K\) correction. A finite coordinate subalgebra has disjoint
indicator masks: interpolate the distinct nonzero amplitudes of a
generic member, using polynomials with zero constant term. A mask
with two members would now give their raw localized equality on
\(\mathcal E_9=P_9(c)+U+wP_5\), impossible since its only localized
annihilator is the living line \(\sigma\).
If \(h\) is raw-silent, all three raw axes are in \(E_6\). Every
internal such axis is a true pure by its zero original origin read
and six paid moments, so the third ghost must be physical origin;
\(K\) is then already spanned by the other two literal axes.
Thus in all cases \(K\) consists of exactly two literal axes. Let \(g\)
denote the remaining actual ghost. If \(g\ne1\), then \(h_g\ne0\):
otherwise its anchored literal axis is again in \(F_6\cap G=K\).

## 2. Uniform opposite pair at terminal, even with the third ghost

Clear \(u,w\) on the two pure axes, and gauge \(w_{18}=0\) with the
actual \(u\). The true \(Bw\in\operatorname{Ann}(E_7)\) has zero
terminal coordinate, so \(Bw=hR\) with \(\deg R\le2\).
Similarly \(\sigma A=hS\) with \(\deg S\le3\) because
\(\sigma A\) kills \(E_6\) and is terminal-zero by strictness.
These are full physical row identities. In particular if \(h_g\ne0\),
then \(R(c_g)=0\), but we make no assertion that \(w_g=0\).

On the clock-one fibre after removing the two literal axes, the
comparison reads \(\langle1,u,w\rangle\) and its only localized
annihilator is \(\sigma\). True \(h(u^2)=h(uw)=0\) and \(Bw=hR\)
give
\[
 \sigma(uw)=R(1)h(u^2)=0,\qquad \sigma(w^2)=R(1)h(uw)=0 .
\]
Thus \(uw,w^2\) really belong to \(\mathcal E_8\) and the local read
space is stable under multiplication by \(w\). Its annihilator is
a \(w\)-eigenline; at terminal \(w_{18}=0,\sigma_{18}\ne0\).
So \(w=0\) at every living row with \(u\ne0\).
There are two or three such rows: the paid \(bu=0\) requires two,
and on this support only \(1,u\) are read, with at most one local
annihilator. If two, their \(u\) values are equal by \(bu=bu^2=0\).
If three, their values are pairwise distinct: two amplitude groups
would both have zero weight pool by the same two tests, one a
singleton; a single amplitude is forbidden by the local rank.

In either case \(u_g=0\). Otherwise \(c_g=1\), so \(g\) is internal
and \(h_g\ne0\). The genuine \(h(uw)=0\) forces \(w_g=0\).
For two living supports, \(h(u)=h(u^2)=0\) and \(h_{18}=0\)
force \(u_g=u_{18}\), giving three identical local features and
two independent localized contrasts. For three living supports the
four rows likewise read only \(1,u\), again impossible. It follows
also that \(h\) is zero on the full \(u\) support: in the two-row
case use \(h(u)=0\); in the three-row case the two other distinct
amplitudes and \(h(u)=h(u^2)=0\) give their two literal zero reads.

For three supported living rows, their literal indicator \(\chi\)
kills \(W\), hence is in actual \(E_6\). Its anchored scalar model
is a multiple of \(F_T=XD\), where
\[
       D=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
Indeed the five \(Y P_4\) moments give the fixed \(X(1-X)\) Jacobi
polynomial, and comparisons on the three distinct amplitudes with
\(w=0\) give \(F_T(c)=\chi+k+wQ\), \(k\in K,\ \deg Q\le2\),
with no \(u\) term. The true square \(w^2\in\mathcal E_8\) has
the exterior form \(w^2=H+wT,\ \deg T\le4\). Use the two fixed
comparison aliases from \((C-I)\chi=0\) to reduce its scalar part
to degree six; its origin read and three supported \(u\) reads
give \(H(0)=H(1)=0\) and remove the \(u\) term. The four paid
ordinary moments give \(H\in\mathbb R X(1-X)D_4\), with the
adjacent fixed Jacobi \(D_4\).

There are thirteen **actual** exterior features, including \(g\):
exclude only the two literal axes and the three supported lives.
They are distinct, with at most two at any clock, by the localized
annihilator of \(\mathcal E_9\). If \(Q=0\), the six roots of \(F_T\)
give at most twelve features. Otherwise for \(H\ne0\) the degree
twelve eliminant \(F_T^2-F_T QT-HQ^2\) is nonzero: an identity
would make \(F_T/Q\) a degree-at-least-four divisor of \(H\),
contrary to the fixed adjacent coprimeness and endpoint values.
A common root pays two multiplicities for its at most two amplitudes.
Thus this eliminant also cannot fit thirteen features.
For \(H=0\), every nonzero head value is \(T(c)\), and the actual
\(bwP_7\) moments give at least nine **living** head labels (there
is at most one nonzero feature per clock). Hence \(F_T=TQ\)
polynomially. Apply the
[omitted-factor primitive](../erk12-eighteen-six-pure-surplus/README.md#2-low-degree-multipliers-and-a-one-primitive-fixed-factor-gate)
to the true grade-five contrast \(M(T-w)\), where \(M=X\) if
\(T(0)\ne0\), otherwise \(M=1\). Clear both raw axes and the
first of the three supported rows with \(u\). A first remaining
exterior mismatch (possibly \(g\)) has \(w=0\), hence all pure
reads through six zero, and contradicts the nonzero primitive
at its omitted root. If the first remaining mismatch is the
second supported row, the two strict zero advances at their
distinct \(u\) amplitudes force the primitive at 1 zero, also
forbidden. Here \(T(1)\ne0\), so the second supported mismatch
is genuine unless a prior exterior one already occurs.

Thus exactly two living rows form the uniform mask
\(s=e_p+e_{18}\), with opposite nonzero weights and clock 1.
Keep them both in the tableau. On the fourteen exterior rows
\(\Omega\) there are thirteen living rows and the genuine raw \(g\).
Both raw masks, the earlier pair member \(p\), and terminal
remain actual donors where appropriate.

## 3. The degree-fourteen comparison with a genuine exterior ghost

Choose \(u=s\). As in the
[two-zero exterior comparison](../erk12-eighteen-two-ghost-f6six-minimum-terminal-pair/README.md),
the first scalar relation and the square give on \(\Omega\)
\[
 F= wQ,\qquad w^2=H+wT,\qquad F=XP_*,
 \quad P_*=J_5\ \text{or}\ J_6+\tau J_5 .
\]
Here \(J_j\) denotes monic orthogonal polynomials for \(X\,dX\);
\(\deg Q\le3,\deg T\le4,\deg H\le8\), and \(H(0)=0\).
All fourteen actual exterior features are distinct, at most two
per clock, by the unique localized row \(\sigma\). The comparison
has the same square room since \(w=0\) on the pair and
\(w^2\in E_8\cap\ker\sigma\). If \(\deg F=7\), the two actual
comparison aliases \(F,XF\) reduce \(\deg H\) to at most six.

If \(Q\ne0\) and \(E=F^2-FQT-HQ^2\) is identically zero,
the [exact polynomial-pencil replay and proof](../erk12-eighteen-two-ghost-f6six-minimum-terminal-pair/README.md#2-identically-zero-case-actual-first-columns-and-the-pencil)
transfer as follows. They use the same fourteen features and three
clearable masks, give \(W_*=F/Q\) polynomial, \(\deg Q=3\), and
three mismatch clocks of the actual \(W_*-w\). Each mismatch is a
single physical exterior row isolated by a degree-two clock mark
as an actual \(E_6\) axis. Thus \(h\) vanishes there. At living
mismatches \(Bw=hR\) gives \(w=0\). If \(g\) is a mismatch,
\(h_g=0\) forces \(g=1\), where \(w_1=0\) by the original
anchor. So every mismatch has the same true grade-six zero pure
reads as in the cited proof. Its two omitted primitive tests,
including the actual grade-seven leakage when \(W_*(0)\ne0\),
use no further weight premise; the checked fixed and pencil
moments exclude this branch.

If \(Q\ne0\) and \(E\ne0\), the identical saturation at fourteen
features gives degree fourteen with all occupied simple roots
and doubled common roots, and the same nonzero Jacobian
\(\Delta\) and exterior residue row \(1/\Delta\). The latter kills
all comparison columns, including the three masks. It is therefore
a nonzero multiple of \(h\) on all fourteen exterior rows, since
the comparison annihilator is \(\mathbb R\sigma+\mathbb R h\).
In particular \(h_g\ne0\), and \(R(c_g)=0\), without division
by \(b_g\). There are at most two dormant features \(w=0\),
including physical origin: every such clock is a root of the
nonzero polynomial \(R\), even if the dormant feature is \(g\).
There is at most one dormant feature per clock.

If \(Q=0\), all fourteen features occupy seven distinct roots of
the degree-seven \(F\), exactly twice each. The paid \(hP_9\)
moments make each \(h\) pool zero. In the zero-clock pair the
feature at physical origin has \(w_1=0\). If the other feature
were living, its nonzero \(w\) and \(Bw=hR\) would give
\(R(0)\ne0\), \(h_1=0\) and then \(h=0\) on its peer, impossible.
So that peer is the internal \(g\), with \(w_g\ne0\), \(h_g\ne0\).
The genuine \(hC^i\), \(0\le i\le3\), paired against actual
\(wC^j\in E_6,\ 0\le j\le2\), give the six moments \(hwP_5=0\).
Their seven pools form a barycentric line, nonzero by the zero
pair. Thus every pool is nonzero. Since every \(h\) pool was
zero, \(h\) is individually nonzero on both features at each
clock. At each nonzero clock both features are living and
\(R\ne0\) (otherwise both \(w\) vanish), so they are both active
heads. In particular there is **no** exterior dormant beyond
origin in this \(Q=0\) case. We have \(h\ne0\) everywhere
on \(\Omega\) in either residual case.

## 4. Actual suffix and fixed forward closure

The first part of the
[early three-source argument](../erk12-eighteen-two-ghost-f6six-minimum-terminal-pair/README.md#4-the-literal-masks-are-at-23-and-either-4-or-5)
now transfers in both cases. Its actual numerical principal
matrix retains **all** fourteen exterior rows, including \(g\).
Its dormant positivity test is the genuine scalar
\(X\prod(X-a)^2\) at a first nonorigin dormant with at most two
previous nonzero exterior labels. Its first repeat test is
the true primitive of \(X(X-a)\) at two unequal amplitudes.
Both use physical strictness and a true \(U\) correction, not a
living-only stage profile. Hence a mask source with nonzero affine
exterior flux has at most one earlier exterior head and no earlier
nonorigin dormant; its position is at most five. A latest source
past five with zero flux is an unused literal ghost column, or
an unused earlier pair column. The former deletes at full order;
the latter can move to immediately before terminal and violates
the genuine weighted order-eleven floor for \(bA=bY\) (both final
weights would then be zero). All three sources are therefore
in physical \(2,\ldots,5\). In particular the physical 13–17
block consists of five \(h\)-active exterior rows. No source
count assumed \(g\) living, or that \(g\) has a fresh clock.

Apply the [unnormalized physical \(h\)-tail](../erk12-eighteen-paid-h-tail/README.md)
to this block. Its genuine scalar adjoint identities hold on
all coordinates and it divides only by \(h\). The Newton input
is indeed in \(E_6\): in addition to \(hP_3\) it kills \(\sigma\)
by its physical suffix support. The optional terminal component
is killed by \(A,bA\), and the same original grade-six paid
penultimate budget applies. Thus there is a repeated exterior
clock \(\gamma\) in physical 13–17. It is not zero: one zero
feature is always physical origin and there are at most two.
For \(E\ne0\) the repeat gives \(F(\gamma)=Q(\gamma)=0\);
for \(Q=0\) it gives \(F(\gamma)=0\) with the denominator zero
identically. Clear the three actual masks in the genuine grade-six
test with scalar \(F/(X-\gamma)=XP_*/(X-\gamma)\) and head
\(-Q/(X-\gamma)\). It is supported only on the two actual exterior
peers. Put \(p_*=P_* /(X-\gamma)\). The fixed five moments give
\(\int Xp_*^2=p_*(\gamma)\int Xp_*\ne0\).
Hence its paid \(bA^k\) read is
\((1-\gamma)^k\int Xp_*/k!\) for \(0\le k\le5\).
The same penultimate budget excludes \(\gamma\ne1\).
Therefore there are exactly two exterior clock-one rows, both
in physical 13–17, and necessarily \(F=X(X-1)D\) up to scale.
If \(Q\ne0\), write \(Q=(X-1)q\); then \(\deg q\le2\) and
\(XD=wq\) outside the two late endpoint peers.

There are at least eight nonorigin exterior rows before physical
13: remove the three mask sources and original origin from the
first twelve. No exterior endpoint is in these initial cuts.
For \(q\ne0\) use the
[fixed nonzero-numerator central comparison](../erk12-eighteen-two-ghost-f6six-aligned-r2-forward-quotient/README.md#2-nonzero-q-the-fixed-central-rule-with-an-arbitrary-core)
on the actual exterior predecessor reads, clearing the three
true masks. Interior common roots of \(D,q\) have two distinct
features, and either common amplitude may a priori be zero.
If their first peer in a tested cut had \(w=0\), use the true
grade-five localized test \(XD/(X-\gamma)-wq/(X-\gamma)\).
It clears every actual predecessor (the two exterior clock-one
peers are later), whereas its nonzero fixed primitive at
\(\gamma\) cannot be cancelled by a pure read there.
Thus the first amplitude in a tested common opening is nonzero,
even if its second peer is dormant. The saturated Jacobian
gives the other nonzero tie coefficient:
\((XD)'(\gamma)-wq'(\gamma)=(F'-wQ')(\gamma)/(\gamma-1)\).
The second peer records a genuine completion by unequal \(w\).
If \(q(0)=0\), the extra zero feature simply gives the normal
numerator zero at 0 using the anchored numerator for
\(q=X\widetilde q\); no assumption \(q(0)\ne0\) is made.
An ordinary fixed dormant model root uses the same missing-support
cut in the cited rule. Every early exterior row apart from origin
is an effective local reveal (ordinary singleton, first or second
unequal common read, or the actual zero head). Thus the first six
tested slots exist, and the fixed degree-six comparison excludes
\(q\ne0\). A future common opening is allowed to be dormant; the
argument only needs the stated nonzero tie when it actually enters
a tested cut.

For \(Q=0\) there are five fixed interior model pairs, the origin
plus \(g\) pair, and the two late endpoint peers. Before physical
13 the only nonmodel head mark is at 0. At each interior pair
both amplitudes are nonzero and different, so the first reveal
ties \(f\) to the head with nonzero multiplier and the second
completes. A never-opened model axis precludes any earlier
completion by its nonzero fixed integral: take its anchored
degree-five scalar cardinal with zero head, clear the three
actual masks, and both zero outputs at the completed model
root would force that integral zero. Hence all five openings
precede any completion in the tested prefix. Eight available
reveals ensure all five openings occur there.
The [fixed zero-numerator rules](../erk12-eighteen-two-ghost-f6six-aligned-r2-forward-quotient/README.md#3-zero-q-five-actual-openings-and-head-only-marks)
rule out a zero mark before the fifth opening (the same single
early-mark cuts), and force the first later mark to be 0 or 1,
not a completion at an interior model root. The latter mark
1 is absent in this prefix. At 0 the full-support profiles
are \(z\propto X^j,\ 1\le j\le4\), and the next input \(p=Xz\)
has \(\mathcal Jp/p=X/(j+2)\) on the fixed model grid. The
next distinct event is therefore impossible by the same zero-mark
test. At least two events after the openings were available
in this prefix, contradiction. Neither the exterior ghost nor
either endpoint exterior row was merged in this calculation.

This finishes the stated three-zero minimum rank-two branch.
The real steps are the positive scalar hull, fixed primitive
and Jacobi tests, and the real norm in the repeated-clock suffix
test. The portable module checks the physical and multiplicity
budgets. The earlier exact polynomial and fixed-grid replays
are reused unchanged; the complete tableau argument here
is written rather than a new native Lean theorem.
