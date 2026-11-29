# Exactly three zero weights: the remaining cubic-rank chart is impossible

Consider a strict real fourteen-stage rooted order-ten tableau with
exactly three zero ordinary output weights and actual \(f_4=3\).
There is no such tableau. This uses the real (indeed ordered-field)
mixed-square exit in several branches; the finite arithmetic
certificate below uses characteristic zero.
Together with the [balanced](../erk10-three-zero-quartic-balanced/README.md)
and [unbalanced](../erk10-three-zero-quartic-unbalanced/README.md)
quartic rank-four exits, this covers exactly three zero weights. The
proof is not an end-to-end native Lean theorem.

## 1. Actual original flags, and normalization without losing a stage

Use the [equality ledger](../ERK10-FOURTEEN-STAGE-EQUALITY.md),
\(B=\operatorname{diag}(b)\), \(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(h=2bYA-bY^2\), and \(d=Ac-c^2/2\).
By the [visible-quadratic exit](../erk10-global-real-cubic-invisibility/README.md),
\(Bd=0\). The [three-zero reductions](../erk10-all-ghosts-dirty-one-clock/README.md#what-this-leaves-at-exactly-three-zero-weights)
allow us, for existence, to assume one numerical dirty clock and
uniform nonzero amplitude. There are one or two physical dirty rows,
including 2. Write \(s=d/d_2\) for their genuine indicator and \(r=As\).
The actual low ranks and the original
[uniform head](../erk10-global-real-cubic-invisibility/README.md#the-single-clock-and-the-genuine-original-head)
give
\[
 \begin{split}
 F_3&=\langle s,r\rangle,\quad F_4=\langle s,r,Cr\rangle,\qquad
 F_5=\langle s,r,Cr,C^2r,Z\rangle,\quad Z=A(C-t)r,\\
 t&=c_3\ne0,\quad p=c_4=c_5=2t,\quad r_4=-4r_3\ne0,\quad
 r_5\ne r_4,\quad Z_4=0,\quad Z_5\ne0 .
 \end{split}
\]
The head uses physical 3 and 4 being clean, not scored. These are
unabridged physical spaces. The [quartic ghost-kernel bound](../erk10-three-zero-quartic-kernel/README.md)
rules out \(BF_4=0\) at \(f_4=3\). The rank bounds give
\(\dim BF_4\le2\), \(\dim BF_3\le1\); since
\(F_4=F_3+CF_3\), necessarily \(BF_3\ne0\).
If \(\dim BF_4=1\), then \(BF_3=BF_4\) is a clock eigenline,
so is the wholly live singleton \(Kh\). The
[seven-regular-site visible-cubic argument](../erk10-global-real-cubic-invisibility/README.md#exactly-two-actual-carriers-and-at-most-eight-regular-scored-sites-to-inspect)
uses only this rank-one ingress and \(f_4=3\), not visibility of the
quadratic defect. It excludes this case at three zeros.

Thus \(BF_4\) is a plane, and \(Br\) is a nonzero row of \(V_2\)
with at least three different active live marks: otherwise the
[V2 spectral rigidity](../erk10-full-row-clock-rigidity/README.md)
would make \(Br,CBr\) dependent. The true ghost restriction of
\(V_3\) has rank exactly one, because its wholly live part contains
\(BF_4\) and the [fully-live cap](../erk10-invariant-confluent-linear-cap/README.md#further-spectral-restriction-in-the-fully-live-dual-case)
would give \(\dim BF_4\le1\) if this restriction were zero.
If \(h\) is multiclock, \(V_3=h\mathcal P_2(c)\) and therefore
its nonzero ghost reads occur at exactly one clock \(\lambda\).
In this case rescale a nonzero constant to write
\(Br=\kappa(C-\lambda)h\), \(\kappa\ne0\);
this follows from \(Br\in V_2=h\mathcal P_1\) being truly
ghost-zero. If \(h\) is singleton, it must itself see a ghost:
otherwise \(h,Br,CBr\) would be three independent wholly live
rows of \(V_3\); their independence follows because \(Br\) is
not an eigenrow, and the only eigenline is \(Kh\).
Thus \(V_2=\langle h,Br\rangle\) and \(V_3=\langle h,Br,CBr\rangle\).
In either case the ghost restriction equals the span of the
nonzero \(h|_G\), supported at the one ghost mark \(\lambda\).

Every dirty stage has \(h_i=0\): the actual row \(h\circ d\)
kills \(E_5\) by the product budget, and if nonzero would be
a ghost-only eigenrow, impossible (\(h_{13}\ne0\) on a live).
Hence all of \(V_3\) vanish at every dirty stage. If two stages
are dirty, their individual internal axes lie in numerical \(E_5\),
hence are genuinely pure \(F_5\) by the anchored moment Gram.
Therefore \(F_5=\langle e_2,e_j\rangle+r\mathcal P_2\).
If \(j>5\), then **even without a score** at 4 or 5, this
would give \(Z_4=r_4Q_2(p)=0\), \(Z_5=r_5Q_2(p)=0\).
Thus \(j=5\), and physical 2, 4, 5 have the same clock.
The [genuine rooted 2/4/5 shear](../erk10-two-dirty-fifth-transfer/README.md#genuine-root-preserving-transformation-including-the-grade-four-square)
changes row 5 of the lower change of basis to
\((Sx)_5=x_4+x_5-x_2\). Its grade-\(2+2\) pure-indicator square
intertwines because both old and new dirty indicators square to
themselves; the cross terms and other products through grade four
intertwine by same-clock polynomial reproduction.
All higher discrepancies are supported on \(e_5\in F_5\)
and paid by the rooted induction. This gives a genuine new
strict order-ten tableau with the same weights, \(f_4=3\),
\(\dim BF_4=2\) and only physical 2 dirty
(\(h\) unchanged because \(h_5=0\)). No claim is made that the
original same-clock pair already had a zero defect at 5.
Henceforth \(s=e_2\) and \(r=Ae_2\).

## 2. The exact eight active plus two dormant census

For the following census assume that the physical origin is live,
or that it is the **only** active ghost at its mark and is seen by
the genuine \(V_3\). The separate zero-weight-origin cases are in
§5 and §6. Then the two-dimensional plane
\[
                      K=\{x\in G:h x=0\}
\]
has zero physical origin read and is clock-invariant, since all
nonzero ghost coefficients are on the same numerical label.
Every vector in \(K\) belongs to \(E_5=\operatorname{Ann}(V_3)\);
the true zero origin read and five zero ordinary moments make it
pure \(F_5\) by the anchored moment Gram.

With a wholly internal \(K\), the three independent live
\(r\mathcal P_2\) profiles show
\[
 F_5=K+r\mathcal P_2(c),\qquad b_{14}=1/30,\qquad
 H(c)=T(c)r\pmod{K+\mathbb K e_{14}},\quad\deg T\le2.
\]
In the last expression \(K+\mathbb K e_{14}\) means the ghost kernel
plus the one-dimensional coefficient-field span of the
distinguished terminal axis. The numerical zero advance of
the terminal indicator makes \(JH(c)\) genuinely pure \(F_6\),
nonzero at 14. Since the clock-invariant plane \(K\) is joined
by \(r\mathcal P_2\), if adding \(C^3r\) did not grow this
space then \(F_5\) would be clock-invariant, contrary to the
actual outgoing gain against \(f_6=7\). Hence
\[
                 F_6=K+r\mathcal P_3(c)+\langle JH(c)\rangle.
\]
The actual \(r^2\) costs six, is terminal zero, and so gives
\(r^2=rR(c)\) modulo \(K\), for a polynomial \(R\) of degree
at most three. Hence every nonzero **live** \(r\) equals
\(R(c)\). If the pools of \(br\) were zero, this uniformity
would cancel the ordinary active mass at each active label.
At least three labels would require two nonzero live sites
each, leaving at most five ordinary support slots, contrary
to the paid anchored six-label bound. Thus the seven zero
moments of \(br\) require at least eight distinct effective
active labels. At those labels \(H=TR\), hence
polynomially. Thus \(T\) is quadratic, \(R\) cubic, and their
distinct simple roots partition the roots of \(H\).
There are exactly eight active live singletons, two
nonterminal live dormants (one at each root of \(T\)), and
the true terminal. Indeed the \(R\)-weighted rule on the
genuine live dormants pays precision through six:
subtract the true zero \(br\) moments. Use its degree-five
Lobatto cardinal at each of the two \(T\) roots, with nonzero
weight and nonzero \(R\), to force both dormants. These ten
nonterminal live sites exhaust the budget.

## 3. Multiclock in the exact census

There are eight distinct active live \(r\)-marks outside
\(\lambda\), each a singleton of true nonzero \(h\); all
remaining active \(h\) coordinates have the one mark
\(\lambda\). Thus there are nine active \(h\) labels, with
all nine true pools nonzero by the eight zero moments.
On their hull, the five genuine moments of \(hr\)
(grade \(3+j\le7\)) give a pooled mean of degree at most
three. That mean equals \(R\) on the eight active
non-\(\lambda\) singleton labels, so equals \(R\) also at
\(\lambda\). Also the actual equation
\(r^2-rR(c)\in K\) gives the \(hr^2\) pool at \(\lambda\)
equal to the \(hr\) pool times \(R(\lambda)\).
Use the true normalized masked bank dropping silent ghosts
and keeping the latest active ghost representative at
\(\lambda\), as in the [rank-four reverse counting lemma](../erk10-three-zero-quartic-unbalanced/README.md#1-two-exact-linear-representatives).
It has eleven effective nonterminal slots and cannot have
four active distinct sites immediately after 14.

If there are **two active ghosts**, one of physical 4 and 5
must be a ghost: if both were live, \(Z=rQ_2\) there with
\(r_4\ne0\), forcing \(Z_5=0\). Thus the ghost clock is
\(\lambda=p\ne0\); both 4 and 5 must be ghosts, since any
live at that clock has \(r=0\), whereas old 4 reads \(r_4\ne0\)
and an old live 5 must have \(r_5\ne0\) by \(Z_5\ne0\).
If no true live \(h\) at \(p\) were nonzero, the first and
second pooled means would give
\[
 (h_4+h_5)(h_4r_4^2+h_5r_5^2)-(h_4r_4+h_5r_5)^2
                 =h_4h_5(r_4-r_5)^2=0,
\]
impossible. So one live dormant at \(p\) is also \(h\)-active.
The other dormant is the live physical origin (its clock
zero differs from \(p\)); it is \(h\)-silent. Therefore the
late loss has to be the mixed repeat at \(p\), but its
retained ghost representative is physical 5, not in the
last four effective slots. This contradicts the reverse gate.

If there is just **one active ghost** \(g\), the other two
ghosts are the actual axes \(e_2,e_k\) in \(K\). At \(\lambda\),
\(h_g r_g=\omega_\lambda R(\lambda)\) and
\(r_g^2=r_gR(\lambda)\). The nonzero \(\omega_\lambda\)
required above implies \(r_g=R(\lambda)\), whether or not
\(R(\lambda)=0\). If a live dormant has this clock, its
\(R(\lambda)\ne0\), so the same equation gives
\(\omega_\lambda=h_g\); the dormant is \(h\)-silent in
this case too. Thus all nine active slots are distinct and
both live dormants are \(h\)-silent. The first reverse
dormant \(b\) must be fourth, by the genuine
[fourth-dormant recurrence](../erk10-single-dirty-balanced-four-marks/README.md#exact-five-slot-late-window)
(and absence of enough distinct donors before fourth).
Its nonzero reflected clock equals the third active
predecessor's. Call the earlier physical dormant clock
\(a\). The first seven effective old slots consist of
six distinct active labels, different from \(b\), and the
earlier dormant. The active peer of \(b\) is strictly later
in old order.

If the earlier dormant \(a\ne0\), take
\[
 U=(C-a)(R(c)-r)
\]
corrected at **both** internal ghosts \(2,k\) using their real
axes in \(F_5\). If \(g\) is the ghost origin its \(r_g=R(0)=0\)
already clears it; \(k\) is then internal. This is a grade-five
input of model \(P=(X-a)R\), not asserted to have grade four.
At the active ghost \(g\) it is already zero, and on live old
rows it can survive only at later dormant \(b\). Its strict
advance is zero at both dormants despite any active peer.
The only \(F_6\) error on both dormants is a common multiple
of \(JH\); hence
\[
 JP(a)JH(b)-JP(b)JH(a)=0 .
\]
Both \(a,b\) are nonzero interior roots of \(L_4\): a noninitial
real live dormant at clock zero would either be the original
live origin (thus first), or agree there with the actual active
ghost origin (same zero \(r\) read and no \(K\) read), forbidden
by multiclock rigidity. The
[two-dormant cardinal determinant](../erk10-two-zero-single-dirty-zero-origin-profile/README.md#two-interior-marks-exclude-r0)
is nonzero at every one of those 12 ordered pairs. Its
calculation needs only \(P=(X-a)R\) and the two true
sixth-grade reads; the role of the extra active ghost was
discharged above.

If \(a=0\), the origin is actually live: a sole active ghost
origin would have \(r_g=R(0)=0\), contrary to a complementary
root \(T(0)=0\). Thus the physical origin is the first
\(h\)-silent live dormant. The actual repeat 4/5 cannot
survive the effective reverse compression: both members
together would be an independent early loss, although
origin and the late dormant already consume both losses.
Therefore the discarded \(h\)-silent ghost \(k\) is old 4
or 5. All physical 6 through 13 are retained: in particular
actual 6 and 7 have distinct active marks outside the late
dormant, which is physical 10. The exact
[two-zero late cubic square](../erk10-two-zero-masked-unbalanced/README.md#the-actual-late-cubic-square)
from the fourth dormant is zero on old 9 through 14,
with grade-four model \((1-X)^2(X-b)^2\) up to nonzero
scaling, modulo the actual \(h\mathcal P_2\) row.
The original double cubic commutator and positive mixed
seam of that same theorem apply unmodified: the true
primal still retains \(k\), and only \(e_2\) is cleared.
Both omitted ghosts have true \(b=h=0\), so the original
grade-nine pairing is exact without either ghost. This
contradicts the strict ordered positivity.

## 4. Singleton in the exact census

If there is just one active ghost \(g\), the support of
\(h\) has size at most three: at most one active and one
dormant true live at its clock, plus \(g\).
The paid moments \(h1=hr=hr^2=0\) force all its nonzero
reads to share one actual \(r\)-value: otherwise a
Vandermonde at the at most three values forces a
singleton group's coefficient to be zero.
In particular \(g\) and physical 13 match on \(E_4\)
(they share \(c,r\) and both are clean for \(s\)).
The [actual matched-stage revival](../ERK10-REVIVING-MATCHED-ZERO-WEIGHT-STAGES.md)
gives an order-ten tableau with just two zeros, still hiding
its quadratic defect, excluded by the
[two-zero theorem](../erk10-two-invisible-complete/README.md).

If both ghosts are active then, as before, at least one of
physical 4 and 5 is ghost, so the singleton clock is
\(p=c_{13}\ne0\). Again, if only one live \(h\) coefficient
is nonzero the same at-most-three support argument gives
an exact revival. Otherwise the two live coefficients at
\(p\) are both nonzero, one actual active and one actual
dormant. Hence \(p\) is a root of \(T\); the other root
is zero because the true live physical origin is itself
the other dormant. Thus the only two live dormants have
literal indices origin and one physical \(p\)-row.

Consider the [singleton projective bank](../erk10-singleton-projective-head/README.md)
after peeling physical 14,13. In the entire physical
prefix 12 down through 6 there is at most **one** site at
\(p\): if both old 4 and 5 are ghosts, only the other live
\(p\)-row can occur in this prefix; if just one is ghost,
the other is that live \(p\)-row and only the other ghost
can occur there. Every site off \(p\) in this prefix is
a true active live and has its original ordinary mask 1.
These sites have distinct clocks, and at most one has
reflected clock zero. Thus there are at least five
different nonzero ordinary labels in the prefix. The
projective change modifies ordinary mask readings only
at \(p\). A retained moving mask before the third
different ordinary is impossible: the exact masked
minors require its nonzero label to equal the second
ordinary label (and a mask earlier than that has all
tested values zero). The only possible nonzero marked
mask in the prefix is the sole site at \(p\), with no
earlier site of that label. An actual reflected-zero
moving mask is also excluded by the same minors.
There is no repeated nonzero ordinary before the third
ordinary in this prefix. That third distinct ordinary
violates the genuine projective augmented determinant.
No output weights or rooted profiles were changed by
this reverse linear test.

## 5. Ghost origin not safely in the pure kernel

If the physical origin is a ghost unseen by \(V_3\),
then \(h\) has just one active ghost, the internal clean
\(g\), and old 2 is the sole dirty stage.
The actual origin indicator has model \(-G_5\) by its
five zero moments and unit origin read. Thus
\[
 F_5=\langle e_2,r\mathcal P_2,e_1+G_5(c)\rangle,
\]
as the fifth generator has nonzero terminal read.
On physical rows 3 through 13, the local \(E_5\) readings
at any one numerical label lie in the span of \(1,r\).
For singleton \(h\) there is at most one independent
row of \(V_3\) on any such fibre, so at most three
physical rows at the h-clock. The actual \(h\)-moments
of \(1,r,r^2\) again force a common \(r\)-value, hence a
matched-stage revival with true live 13, reducing to two
zeros.

For multiclock \(h\), its pools are not all zero. Indeed
the \(k\ge3\) live active \(r\)-marks off \(\lambda\)
would require two live entries each if balanced.
For \(k\le4\) the four true \(br^2\) moments separate
the labels; a two-site group with both \(br\) and
\(br^2\) mass zero has equal \(r\) and opposite ordinary
weights. Each effective label therefore costs a spare
slot beyond the \(2k\) assignments, leaving at most five
ordinary labels including terminal. For \(k=5\) all ten
nonterminal lives would be used off \(\lambda\), leaving
the sole nonzero ghost read unbalanced at \(\lambda\).
Now the entire [eleven-site true masked mixed-square proof](../erk10-two-zero-masked-unbalanced/README.md)
applies on physical 3 through 13, plus distinguished
terminal 14. Both deleted from this **linear reverse**
bank, origin and 2, have \(b=h=0\), so all six input
and paid dual output values vanish there. Physical 4/5
are the early repeated mark, last four the independent
late loss, forcing nine active labels and actual distinct
old 6/7. In the late-dormant clock-1 guard, the genuine
old \(F_5=e_2+r\mathcal P_2+KZ\) is used: a pure vector
vanishing at actual 4 and 5 has zero \(Z\) coefficient
and hence terminal zero, even though the full \(F_5\)
has a nonzero-terminal generator in this chart.
For the primal commutator keep the entire original
tableau, including origin; only the true \(e_2\) is
used to clear its cubic input. In the disjoint pairing
the omitted coordinates have actual \(b=h=0\), so no
unpaid term is introduced. The cited ordered positive
integral contradiction excludes this subcase.

## 6. Seen zero-weight origin with a second active ghost at zero

Let \(g\) denote the other genuinely active ghost and
\(\lambda=c_1=c_g=0\); physical 2 is the sole dirty stage.
The numerical vector \(k=h_g e_1-h_1 e_g\in E_5\) has model
\(-h_g G_5\), where
\[
 G_5=252X^5-630X^4+560X^3-210X^2+30X-1 .
\]
Indeed its origin read is \(h_g\) and all five clock
moments are zero. Consequently
\[
        F_5=\langle e_2,r\mathcal P_2,k+h_gG_5(c)\rangle
\]
by the nonzero terminal read of the last generator.
All actual true live old rows have local \(E_5\)
evaluations in \(\langle1,r\rangle\) at each clock.
There the actual terminal relation gives
\[
       D(c)=T(c)r,\qquad D=H+\alpha G_5,\quad \deg T\le2,
\]
after dividing by its genuine nonzero \(30b_{14}\).
The polynomial \(D\) cannot vanish identically.
Physical 4 and 5 are both live at nonzero \(p=2t\),
and differ in \(r\).

### Multiclock leading row

Drop only old 2 in the genuine masked reverse, and identify
the two identical normalized ghost donor reads at numerical
zero by keeping the later physical representative \(g\).
This is the exact linear compression of §3, not deletion of
a rooted stage. It preserves strictness; the tested beginning
after the terminal corresponds to physical 13 down to 3,
and in particular the retained 4/5 double is actual.
If \(h\) is not balanced, there are exactly nine active
marks in those eleven old effective slots because the early
4/5 repeat and the final four reverse gate each cost a loss.
The [eleven-slot exact mixed seam](../erk10-two-zero-masked-unbalanced/README.md)
applies there: genuine 6/7 different, late square zero on
old 9 through 14. The uniform head and the original
\(F_5=e_2+r\mathcal P_2+K_0 Z\) (coefficient field \(K_0\))
are unchanged. Its genuine reflected-zero dormant guard
still uses the literal reads at 4 and 5, not global
terminal point exactness. The local reverse calibration
applies to the original bank because the omitted original
origin is last in reverse, not before any calibrated site.
For the mixed product the missing old 2 has \(b=h=0\);
old 1 has \(b_1=0\) but **nonzero** \(h_1\).
Nevertheless its omitted contribution is zero: the actual
old forward *double advance* is literally zero at the
physical origin by strictness. This also pays removal of
the origin in the model/dual error calculation. No
ordinary weight or unweighted read at old 1 is inferred
from the ghost compression.

If \(h\) is balanced then the active live labels outside
zero number \(k\ge3\). For \(k\le4\) the paid square
moments and ordinary-support count used in §5 already
contradict balance. Thus \(k=5\), all ten ordinary
nonterminal rows in five opposing pairs. Each live pair has
different \(r\) by full-row rigidity, and nonzero ordinary
pool, since five labels plus terminal 1 must account for
six effective scalar supports. In particular none of
these live labels is 1. The true terminal relation then
forces \(T=0\), and \(D\) is the degree-five hull of these
five different live marks, up to scale. The extra zero mark
has two opposite ghost entries, only the later \(g\) retained
in the normalized reverse bank.

The first four retained reverse sites are all active.
They must contain a repeated mark, necessarily a true
live pair as the ghost is unique and at a different clock.
For this pair the two ratios \(y\ell/u\) differ: their
\(h\) coefficients oppose but their pooled ordinary
weight is nonzero. The same
[fourth-repeat recurrence](../erk10-single-dirty-balanced-four-marks/README.md#exact-five-slot-late-window)
puts its two sites at physical 11 and 10, not earlier.
Let \(q\) be the old clock of that pair. The true late
quartic square has model \(V=(1-X)^2(X-q)^2\) and zero
numerical reads on physical 9 through 14.
The positive old-double-cubic seam forces a genuine fresh
6/7 double at \(w\ne0,t,p\): otherwise the old
half-doubled cubic advance is zero through 8 by the
[full original commutator](../erk10-single-invisible-real-ten-exclusion/README.md#1-the-genuine-original-commutator).
If old 6 has clock zero the same zero follows just from
strictness, so 6 cannot be the discarded zero-clock
option. Old 6 cannot repeat \(p\), whose two live seats are
already used at 4 and 5. Nor can it repeat \(t\): normalize
\(t=1\), write \(\theta=c_2/t\ne0\), let \(\delta\)
be the difference between the normalized \(r\) reads at
6 and 3, and let \(a\) be its tap at old 3 and \(d\)
the sum of taps at old 4,5 in the normalized matrix.
The true quadratic/cubic differences give
\(a+2d=-\theta\delta\), \(a+4d=-2\theta\delta/3\),
so \(a=-4\theta\delta/3\), \(d=\theta\delta/6\).
The quartic error coefficient along \(r\) at \(t=1\)
is \(\theta^3-\theta/2\) by the true old-3 read
\(r_3=1/(2\theta)\). But the quartic difference is
\(\theta^3\delta+a+8d=\theta^3\delta\), forcing
\(\delta=0\), contrary to an unequal live pair.
The live pairs are exhaustive, hence \(p,w,q\)
are distinct and \(t=p/2\) is different from all three.

The grade-four old polynomial \((X-w)(X^2(X-p)^2)'\),
cleared at the genuine \(e_2\), vanishes through the actual
early double at 6/7, irrespective of where the zero-clock
ghost \(g\) lies (its polynomial value is zero). Its
literal advance is zero through 8 and has model
\((X-w)U-JU\), \(U=X^2(X-p)^2\).
Pair it with the same right square. The primal advance is
zero at old 1, so once again the omitted normalized
donor contributes zero despite \(h_1\ne0\). The original
grade-nine pairing gives the necessary equation
\[
                       \int_0^1[(w-X)U+JU]V\,dX=0 .
\]

The entire exact scalar elimination is short. Since
\(D(p)=D(p/2)=0\), the nonzero \(p\) satisfies
\[
 A_8(p)=2646p^8-14112p^7+30282p^6-34020p^5+21721p^4
                   -7980p^3+1624p^2-168p+8=0 .
\]
This is \(16[G_5(p)H(p/2)-H(p)G_5(p/2)]/p\).
The two fixed polynomials \(H,G_5\) are coprime;
thus the genuine hull is a nonzero multiple of
\(G_5(p)H(X)-H(p)G_5(X)\). The true \(w,q\) both root
its cubic quotient \(Q_p\) by \((X-p)(2X-p)\).
The [standalone replay](replay.py) constructs the
integral polynomial \(M=12600\int[(w-X)U+JU]V\).
Its resultant with \(Q_p(w)\) eliminating \(w\), then
the resultant with \(Q_p(q)\) eliminating \(q\), has
primitive degree 81 in \(p\), coprime to \(A_8\) over
\(\mathbb Q\). No leading coefficient is set to zero or
divided by at a possible clock; the primitive rescalings
are rational constants, and the cubic quotient identity
is audited modulo \(A_8\). Degrees 8 and 81 are also
preserved at prime 11 with coprime reductions; the
[portable Lean receipt](CubicOriginBalance.lean) checks
the recorded residue polynomial Bézout identity.
This excludes balanced multiclock.

### Singleton leading row

The only h-clock is zero, with both ghost coordinates and live 13
active. At most two true live old rows can lie at that mark:
three would give a live-only eigenrow (the local \(E_5\) rank
on lives is at most two), independent of the true eigenrow
\(h\), which sees the ghosts. Thus the support of \(h\)
has at most four sites.
The exact tests \(h1=hr=hr^2=0\) make every amplitude
group cancel whenever there are at most three different
\(r\)-values. In that case the actual origin's group
contains a later live stage, permitting the genuine
\(E_4\) revival, unless there are two opposing pairs
with the two ghosts in the zero-\(r\) pair. In that
exception \(h_g=-h_1, r_g=0\), and \(k+h_gG_5(c)\)
has identical reads (zero) at the two ghosts. They
also match on \(1,c,e_2,r\); hence their actual
opposition kills \(E_5\), giving a ghost-only
eigenrow independent of \(h\), impossible. We are
left with four physically different \(r\)-amplitudes:
the actual origin and \(g\), and the two true live
old zero-clock stages, one at 13. Both live zero
stages have nonzero \(r\).

If \(br\) pools to zero, each active live label needs
two entries. The square-moment/ordinary-support count
again forces exactly five active live pairs in the
ten nonterminal seats. Each pair is nonuniform, and
the actual trace forces \(T=0\) and \(D=0\) at each
label. One such pair is at zero, so \(\alpha=0\) and
all actual live labels are Lobatto. The
[singleton projective no-doubling consequence](../erk10-singleton-projective-head/README.md#immediate-useful-applications-to-this-lower-chain)
forbids that entire case.

Otherwise the seven paid \(br\) moments need eight
distinct active live labels. The true live zero
pair and the actual 4/5 \(p\)-pair use both available
losses, even if \(r_5=0\) (then it uses a dormant
slot rather than a duplicate active mark). Every
other old true live is active at a singleton with
a clock different from zero and \(p\). In particular
\(D(0)=D(p)=T(0)=T(p)=0\), since the live pairs
at those labels have different \(r\). Hence
\(\alpha=0\), \(T\propto X(X-p)\) and \(p\) is a nonzero
Lobatto root; the singleton reads away from the two
pairs are nonzero. No equality of the four zero-clock
amplitudes or rank of an unweighted reverse tableau
is used.

In the projective bank after peeling 14,13, both remaining
non-origin zero-clock sites (the internal ghost \(g\)
and the earlier true live peer \(i\)) must be among the
first three physical sites 12,11,10. Indeed in that
prefix all off-zero old sites have ordinary base 1,
distinct actual clocks, and nonzero \(r\).
If their reflected clock is zero, the moving direction
of the projective bank there is nonzero, since
\(V_2=\langle h,Br\rangle\) and \(Br\ne0\) there; such a
retained \(y=0\) mask is forbidden by the exact first,
second or third head tests. An internal ghost at
old zero becomes ordinary under the shear (its base
is a nonzero multiple of \(h_g\)). The earlier true
zero-clock live site could instead become base-zero;
then its moving read is still nonzero because
\(r_i\ne r_{13}\) (base-zero means its normalized
\(h/b\) ratio equals that of 13, so the shear subtracts
exactly \(r_{13}\) in the \(Br\) read). Such a moving
mask requires an earlier ordinary at the very same
mark, as follows from the third-head minors; earlier
masks are all-zero. If at most one of the two zero
sites is in the prefix, there is no such same-clock
donor, and any remaining case has three distinct
nonzero ordinary clocks. The exact augmented third
determinant is then nonzero. Thus both extra zero-clock
sites lie there.

Return to the original normalized masked bank rather
than conjugating the old weights. Physical 10 through
13 now consist of precisely three nonorigin zero-clock
carriers and one other reflected mark \(z\).
Let \(r^b=\Delta^{-1}Br,\ell=\Delta^{-1}b,
u=\Delta^{-1}h/2\) for a true invertible diagonal
normalization. At the three carrier reads the columns
\((\ell,u,r^b)\) are independent: the ghost has
\(\ell=r^b=0,u\ne0\), and both true lives have
\(\ell=1\) and different \(r^b=r\).
Take \(P(y)=y(y-1)(y-z)\), a genuine reverse polynomial
input \(P(y)\ell\) zero on physical 10 through 14.
Its literal advance is zero through physical 9 and equals
\((JP)(y)\ell\) plus an actual member of
\(\langle u,r^b,yr^b\rangle\) by the paid third primitive.
At the three carrier reads \(y=1\), independence
forces \(JP(1)=0\), hence \(z=1/2\) and
\(JP=y^2(y-1)^2/4\). This is the required true right
square. Actual 6 and 7 are distinct active lives
(the only early repeat is at 4/5, and both extra zero
sites are now late). The original forward double
cubic and its positive mixed square yield the same
contradiction as above. The complete original flags and
genuine diagonal pairing, including the numeric zero of
the forward response at physical origin, are used.
