# Four zeros at the stable six-pure rank: both aligned purely raw cores

**Result.** Real strict width 18 with ordinary order 12 and exactly
four zero weights is impossible when the stable six-pure chart has
actual alignment \(bA=b(I-C)\), no literal terminal \(e_{18}\in E_6\),
and its entire invariant forward core is supported on zero-weight
rows. This covers \((k,r)=(2,3),(3,2)\) in the
[stable four-zero dispatch](../erk12-eighteen-four-zero-stable-first/README.md).
Together with the aligned mixed-core \(k=2,r=2\) packet, it
exhausts the aligned four-zero chart. The nonaligned \(k=3\) case
is separate; the real unrestricted bound is not improved here.

All grades are rooted sizes minus one. Put \(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(B=\operatorname{diag}(b)\), \(G=\ker B\).
The hypotheses give the actual invariant core
\[
 K=F_5\cap G=F_6\cap G,\quad k=\dim K=5-r,\quad
 F_5=K+wP_{r-1},\qquad F_6=K+wP_r .
\]
Here \(P_j\) means scalar polynomials through degree \(j\); the
expressions are actual marked columns at the displayed grades.
Write \(W=\operatorname{Ann}(E_6)\), of rank five, and
\(h=2bYA-bY^2\). Since \(c_{18}=1\), alignment and strictness
make all true \(L_5\) rows terminal-zero. The nonliteral premise
and the [minimum backward orbit](../erk12-eighteen-two-ghost-f6six-minimum-backward/README.md)
therefore yield
\[
       L_j=hP_{j-2}\ (2\le j\le5),\quad H=hP_3,\quad
       W=H+\mathbb R\rho,\ \rho_{18}\ne0 .
\]
The [lagged rank exit](../erk12-eighteen-invariant-backward-lagged-exit/README.md)
precludes invariant \(H\), so the numerical support of \(h\) has
at least five clock labels. In particular \(H\) has no nonzero
row localized at one clock. Literal \(b_{18}\ne0\) and
\((bA)_{17}\ne0\) are the ordinary and weighted width floors;
alignment implies that original 17 is living with \(Y_{17}\ne0\).
Both literal positions 17 and 18 are kept in everything below.

## 1. Living support without a distinct-clock hypothesis

Let \(N\) count distinct living clocks with at least one nonzero
\(w\)-read. As the living projection of \(F_6\) has rank \(r+1\),
\(N\ge r+1\). The true \(wP_{r-1}\subset F_5\) pays the first
moments \(bwP_{r+5}=0\), and, by distributing marks between two
factors and one remaining scalar mark, \(bw^2 P_{2r-1}=0\).
If \(N\le2r\), Vandermonde would make both pools vanish at each
head label. Then each localized \(Bw\) would be a row of \(W\):
it kills the scalar \(P_6(c)\) by the first pool, the head by the
square pool, and \(K\) by its living support. Any head label
different from one would give a nonzero localized row of
terminal-zero \(H\), impossible. Thus
\[
                     N\ge 2r+1 .
\]
A true grade-six pure with a nonzero living projection therefore
has nonzero reads at at least \(N-r\ge3\) living labels.

The true rows \(\lambda=Bw,C\lambda\) are in \(W\) by
the grade-five product tests. If \(\lambda_{18}=0\), then
\(\lambda=hR\); otherwise \(\lambda(C-I)=hR\), for some
\(R\in P_3\). Either way, off clock one, two \(h\)-active
living peers at one clock have \(w\) proportional to \(h/b\)
with a common coefficient. Their \(w\)-reads are distinct:
a dependence of their actual same-clock \((1,w)\) features
would be localized in terminal-zero \(H\), since \(K\) is raw.
In particular two such peers have different \(b/h\). No
limit on raw clock multiplicities is assumed.

## 2. A strict paid quotient until the actual late marker occurs

Maintain the genuine projections of \(E_j,F_j\) and the true
descended words in \(A,C,b\), including the transported constant
\(\pi\mathbf1\), never a replacement all-ones vector. The known
\(W=H+\mathbb R\rho\) factors and is exactly the projected
\(E_6\) annihilator whenever the kernel of the projection is
contained in \(K\). The original living rows stay unchanged
and in original order. At each current width \(s\), inspect the
last five exterior positions \(s-5,\ldots,s-1\), and terminal
\(s\). Let \(J\) be the subspace of raw columns supported on
those five exterior positions with zero \(h\)-pool at each
clock separately. It is \(C\)-invariant. These suffixes are
strictly after original physical origin: at most \(k\le3\)
coordinates will be removed, and latest representatives never
move before their original indices.

If \(\rho\) does not kill \(J\), choose \(v\in J\) with
\(\rho v\ne0\); its terminal compensation
\(T=v-(\rho v/\rho_s)e_s\) belongs to the true projected \(E_6\).
Its lift by latest representatives is supported no earlier
than the old first representative in this suffix, and its
sole living read is a nonzero multiple of \(e_{18}\). It is
an actual late marker. The raw part may be at other clocks.

Otherwise \(J\) is genuinely pure: its latest-representative
lift lies in original \(E_6\) by the annihilator, has zero
ordinary weight at every coordinate and actual origin read
zero, so the real scalar separation through grade six gives
model zero. Concretely its model is \(Xg,\ \deg g\le5\);
ordinary zero moments through degree five include
\(\int_0^1 Xg^2=0\). Hence the original lift belongs to
\(F_6\cap G=K\), and is already at grade five.
Its actual \(A\)-advance is pure at grade six. In the current
suffix, that advance has at most five potentially nonzero
successor positions, including terminal. Its ordinary
\(bP_5\)-moments therefore kill every living pool separately.
Nonzero living reads could occupy at most two distinct labels,
each requiring at least two actual successor positions.
By §1 they then all vanish. The advance is once more raw in
the same suffix, with all local \(h\)-pools zero because it
is in projected \(K\) and \(K\) is \(C\)-invariant and killed
by \(h\). Thus \(AJ\subset J\).

If \(J\ne0\), quotient by it. Drop each \(h\)-silent raw
coordinate in this suffix; at each active raw clock use the
single \(h\)-pooled coordinate at the physically latest active
member. A section uses only that member, scaled to reproduce
the pooled read, and sets all removed coordinates to zero.
It divides by one nonzero individual read, not by the pool
sum. Since \(J\) is invariant, the quotient operator is
\(\pi A S\), for this section \(S\), and it is strict: every
old contributor to a merged target lies no later than its
representative, while a section input is inserted only at
its own latest representative. No target can use an input
at an equal or later representative. The total projection
intertwines the actual \(A,C,b\); its kernel is still in the
original \(K\) and is killed by \(W\). At subsequent steps use
the composed latest-representative section (all originals in
one merged raw group share their clock).

This is a paid linear quotient, **not** a new ordinary
tableau. The true rooted spaces are merely transported.
The exact word and commutator tests, hence the
[budget-five penultimate and geometric tests](../../lower-bounds/paid-beta/08-ORDER-ELEVEN-THRESHOLD.md#the-penultimate-tap-already-vanishes-at-budget-five),
hold using the descended diagonal clock and strict \(A\),
as in the
[paid raw quotient](../erk12-eighteen-paid-h-tail/README.md#3-what-exactly-passes-to-a-late-same-clock-quotient).
In particular all \(h\)- and ordinary moments used by the
compensated reverse pivot are still the original moments
on \(\pi\mathbf1\). No inverse on a zero ordinary weight
is used. Repetition diminishes the actual raw rank by
at least one and so terminates.

If no raw-compensated marker has been found, the final five
exterior slots have no \(h\)-silent raw and at most one
active raw per clock. A silent living row off clock one
gives, by its terminal-compensated axis in the projected
\(E_6\), nonzero \(bA^4,bA^5\) (true grade-six scalar taps,
computed by \(bY^j/j!\)), contradicting the penultimate
test. A repeated nonendpoint among active rows gives the
same contradiction with the compensated \(h\)-balanced
difference: its \(b/h\) ratios differ, by §1 for two living
rows and by zero against nonzero when one is raw. Two raw
peers are impossible after quotienting. If all five are
active with distinct clocks, the
[compensated Newton argument](../erk12-eighteen-two-ghost-f6six-aligned-r3-minimum-complete/README.md#3-a-late-clock-one-marker-is-forced)
applies with its terminal \(\rho\)-correction and with the
[unnormalized physical pivots](../erk12-eighteen-paid-h-tail/README.md#1-unnormalized-physical-reverse-pivots):
the first exterior is the original live row 17, later ones
may be active raw, and the four actual \(h\)-moments control
the exterior advances. These are exactly the transported
paid data, with \(h_s=Y_s=0\).

The remaining silent or repeated exterior clock is one.
Its compensated axis or \(h\)-balanced pair lifts to a
nonzero actual late \(E_6\) column with nonzero living
projection localized at clock one. By §1 it cannot be
pure. In the earlier raw-compensated case the living
projection was also nonzero, solely at clock one. In both
cases the actual grade-six scalar model is a nonzero
multiple of \(XD\), by the original origin anchor and
five \(Y P_4\) ordinary moments, where
\[
             D=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
Indeed these moments are orthogonality for the positive
weight \(X(1-X)\), selecting the displayed degree-five
factor. Scale \(T\) accordingly:
\[
                XD(c)=T+g+wQ(c),\qquad g\in K,\quad Q\in P_r .
\]
No claim is made that \(AT=0\).

## 3. The original early reveal budget is independent of the quotient

Use the original prefix strictly before the first retained
representative of the current six-slot suffix. The lift
of \(T\) above is zero there. Let \(d\) count original
removed coordinates at or after this cut. Then the original
prefix contains \(12-d\) rows, since precisely six retained
coordinates are outside it. Each of these \(d\) removed
coordinates \(i\) supplies an independent vector
\(e_i-S\pi e_i\) in \(K\) supported at or after the cut:
the section reinserts only a same-clock representative
with original index at least \(i\). Independence follows
by reading the \(d\) distinct removed coordinates. Thus
the rank of the restriction of \(K\) to the early prefix
is at most \(k-d\).

At each early clock the local \(E_6\) image is the span of
its constant, \(w\), and restricted raw masks. A dependence
of these reads as physical row functionals would give a
nonzero same-clock annihilator in terminal-zero \(H\),
which is impossible. Therefore the local quotient
detectors count exactly the number of early physical rows
minus the rank of the restriction of \(K\) (sum over
clocks by its \(C\)-invariance). The actual origin
constant read removes one by anchoring. Thus there are
at least \(12-d-(k-d)-1=6+r\) effective nonorigin
reveals. This argument retains repeated raw clocks,
removed members whose representative is late, and a
possible original zero-weight origin.

For \(Q\ne0\) use the
[delayed fixed comparison](../erk12-eighteen-three-zero-h-silent-complete/README.md#4-delayed-fixed-comparison-retaining-arbitrary-local-core-masks)
on this actual original prefix, with pure core \(K\)
and no extra grade-six direction. Its common-root
prefix test needs only that \(T\) vanish throughout
the measured prefix. Exact fixed rank and integral
receipts there exclude \(Q\ne0\) for both lengths.

## 4. Zero numerator

At \(Q=0\) all living numerical clocks belong to
\(0,Z(D),1\). For \(r=3\), §1 gives at least seven head
labels, thus all seven. The separate first pools vanish
by \(bwP_8\). Numeric zero requires at least two distinct
living nonzero-head peers. Together with the original
physical origin this gives three nonterminal physical
reads at zero with only the two local \(1,w\) features:
\(K\) is zero at both living reads and also at original
origin, regardless of its output weight. A nonzero local
annihilator in \(H\) is again impossible.

Let \(r=2,k=3\). In the measured early prefix, all living
clocks lie at \(0,Z(D)\); the marker is zero there and
\(K\) is raw. At each other clock the full early constant
can be cleared by the restriction of \(K\), since \(XD\ne0\)
there and \(XD(c)=g\) on this prefix. Any nonzero foreign
effective condition is therefore a purely raw head mark.
There is at most **one distinct nonzero foreign mark**:
\(\dim(G/K)=1\), and its projection to the early raw
coordinates and their local clocks has quotient dimension
at most one. Numeric zero can yield at most one further
condition after the actual anchor.

Here is the opening audit for a delayed marker. At an
interior model clock the genuine anchored scalar cardinal
\(XD/(X-\gamma)\) of degree five may be cleared on all
other early fibres, using the actual local restrictions
of \(K\) off the five model nodes. If some model clock has
no early detector reading its scalar constant, that
cardinal remains free on every prior row of the prefix.
A completion at any other model clock would make its
strict advance zero at two independent local output
detectors, forcing the nonzero off-diagonal primitive
to vanish there. The off-diagonal and diagonal values
are the
[fixed integral entries](../erk12-eighteen-two-ghost-f6six-aligned-r2-forward-quotient/README.md#3-zero-q-five-actual-openings-and-head-only-marks);
for a completion the same cardinal was clearable before
its first detector as well. This leaves at most one
early detector per interior model node, plus at most
one nonzero foreign and one zero mark: at most seven,
contradicting the eight actual reveals. Thus every
model node genuinely reads its scalar constant in the
measured prefix.

At each model node the first detector must also read
the head, by the nonzero diagonal primitive of its
cardinal. If this first detector were head-only, the
cardinal would pass it, and the subsequent independent
constant detector **inside the same prefix** would
force that diagonal primitive to vanish by the two
strict zero reads. Thus each first detector is a
genuine mixed opening. All five openings precede any
completion by the off-diagonal free-axis test. There
are at least three further actual events by the
eight-reveal count. The released
[length-two zero-numerator flags](../erk12-eighteen-two-ghost-f6six-aligned-r2-forward-quotient/README.md#3-zero-q-five-actual-openings-and-head-only-marks)
now apply locally to this entire early sequence: every
test uses the strict scalar primitive on the five
model values with actual grade-five \(wP_1\) and
grade-six \(wP_2\). The flags rule out every early
head-only mark and force the first two marks after
all five openings to be at \(1,7/12\), neither a model
node. These are two distinct nonzero foreign marks,
impossible for the one-dimensional raw quotient.
No condition on \(AT\) outside the prefix was needed.

The stock companion verifies the degree and support budgets
over natural numbers. The actual spaces, invariant quotient,
and chronology reductions above are written tableau deductions.
The existing fixed-model receipts are unchanged.
