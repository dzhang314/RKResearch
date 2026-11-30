# A global \(f_6=6\) rank and ghost-support split at ERK12 width eighteen

**Scope.** Let a strict real eighteen-stage tableau have ordinary
rooted order at least twelve, exactly two zero output weights,
and \(f_6=6\). This packet gives an invariant/noninvariant split,
an exact living annihilator count, and a sharper classification
of a mixed grade-five ghost line at two distinct clocks.
The two-zero and unrestricted nineteenth-stage problems remain open.

We use grade = rooted size minus one and the genuine
[paid flags](../../lower-bounds/paid-beta/05-PAID-ORDER-TWELVE.md)
with \(C=\operatorname{diag}(c)\), \(Y=I-C\), and
\(B=\operatorname{diag}(b)\); rows and columns are identified
when writing \(BF_j\). Put
\[
    W=\operatorname{Ann}(E_6),\quad G=\ker B,\quad
    G^\circ=G\cap\{x_1=0\},\quad H_j=F_j\cap G .
\]
The [two-ghost placement](../erk12-eighteen-two-ghost-placement/README.md)
gives \(f_5=5,\ H_5\ne0\) and \(F_6=F_5+CF_5\).
The actual numerical dimensions \(E_5,E_6\) are 11 and 13
by grade-six anchored separation. The terminal remains live
by trimming and the width-eighteen floor. We never take
\(B^{-1}\) on a ghost.

## 1. The full annihilator is never clock invariant

The five-dimensional \(W\) is not \(C\)-invariant.
Otherwise \(WA\) and the genuine backward scalar residuals
through grade six belong to \(\operatorname{Ann}(E_5)\);
the ordinary reflected scalar rows \(bY^i,\ 0\le i\le5\),
are independent modulo \(W\) by the paid fixed moment
Gram. The invariant degree-five outgoing Hermite gain
would require three new dimensions in \(\operatorname{Ann}(E_5)\)
from the rank-five room, whereas this full annihilator
has rank seven. This remains valid for any ghost placement
and either rank of \(L_5\); one must use the full \(W\),
not assume the backward flags already saturate it.

## 2. The invariant forward alternative is a sharp delayed-terminal case

Suppose \(F_6\) itself is \(C\)-invariant. Its genuine
outgoing grade-six Hermite gain yields \(f_7\ge9\).
The intersection of \(F_7\) with \(P_6(c)\) has dimension
at most one, by the original origin anchor, the five
paid moments through degree four, and the fixed weight-\(X\)
Gram. Since \(P_6(c)\) has dimension seven and \(L_4\)
has rank at least three, this forces
\[
          \dim E_7=15,\quad f_7=9,\quad
          L_4=\operatorname{Ann}(E_7),\quad \dim L_4=3 .
                                                               \tag{1}
\]
In particular \(\ell_1=bA-bY=0\); otherwise the four
successive backward grades would give \(L_4\) rank at
least four.

The literal terminal does **not** belong to \(E_6\).
Indeed \(c_{18}=1\) by \(bA=bY\) and the living terminal
weight. If \(e_{18}\in E_6\), its genuine product with
\(F_5\) makes \(F_5+CF_5=F_6\) terminal-zero. Its scalar
model is the anchored \(XD(X)\) with \(D=L_6'/42\).
This degree-six model has nonzero leading coefficient.
Since \(F_6\) is invariant, applying \(C-I\) to its
numerical pair puts the degree-seven polynomial
\((X-1)XD(X)\) in \(F_6\) numerically. It follows
that \(C P_6(c)\subset E_6\) and then \(E_6\) would
be invariant, contradicting section 1. Since all
genuine backward rows vanish at the actual terminal,
\(\dim L_5=5\) would instead put \(e_{18}\) in the
full \(E_6\) by duality. Therefore in this alternative
\[
       \dim L_5=4,\qquad L_5=\{r\in W:r_{18}=0\},\qquad
       \dim L_j=j-1\quad(1\le j\le5).
\]
The sharp rank-one backward chronology and the two
paid Hermite gains give \(L_j=hP_{j-2}(c)\) for
\(2\le j\le5\), with \(h=2bYA-bY^2\).
Here the original \(L_2\) chronology uses ordinary
scalar moments and these exact ranks, not all-live data.
In particular \(L_3,L_4\) are not invariant; thus
the next exact numerical ranks are \(16,17\) at
\(E_8,E_9\), with annihilators \(L_3,L_2\).
Although \(e_{18}\notin E_6\), it really lies in
\(E_7=\operatorname{Ann}(L_4)\), so \(F_4\) is
terminal-zero. No corresponding statement about
all \(F_5\) is inferred.

Invariance of \(F_6\), noninvariance of \(W\), and
the scalar clock advance give the exact direct sum
\[
           E_6+CE_6=F_6\oplus P_7(c),\qquad \dim=14 .
\]
Indeed adjoining \(C E_6\) can add only the seventh
clock power, and must add it. This bank has intersection
with \(F_7\) of dimension at least \(14+9-15=8\).
After subtracting its \(F_6\)-part, any scalar
polynomial pure in that intersection has degree at
most seven, has original zero read at 0, and has five
paid ordinary moments through degree four. The
two-dimensional possible space is precisely
\(X\langle J_5,J_6\rangle\) for monic orthogonal
\(J_j\) under \(X\,dX\). The measured ranks force
the entire two-dimensional space to occur:
**both \(XJ_5(c)\) and \(XJ_6(c)\) are genuine
grade-seven pure numerical vectors**. Also
\(X(X-1)D(c)\) as a polynomial evaluation is in this
span, with the factors understood at \(c\); it is
the terminal-zero line by the fixed \(X(1-X)\) Gram.
This is an actual alias, not an assumed
grade-seven scalar separation.

One can read the next terminal placement still more
precisely. The rank-four annihilator of \(E_6+CE_6\)
is \(\{r\in W:rC\in W\}\).
The physical terminal is in this smaller grade-seven
comparison bank if and only if \(L_5\) is invariant:
if that annihilator has zero terminal read it equals
the rank-four terminal-zero \(L_5\), and then its
condition \(rC\in W\) reduces to \(rC\in L_5\).
Conversely invariance gives this equality directly.

## 3. Living annihilator and the noninvariant forward alternative

Let \(\pi\) forget just the two physical ghosts, retaining
the order of the sixteen living coordinates. Put
\(k=\dim H_5,\ q=\dim(E_6\cap G)\).
The latter dimension is a numerical one, with no claim
that an origin axis in \(E_6\) is pure. The rank is
\(\dim\pi E_6=13-q\), and the exact living annihilator
is obtained by restricting the literal rows of \(W\)
which are zero on both ghost coordinates. Its rank
is \(3+q\), whereas \(\dim BF_5=5-k\); the precise
gap is \(k+q-2\). In particular if \(E_6\cap G\)
is a line, its living annihilator **is exactly**
\(BF_5\) on the living block, of rank four. There is
then separated living numerical decomposition
\[
        \pi E_6=P_6(c_L)\oplus \pi F_6,\qquad \dim\pi F_6=5:
\]
the two summands have upper dimensions seven and five
and span the known rank twelve. This separation is
a consequence of actual rank, not an artificial
origin for the living block.

On internal ghost coordinates, a vector of
\(E_6\cap G^\circ\) is genuinely pure, because its
first physical read and six ordinary moments are zero
and the true anchored Gram applies. Thus
\[
 T:=E_6\cap G^\circ=H_6 .
\]
For two internal ghosts, \(q=\dim H_6\).
If instead the origin is a ghost, \(H_5=H_6\) is
the internal literal axis; \(q=2\) exactly if
\(e_1\in E_6\), otherwise \(q=1\).
In the aligned full backward case
\(bA=bY,\dim L_5=5\), the unweighted origin cannot
lie in \(E_6\): the genuine terminal marker makes
\(F_6\) terminal-zero, whereas the actual origin
model would be \(L_6\) with terminal nonzero.

If \(H_6\ne H_5\), the ghosts must both be internal,
\(\dim H_5=1,\ H_6=G\), and the living rank of \(F_5\)
and \(F_6\) is the same four. Because \(F_6=F_5+CF_5\),
their common living projection is invariant.
The full \(G\subset F_6\) then makes \(F_6\) invariant
too (lift its live advance and subtract a literal
ghost vector). Hence for noninvariant \(F_6\) one has
\[
                       H_5=H_6,\quad C H_5\subset H_5 .
\]
A one-dimensional two-internal line is then a literal
axis or a same-clock mixed line; a mixed line at
unequal clocks necessarily belongs to section 2.
This applies in particular whenever \(\dim L_5=5\)
or \(\ell_1\ne0\).

In the noninvariant forward alternative the one-escape
decomposition gives
\[
     F_5=U+wP_{r-1}(c),\quad F_6=U+wP_r(c),\qquad
          r=5-\dim U,\quad 2\le r\le4 ,
\]
where \(U\) is the maximal invariant core.
The lower bound on \(r\) is the outgoing forward
Hermite gain of three from \(U\) through grade five.
The upper bound follows from \(H_5\subset U\) with
\(k\ge1\); in fact \(r\le3\) if \(k=2\).
Noninvariance of \(F_6\) forces at least \(r+2\)
effective numerical head labels (otherwise the head
powers already span their localized projections).
The head can be taken in a \(C\)-invariant complement
to \(U\) that also respects the ghost projection:
on each actual clock fibre first complement \(U\cap G\)
inside the ghost coordinates, then lift a complement
to \(\pi U\) inside the living coordinates. This leaves
at most \(\dim G^\circ-k\) purely ghost-only effective
labels; the pure read at the literal origin is always
zero. Consequently at least \(r+1\) head labels are
active on living coordinates, or at least \(r+2\)
if all internal ghost axes already lie in \(U\).
This count does not turn numerical peers into
distinct physical or living clocks.

## 4. Mixed two-clock ghost line: actual eight-dormant, four-pair geometry

Suppose \(H_5=\mathbb R\chi\) has both internal ghost
coordinates nonzero, at distinct numerical clocks.
Then \(H_6=G\) by the genuine first clock mark
and \(H_4=0\): a lower nonzero ghost vector would be
a multiple of \(\chi\) and its next mark could not
stay in \(H_5\). Thus the invariant case of section 2
applies and \(BF_4,BF_3,BF_2\) have no ghost kernel.
The full annihilators of \(E_7,E_8,E_9\) have ranks
three, two, one respectively. The true pure ranks
give equalities
\[
           f_4=3,\quad BF_4=L_4,\quad
           f_3=2,\quad BF_3=L_3,\quad
           \mathbb R(Bd)=L_2 .
\]
Here \(d=Ac-c^2/2\ne0\) at physical row 2 by origin
nonduplication; it cannot be ghost-supported
because \(H_4=0\).

The invariant living \(BF_5=BF_6\) has rank four and
contains \(h\) via \(BF_4=L_4\), hence contains
all \(hP_3=L_5\) and equals it. Thus \(h\) vanishes
on the ghosts and has exactly four distinct active
living labels (its four-dimensional cyclic span is
invariant), with \(h\parallel Bd\) on all coordinates.
All \(F_6\) vanish at every living label where \(d=0\)
on that row, in particular at both literal endpoints.
The three genuine vectors \(d,Cd,C^2d\) are independent
and span \(F_4\) by those four marked living labels.
So \(d^2=P(c)d\) holds on **all actual rows** for a
nonzero polynomial \(P\) of degree at most two.
It fits every nonzero defect, including ghost defects
when present.

At each of the four living dirty labels the first
pooled coefficient of \(bd\) is zero by the ten
ordinary marked quadratic-pure moments. The active
\(d=P(c)\) value is uniform and nonzero there, so
the scalar pooled coefficient of the dirty rows is
zero and there are at least two of them per label.
The living dormant rows alone therefore carry the
ordinary moments through degree eleven. They include
the true two endpoints; hence they have at least
seven distinct numerical labels, by the positive
scalar test \(X(1-X)\) times the squared interior
dormant hull if there are six or fewer.

If exactly seven labels remain, the scalar rule
forces the fixed seven-node Lobatto grid.
Use the actual living weighted reverse
\(B_L^{-1}A_{LL}^{\mathsf T}B_L\) in reversed order.
Its low rules hold through genuine \(L_5=hP_3\):
the scalar primitives through input degree four
have \(h/b\)-supported error and the advances of
\(Y^j d\), \(0\le j\le2\), have the same support,
because \(Bd\) is proportional to \(h\) and both
rows are zero on ghosts. Therefore the two first
masked fits \(Y(P(1-Y)-d),Y^2(P(1-Y)-d)\)
at the first nonzero reverse dormant \(a\) are
exact and give the standard scalar calibration
\(Y^2-6aY/5+3a^2/10\) up to scale.
The next distinct reverse dormant then reads
\(3a/4\) from \(Y(Y-a)(P(1-Y)-d)\), even if a
number of actual equal-clock peers preceded it.
The already
[checked Lobatto ratio gate](../erk12-eighteen-sole-ghost-seven-live-defect/README.md#3-the-exact-small-and-large-head-exits)
rejects these two fixed roots. Thus there are
**eight distinct physical living dormants and
exactly four uniform opposite-weight living head pairs**,
using all sixteen living slots. This count permits
a dormant to share a numerical clock with a head pair.

On those eight dormant rows, \(E_6\) restricts
exactly to the degree-six polynomial reads; all
pure reads are zero there. Its annihilator supported
on these actual eight rows is the one barycentric
row \(\mu_i=1/H'_{\mathrm{dorm}}(c_i)\), where
\(H_{\mathrm{dorm}}\) is their monic hull. Hence
\[
                      W=L_5\oplus\mathbb R\mu .
\]
The two endpoint axes are absent from \(E_6\), but
are both contained in \(E_6+CE_6=\operatorname{Ann}(L_5)\)
by invariance of \(L_5\); no alias of the literal
endpoint to a same-clock peer was used.
The paired living head rows agree in their entire
genuine numerical \(E_6\) reads because their
opposite contrast is proportional to a localized
\(h\) row in \(W\). They are not asserted equal
through higher grades.

## 5. The mixed line requires two actual early unmatched ghosts

Keep the previous setting and polynomial \(P\).
The true chronology can now be sharpened.
A mismatching ghost here means a literal ghost
with \(d_i=0,\ c_i\ne0,\ P(c_i)\ne0\).
Only such ghosts can give an unsettled read of
the true input \(X(P(c)-d)\); all actual dirty
stages already match by \(d^2=P(c)d\).

If the first nonzero physical read of that input
were living, it would be dormant and the three
genuine inputs \(X^j(P(c)-d)\), \(j=1,2,3\),
would all advance to zero there by strictness.
They cost at most five before advance, and
\(F_6\) really vanishes at that dormant.
The three anchored moments of \(P\) at the
nonzero clock would vanish, contradicting its
fixed size-three Gram after rescaling.
Thus the first mismatch is a literal ghost
at \(\rho\ne0\) with \(d=0\). Its first advance
is through \(F_4=dP_2(c)\), which is zero at
that very ghost, and gives
\[
                              J[XP](\rho)=0 .
\]
If there were only this one mismatching ghost,
then the first nonzero of \(X(X-\rho)(P(c)-d)\)
would be an actual living dormant at \(u\ne0,\rho\).
It exists by true grade-four model separation.
The two inputs \(X(X-\rho)(P(c)-d)\) and
\(X^2(X-\rho)(P(c)-d)\) cost at most five
before advance, vanish on all literal predecessors,
and have no grade-six error at this receiver.
They give the two remaining moments
\(J[X(X-\rho)P](u)=J[X^2(X-\rho)P](u)=0\).
Together with \(J[XP](\rho)=0\), these are exactly
the real
[positive-quartic Gram gate](../erk12-eighteen-no-core/README.md#the-remaining-real-clock-pole-two-actual-causal-ends).
With \(a=\rho/u\ne0\), its determinant is a
nonzero multiple of
\(a^2(150a^4-420a^3+435a^2-200a+36)\),
already checked strictly positive after removing the
nonzero rational factor. Hence there are **two**
mismatching ghosts, so physical row 2, whose \(d_2\ne0\),
is necessarily living in this mixed-distinct chart.

The same argument would apply if a fresh living
dormant with nonzero masked read preceded the second
mismatching ghost. Thus, after suppressing the first
ghost clock \(\rho\), the first physical new
mismatch is the second ghost at its distinct clock
\(\sigma\). A numerical live dormant at \(\rho\)
between them is not excluded. At both ghost receiving
rows the strict advance of the first masked input is
zero. Since \(F_5=H_5+dP_3(c)\) and both ghost
defects vanish, its pure error at these two coordinates
is proportional to the actual original line \(\chi\).
Consequently, with \(g,h\) the two ghost row indices,
\[
     \chi_h J[X(X-\rho)P](\rho)
       -\chi_g J[X(X-\rho)P](\sigma)=0 .
\]
Finally \(X(X-\rho)(X-\sigma)(P(c)-d)\) is a
true grade-five input clearing both physical ghost
reads, with nonzero scalar model. Its first nonzero
read is a real living dormant, at some \(u\ne0,\rho,\sigma\),
and gives the exact additional primitive
\(J[X(X-\rho)(X-\sigma)P](u)=0\).
These conditions retain the two literal ghost
positions, not just their weighted projections.

All new deductions here are flag and support algebra
with the fixed Hermite, Jacobi, Lobatto-ratio and
positive-quartic checks linked above. They introduce
no new scalar elimination, no new Lean source, and
no unrestricted stage lower bound.
