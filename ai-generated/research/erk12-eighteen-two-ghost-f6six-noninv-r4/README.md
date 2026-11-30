# Complete noninvariant one-core exit at two ERK12 zero weights

**Result.** There is no strict real explicit eighteen-stage tableau
of ordinary rooted order at least twelve with exactly two zero
output weights, \(f_6=6\), noninvariant \(F_6\), and
one-dimensional maximal clock-invariant core \(U\subset F_5\).
In the usual one-escape notation this is the entire \(r=4\) case.
The core may initially be a literal axis or a mixed line supported
at two equal clocks. Repeated living clocks, a nonzero head at
an unweighted row, and absence of the literal origin marker
from \(E_6\) are allowed. Higher-dimensional cores
(\(r=2,3\)), \(f_6=7\), and more than two zero weights are not
covered. The unrestricted width floor remains eighteen.

Use grade = rooted size minus one, the paid banks \(E_j,F_j,L_j\),
\(c=A1\), \(C=\operatorname{diag}(c)\), \(Y=I-C\),
\(B=\operatorname{diag}(b)\), and \(d=Ac-c^2/2\).
Write \(P_j\) for scalar polynomials of degree at most \(j\),
and \(J\) for primitive from zero. Rows and columns with the same
coordinates are identified when writing \(BF_j\).

## 1. Actual living projection and the four-shift head

The [global two-ghost split](../erk12-eighteen-two-ghost-f6six-ingress/README.md)
gives \(f_5=5,\ F_6=F_5+CF_5\),
\(E_6=P_6(c)\oplus F_6\), and
\(W=\operatorname{Ann}(E_6)\) of rank five, not clock invariant.
Here \(H_5=F_5\cap\ker B=H_6\) is the nonzero invariant line \(U\).
If one of the ghosts is the literal origin, \(U\) is the other
literal axis and every pure head is zero at the origin. That case
is excluded by the previously audited
[literal-core transfer with a silent extra ghost](../erk12-eighteen-two-ghost-f6six-literal-core/README.md#3-minimal-true-backward-rank-when-the-extra-head-is-zero)
and its full-backward-rank clauses. We henceforth have two
internal ghosts and the actual origin and terminal live.

For two internal ghosts, \(E_6\cap\ker B=U\): internal ghost
axes with a grade-six model have zero read at original origin
and zero ordinary scalar moments through degree five, which
force a zero model by the separated anchored Gram.
Thus for the actual living restriction \(\pi\),
\[
 V=BF_5=\{a\in W:a\text{ is zero at both ghosts}\},\quad
 \dim V=4,\quad
 \pi E_6=P_6(c_L)\oplus\pi F_6,\qquad \dim\pi F_6=5.
\]
This is the literal living annihilator equality, not a fit
on a set of purported distinct stages.

In fact \(\pi F_6\) is itself not clock invariant.
If it were invariant, \(BF_6\) would kill all scalar clock
powers by shifting \(C\) onto a live representative from \(F_6\)
and using its ordinary zero constant moment. It kills \(F_5\)
by the paid \(6+5\) product. It would also kill \(CF_5\), moving
the extra \(C\) onto the same live representative; ghost
coordinates never contribute to this test. Then
\(BF_6\subset W\), and its rank five would make it equal to
the full \(W\), contrary to noninvariance of \(W\).

Use the genuine one-escape decomposition
\[
 F_5=U+wP_3(c),\qquad F_6=U+wP_4(c),\qquad
 V=\lambda P_3(c),\quad \lambda=Bw .
\]
Because \(U\) is entirely invisible, the living cyclic
rank-five \(\pi(wP_4)\) cannot saturate at five effective
labels: that would make it invariant by localization.
Thus there are at least six distinct living numerical
labels \(N\) with \(w\ne0\); \(V\) has no nonzero
single-clock row. The paid first and square ordinary
head moments of \(w\) vanish through degrees nine and seven,
respectively. If \(N\le8\), both pools
\(\sum_{c_i=\xi}b_iw_i,\sum_{c_i=\xi}b_iw_i^2\)
vanish on every living head label by Vandermonde.
Then the nonzero localized row \(\lambda|_\xi\) kills all
of \(E_6=P_6(c)+U+wP_4(c)\), so lies in \(V\),
impossible. Therefore \(N\ge9\).
Also two different living head rows of the same clock
cannot have equal \(w\): they would have identical
actual \(E_6\) values, giving a nonzero localized row in \(V\).

## 2. The actual quadratic is invisible and uniform on its ghost support

The paid first three clock shifts of the actual \(d\) in \(F_5\)
force \(d\in U+\mathbb R w\). In general an actual \(F_j\) pure
with \(5-j\) shifts in \(F_5\) has quotient coefficient degree
at most \(3-(5-j)\). This follows by comparing successive
polynomial shifts on at least nine distinct living head labels.
If \(d\notin U\), take \(d\) as head, and its square and first
clock shift give
\[
                         d^2=P(c)d+\alpha\chi,\qquad
        0\ne P\in P_2,\quad U=\mathbb R\chi .
\]
The head fit at every living \(d\)-active row is \(d_i=P(c_i)\).
At a living row with \(d=0\) all \(F_6\) vanish.

If \(U\) is a literal axis, clear its actual read in each of
the paid inputs \(X^j(P(c)-d)\), \(j=1,2,3\), by that axis in
\(F_5\). By the separated nonzero model there is a first
nonzero numerical read of the first input. It is off the
axis and off the head, even if it happens to be the other
unweighted row. Every \(F_6\) pure is zero there, so strictness
gives the three zero anchored moments of \(P\) at a nonzero
clock. The positive quadratic Gram for \(X\,dX\), after
scaling that clock, excludes this.

For mixed \(U\), its two actual nonzero ghost coordinates
have one common clock \(\theta\). If \(f_4=3\), the three
independent true marks \(d,Cd,C^2d\) span \(F_4\), so
\(\alpha=0\). At any numerical mismatch of \(X(P-d)\)
one has \(d_i=0,c_i\ne0\). If the first is living, the
same three moments contradict it. If it is at a ghost,
its true \(F_4\) error is zero and strictness gives
\(J[XP](\theta)=0\). Then the two inputs
\(X(X-\theta)(P-d)\), \(X^2(X-\theta)(P-d)\)
are individually zero at both ghosts. At the first
nonzero of the former (exists by separated model),
both have zero strict advance and zero \(F_6\) pure
error. These are the other two equations of the
[positive-quartic gate](../erk12-eighteen-no-core/README.md#the-remaining-real-clock-pole-two-actual-causal-ends).

If \(f_4=4\), the same clock comparison and rank give
\(F_4=U+dP_2(c)\), so \(\chi\) is actually grade four.
Then \(d\chi\in F_6\) is localized and supported on
ghosts, so belongs to \(H_6=U\). Consequently the
two actual \(d\) reads on the mixed support are equal.
If \(\chi\) is uniform there, each of the three
contrast inputs can be cleared at both ghosts using
this true grade-four uniform indicator, and again
the first nonzero living contrast gives the three
impossible moments. If \(\chi\) varies there, the
constant ghost reads of \(d^2-P(c)d\) force
\(\alpha=0\). If their common \(d\) is nonzero it
already fits \(P\); otherwise both ghost \(d\) reads
are zero. A nonzero unmasked ghost mismatch is
therefore possible only in this last subcase, with
\(\theta P(\theta)\ne0\).
For each of the three contrast inputs clear only the
earlier physical ghost by an appropriate multiple
of \(\chi\). This is paid through grade at most five.
If the first nonzero living contrast were before the
later ghost, strictness there would again give the
three impossible exact primitives. Thus the first
nonzero living contrast follows both ghosts. For the
corrected \(X(P-d)\), both ghost advances are zero
because all actual predecessors of either are zero.
Its actual grade-five pure error at these two rows
comes only from \(U\) (their \(d\) reads are both zero).
The model values are the same \(J[XP](\theta)\) at
both clocks, so comparing the unequal \(\chi\)
amplitudes forces that primitive to be zero.
Now the same two \(\theta\)-masked inputs in the
preceding paragraph supply the positive-quartic
contradiction. The case of no nonzero ghost mismatch
uses just the first living three-moment test.

In both uses of the positive-quartic gate the other
receiver has clock \(u\ne0,\theta\). The determinant
after scaling by \(u\) is a nonzero factor times
\(a^2(150a^4-420a^3+435a^2-200a+36)\) for \(a=\theta/u\).
With \(Z=10a-7\), the quartic times 1800 is
\(27(Z^2-5)^2+2(9Z-13)^2+976>0\). This is the only
new use of that fixed gate; neither raw ghost tap
was pooled or forgotten.

Thus \(d\in U\), and \(d_2=-c_2^2/2\ne0\) by nonduplication
of the literal origin. Physical 2 is a ghost. If \(U\) is
mixed, \(d^2\in H_4\subset U\) makes \(d\) uniform on its
nonzero support, and both clocks are \(\theta=c_2\).
Normalize \(\chi=d/d_2\). It is either \(e_2\) or \(e_2+e_g\),
where \(g\ne2\) is the second actual zero-weight row.
If mixed, \(g=3\) would give \(A_{32}c_2=0\) from
\(d_3=d_2,c_3=c_2\), making row 3 a duplicate of row 2.
Hence physical 3 is outside this mask in either case.
The true \(v=A\chi\) has \(v_3=A_{32}\ne0\):
otherwise \(d_3=0\) would force \(c_3=A_{31}=0\).
Gauge \(w_2=0\). At row 2, strictness gives \(v_2=0\),
so the core coefficients of \(v\) and \(v^2\) vanish.
The true grade-three and grade-six reads are
\[
                  v=wR(c),\quad v^2=wK(c),\qquad
        0\ne R\in P_1,\quad K\in P_4 .
\]
These are numerical on all physical rows, including the
spare ghost; \(K\ne0\) from the nonzero living head reads.

## 3. Two same-clock ghost guards

In the mixed case, for any actual \(a\in L_j\),
the row \(a\odot\chi\) kills the true \(E_{9-j}\):
apply \(a\) to the actual rooted product of \(\chi\in F_2\)
with an \(E_{9-j}\) input. If one of the two ghost
reads of \(a\) is nonzero, this row is a nonzero
multiple of their contrast, since \(a\chi=0\).
In particular a ghost-visible \(L_5\) row gives
equal \(E_4\) ghost reads, hence \(v_g=v_2=0\);
a ghost-visible \(L_2\) row gives equal \(E_7\)
ghost reads, including \(w_g=w_2=0\).

Every genuine scalar relation in the remaining proof
has the actual form \(F(c)=a\chi+wQ(c)\) up to a
possible literal terminal indicator. When both ghosts
are in the mask, comparing the two reads with
\(w_2=0\) gives \(w_g Q(\theta)=0\).
Consequently, if \(w_g\ne0\) and a backward row has
already forced \(v_g=0\), then
\[
                        R(\theta)=Q(\theta)=0 .
\]
The two simultaneous roots are essential when the
fit algorithm would otherwise switch from \(v\) to \(w\).

## 4. Two reusable paid exits in this exact geometry

**Terminal marker.** Suppose \(bA=bY\) and the literal
\(e_{18}\in E_6\). Then its paid product with \(F_5\) shows
\(F_5,F_6\) vanish at physical 18. Its model is
\(F=XD_5(X)\), where
\[
 D_5=132X^5-330X^4+300X^3-120X^2+20X-1,\qquad D_5(1)=1.
\]
This is the fixed anchored model from its ordinary endpoint
moment tests and its reads at 0 and 1. Its actual relation is
\(F(c)=e_{18}+a\chi+wQ_4(c)\), \(Q_4\in P_4\).
Exactly the [terminal head-pool proof](../erk12-eighteen-sole-internal-ghost-r4/README.md#2-the-full-live-terminal-forces-at-least-eleven-head-labels)
raises \(N\) to at least eleven: at \(N=9,10\) the first
pools vanish and all but at most one square pool are nonzero,
so local pairing with \(\lambda\) forces \(Q_4=0\), impossible.
This proof uses only living head pools and \(w_{18}=0\).
The same argument will work for an \(E_6\) terminal marker
with an added unweighted coordinate and these identical living
reads.

Comparison on living head labels gives the genuine polynomial
identity \(F R^2=KQ_4\). Use the
[fixed divisor split](../erk12-eighteen-sole-internal-ghost-r4/README.md#3-a-terminal-factor-contradicts-a-true-primitive).
If \(R\) is constant the candidate head is \(w\), fitted
by \(K/R^2\). If \(R\) is affine, put \(s=\operatorname{ord}_R F\in\{0,1\}\),
\(k=\operatorname{ord}_R K\), and \(q=\operatorname{ord}_R Q_4\);
then \(k+q=s+2\). Use respectively \(wR^2,wR,w\)
and the matching factor \(K,K/R,K/R^2\) of \(F\) for
\(k\le s,\ k=s+1,\ k=s+2\).
The root check at an off-mask head is exactly the source's:
in the middle case if \(s=0\) there is no off-mask head
at that root (the actual marker has \(F\ne0,Q_4=0\));
in the last case \(Q_4\ne0\) pays the match there.
All other off-mask head reads follow from the actual
square \(wR^2=K\) on head rows. This includes an
unweighted off-mask head. For constant \(R\) or the
last case, a mixed mask with \(w_g\ne0\) would be
unsafe; whenever that situation is used below,
section 3 has already given \(R(\theta)=Q_4(\theta)=0\),
excluding that switch and making both remaining
candidate head reads zero on the two ghosts.
Otherwise the mixed head has zero reads on both ghosts
at the outset. Thus in every use one can clear the full
mask by its one genuine uniform \(\chi\).
The first nonzero corrected input \(M(P(c)-f)\),
with the chosen fitted read \(f\), its factor \(P\mid F\),
and \(M=X\) if \(P(0)\ne0\), \(M=1\) otherwise, is
genuine grade five. Its first mismatch has nonzero
clock \(x\), is off head and mask, has \(P(x)\ne0\),
and is a \(D_5\) root or the literal terminal clock 1.
Strictness requires \(J[MP](x)=0\), excluded by the
[fixed 206-factor gate](../erk12-eighteen-six-pure-surplus/README.md#2-low-degree-multipliers-and-a-one-primitive-fixed-factor-gate).

**Tight clock band.** Suppose the actual clock-generated
rooms \(E_6+C E_6+\cdots+C^{j-6}E_6\) have ranks
\(14,15,16\) at \(j=7,8,9\). Their formal expansions are
\(P_j(c)+U+wP_{j-2}(c)\); through nine the pure head
coefficients are independent by \(N\ge9\).
The unique first numerical relation
\(F(c)=a\chi+wQ_5(c)\) has nonzero scalar part
\(F=XP_*\) by the actual origin read, and its five
paid moments give the usual \(X\,dX\) Jacobi pencil
\(P_*\sim J_5\) or \(J_6+\tau J_5\).
The formal kernels at seven, eight and nine are
spanned by the successive shifts of this first relation,
as their distinct scalar leading degrees exhaust
dimensions \(1,2,3\).
If the actual \(E_8\) equals the indicated clock bank,
the [checked scalar leakage argument](../erk12-eighteen-sole-ghost-r4-complete/README.md#1-a-numerical-first-relation-is-enough-even-without-the-origin-axis)
applies to \(vwC^k\in F_8\), \(0\le k\le3\).
These are genuine rooted products because \(wC^k\in F_5\);
the same pure room is used for their consecutive
comparison. It gives a cubic-or-lower polynomial
\(G\ne0\) fitting \(v\) at **every actual** head read.
The final equality \(vw=wG(c)\) is numerical, and
the coefficient of \(\chi\) is zero by the physical
row-2 read. It does not require the true \(e_1\in E_6\).
Compare \(FR=GQ_5\) on the living labels. As in the
source, one chooses either the true \(v\) fitted by
\(G\mid F\), or \(w\) fitted by \(G/R\mid F\) when
\(R\mid G\) and \(R\nmid Q_5\). At an off-mask
affine root in the latter case the actual relation
\(F=wQ_5\) pays the fit. With a mixed mask and an
effective \(w_g\), the same two roots from section 3
ensure \(R\mid Q_5\), so one keeps \(v\), zero on both
ghost reads. Otherwise head readings on the mixed
mask are zero from the start. Clearing \(\chi\),
the first two exact primitives at the first nonzero
model mismatch off mask and head are the
[checked two-primitive Jacobi-pencil test](../erk12-eighteen-tight-reverse-all-live/README.md#two-paid-primitives-of-an-actual-factor-of-the-origin-model);
if a fitted factor \(P\) contains \(X\), start with
\(P-f\) and use the omitted factor \(P/X\) of \(P_*\).
Otherwise start with \(X(P-f)\).
This is valid as well if the first mismatch is the
unweighted off-mask row: all \(F_6\) are zero there.

## 5. Full backward rank or different minimum-rank orbits

Write \(\ell_1=bA-bY\), \(h=2bYA-bY^2\).
If \(\dim L_5=5\), the full \(W=L_5\) has a ghost-visible
row, since \(V\) is its exact living codimension-one
subspace. In the mixed case section 3 therefore supplies
\(v_g=0\) and its simultaneous-root guard.
If \(\ell_1=0\), the literal terminal is in \(E_6\)
by the strict terminal-zero rows of \(L_5\) and its
actual clock is 1. Use the terminal exit.
If \(\ell_1\ne0\), the exact backward ranks \(j\)
through five, genuine numerical growth, and outgoing
Hermite test at the intermediate annihilators give
the clock-band ranks \(14,15,16\) and actual
\(E_8\) equal to its clock bank, as in the
[first-residual argument](../erk12-eighteen-sole-ghost-r4-complete/README.md#nonzero-first-backward-residual).
These tests only involve the full ranks, paid true
backward rows, and original scalar moments; no weight
on an internal row is required. Use the tight band exit.

If \(\dim L_5=4\), then \(\ell_1=0\) and the true backward
rows are \(L_j=hP_{j-2}(c)\) for \(2\le j\le5\), of
rank \(j-1\), by the same rank-one chronology and
outgoing Hermite tests as in the cited proof.
Suppose \(L_5\ne V\). The raw \(h\) reads a ghost,
and all nonzero ghost reads of \(h\) are at a single
clock \(a\): the other ghost read is zero for
\(U=\mathbb R e_2\), or both ghost clocks agree
for the mixed \(U\). In the latter case \(h\odot\chi\)
kills \(E_7\) and gives \(w_g=0\), as in section 3.
The intersection \(L_5\cap V=h(C-a)P_2(c)\) is
the true kernel of the ghost reads on \(L_5\).
Thus \(h(C-a)=\lambda R_0(c)\) with \(\deg R_0\le1\)
by comparing its two further clock shifts on the
living labels. The polynomial \(R_0\ne0\).
If \(R_0(a)\ne0\), pointwise set
\(\lambda=z(C-a),\ h=zR_0(c)\); these simultaneous
equalities are valid also at \(a\), where the first
identity forces \(\lambda=0\).
Then \(W=L_5+V=zP_4(c)\).
If \(R_0(a)=0\), divide \(R_0\) by \(X-a\) to give
\(W=\lambda P_3+\mathbb R\mu\), with \(\mu\) localized
at \(a\) and nonzero at a ghost.
In the first case the annihilators of the three
clock-generated rooms are \(zP_3,zP_2,zP_1\);
in the second they are
\(\lambda P_2+\mathbb R\mu,\lambda P_1+\mathbb R\mu,
\lambda P_0+\mathbb R\mu\).
This just tests whether consecutive \(C\)-shifts stay
in \(W\), using degree comparisons on the living labels
and the actual independent ghost coefficient.
So the ranks are \(14,15,16\), even if \(e_1\notin E_6\).

If \(w_{18}=0\), all \(W=V+L_5\) vanish there,
giving the literal terminal exit. If \(v_{18}\ne0\),
the actual \(Bv\in\operatorname{Ann}(E_8)\) is
independent of \(L_3,L_4\) by its nonzero terminal
read. It gives the matching actual ranks 14 and 15
at \(E_7,E_8\); the tight band exit applies.
It remains \(w_{18}\ne0=v_{18}\). Then \(R\) is affine
with root 1 and the true square gives \(K(1)=0\).
Put \(G=K/R\); it fits \(v\) at all actual heads off 1.
If \(G(1)=0\) it also fits at 1, and the pencil factor
argument of section 4 needs only the first band relation.
If \(G(1)\ne0\), the genuinely paid difference
\(b(wG(c)-wv)=0\) implies the first head pool at
clock 1 vanishes. As the actual living terminal head
is nonzero, another living head there is necessary;
their \(w\) reads are unequal by section 1.
The true first relation \(F=wQ_5\) on these two
living rows forces \(F(1)=Q_5(1)=0\).
Together with its comparisons off 1 this pays the
degree-at-most-eight identity \(FR=GQ_5\) even at
\(N=9\). Thus \(G\mid F\); and the actual \(X\)-weighted
five-moment pencil with root 1 satisfies
\(F\sim X(X-1)D_5\) by the fixed positive \(X(1-X)\)
Gram. Since \(G(1)\ne0\), \(G\mid XD_5\).
The actual grade-five mask \(X(1-X)(G-v)\),
clearing \(\chi\), suppresses all clock-1 reads, including
any off-mask unweighted head there.
The first mismatch is at an omitted interior \(D_5\)
root and demands \(J[X(1-X)G]=0\), the
[checked fixed masked-factor test](../erk12-eighteen-sole-ghost-r4-complete/README.md#2-minimal-backward-rank-with-distinct-visible-and-backward-orbits).

## 6. Equal minimum-rank orbit: literal ghost-corrected endpoint markers

Finally \(L_5=V\). Comparing the first three marks gives
\(h\parallel\lambda\ne0\), with no ghost reads, and
\(w_{18}=0\) because \(h_{18}=0\); also \(w_1=0\).
The actual row \(h\odot v\) kills \(E_6\):
multiply that original input by the true grade-three \(v\)
and use \(h\in L_2\). It is living-supported, so is in
\(V=\lambda P_3\). Thus a nonzero \(G\in P_3\)
fits \(v=wR(c)\) on **every living head**, even at an
affine root of \(R\). This is not a fit to the raw
unweighted head if one exists, and none is needed.

The one extra row of \(W/V\) has nonzero read at the
actual ghost \(g\), since it has a nonzero ghost read
and kills \(\chi\). (For a literal \(\chi=e_2\) it is
zero at 2; for mixed, its ghost reads oppose.)
Since \(V\) vanishes at physical origin, terminal, and
both ghosts, there are actual \(\gamma,\delta\) with
\[
             e_1+\gamma e_g,\quad e_{18}+\delta e_g\quad\text{in }E_6.
\]
There is no claim the literal endpoint axes themselves
belong to \(E_6\). The separated models \(F_0,F_1\) have
\(F_0(0)=F_1(1)=1\), since \(F_6\) vanishes at the two
physical endpoints. The second marker has the same
ordinary moment tests as the true \(e_{18}\), because
the added ghost weight is zero; hence \(F_1=XD_5\).
On all living head rows both actual identities are
\(F_j(c)=w Q_j(c)\), \(\deg Q_j\le4\).
The local terminal head-pool argument of section 4
gives \(N\ge11\) just as before: the extra marker read
has weight zero and does not enter any pool.
On the living labels compare \(F_j R=GQ_j\).
If \(R\) is constant or does not divide \(G\), choose
the true \(v\) and \(P=G\mid F_0,F_1\). If \(R\mid G\),
choose \(w\) and \(P=G/R\) if it matches on all living
heads; otherwise the nonfitting head is at the root
of \(R\) and both true endpoint relations give
\(Q_j=0\) there, so \(G\mid F_j\). Then again use
\(v\) and \(P=G\).
In all cases \(P(0)\ne0,P(1)\ne0\) from the two
pinned endpoint models, hence \(P\mid D_5\).
The chosen read \(f\) vanishes on living dormants
and fits \(P\) on all living heads.

Use the actual projected weighted reverse
\(T=B_L^{-1}A_{LL}^{\mathsf T}B_L\) in decreasing
physical order, \(y=1-c_L\). It is strict with row
sums \(y\) by \(bA=bY\). The actual backward scalar
residuals give \(Tp(y)-Jp(y)\) supported on the living
head for \(p\in P_4\); the paid rows \(h q(y)A\) give
\(T(w q(y))\) supported there for \(q\in P_2\).
Neither formula loses a ghost input because both \(b\)
and \(h\) are silent at each original ghost.
Use \(Y(P(1-Y)-f)\); its scalar degree is at most four,
and its marked part \(Y f\) is \(w\) times degree at
most two (even when \(f=v=wR\)).
The first nonzero reverse input read is a living
dormant with \(y\ne0\); it exists by the actual original
origin with \(P(0)\ne0\).
All earlier inputs vanish, and the two projected pure
errors vanish there. Strictness requires
\(J[Y P(1-Y)](y)=0\).
But \(F_1=XD_5\) at the actual living dormants gives
\(y=1\) or a \(D_5\) root, this factor does not vanish
there, and \(P(1-Y)\mid D_5(Y)\) by reflection.
The fixed omitted-factor gate excludes precisely this
single primitive. This finishes the equal orbit without
pretending the projected reverse has ordinary rooted
order, suppressing an unweighted head in the primal
bank, or upgrading the true backward degree-six room.

The companion module checks the raw same-clock scalar
guards over a general ring with explicit cancellation.
All larger rooted and Jacobi steps are written transfers
with their stated dependencies; this is not a native
nineteenth-stage theorem.

