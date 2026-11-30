# Three zero weights: the stable one-dimensional ghost intersection is impossible

**Result.** A strict real eighteen-stage ordinary order-twelve ERK
tableau with exactly three output weights zero, \(f_5=5,\ f_6=6\),
and
\[
              \dim(F_5\cap\ker B)=\dim(F_6\cap\ker B)=1
\]
does not exist. The actual aligned minimum case is handled here;
the nonaligned cases were already excluded. The remaining
exactly-three-zero branch has a genuinely growing ghost intersection,
all three ghosts internal, and the full aligned backward rank.
No unconditional stage lower bound is improved here.

Grades are rooted sizes minus one. \(E_j,F_j,L_j\) are genuine
numerical, pure and adjoint banks. Use \(C=\operatorname{diag}(c)\),
\(Y=I-C\), \(B=\operatorname{diag}(b)\), \(G=\ker B\),
\(K=F_5\cap G=F_6\cap G\), \(W=\operatorname{Ann}(E_6)\),
and \(V=BF_5\). Let \(P_j\) denote scalar polynomials through degree
\(j\), and \(J\) the scalar primitive from zero.
The [one-pure stability split](../erk12-eighteen-three-zero-k1-stability/README.md)
and [tight rank-four exit](../erk12-eighteen-stable-r4-tight-band/README.md)
give the exact one-escape form and exclude nonalignment:
\[
 F_5=U+wP_{r-1},\qquad F_6=U+wP_r,\qquad
 K\subset U,\quad\dim U=5-r,\quad r=2,3,\text{ or }4,\quad bA=bY .
\]
Here \(K\) is clock invariant by \(CK\subset F_6\cap G=K\).
The actual \(W\) has rank five and \(V\subset W\) has rank four,
through the genuine grade-five by grade-six pairing.

## 1. A true raw-supported origin marker and the minimum orbit

The restriction of \(W\) to the three raw coordinate directions
has rank at most one since \(V\) is entirely living-supported.
Thus \(\dim(E_6\cap G)\ge2\). On vectors of \(E_6\cap G\)
with zero original origin coordinate, anchored separation and
the six true ordinary moments imply zero model, so this subspace
is precisely \(K\), of rank one. It follows that physical origin
is a genuine zero-weight stage, \(\dim(E_6\cap G)=2\) exactly,
the raw restriction of \(W\) has rank one, and \(V\) is the exact
living-supported part of \(W\).
There is an actual \(T_0\in E_6\cap G\) with original origin read
one. Its six ordinary model moments are zero, so its true model
is the normalized shifted Legendre
\[
                  L=924X^6-2772X^5+3150X^4-1680X^3+420X^2-42X+1 .
\]
In particular \(L(1)=1\). This marker need not initially be
literal \(e_1\).

If \(L_5=W\), alignment and \(b_{18}\ne0\) give \(c_{18}=1\);
the actual backward rows vanish on terminal by strictness, so
\(e_{18}\in E_6\). Its genuinely paid product with \(F_5\)
makes \(F_5\), hence \(F_6\), terminal-zero. But \(T_0\) has
zero terminal read and its model reads \(L(1)=1\), impossible.
Thus the backward rank is minimum. The actual minimum orbit
gives \(L_j=hP_{j-2}\) of rank \(j-1\) for \(2\le j\le5\),
\(h=2bYA-bY^2\), and \(h_{18}=0\). Put \(H=L_5\).
By the [lagged gain](../erk12-eighteen-invariant-backward-lagged-exit/README.md)
\(H\) is noninvariant and \(h\) uses at least five clocks.

The actual living projection of \(F_6\) is noninvariant. Otherwise
use its invariant projection to move all scalar marks onto true
\(F_6\) living representatives, and transfer the extra mark in
a product against \(CF_5\) to its \(F_6\) factor. The paid constant
and \(F_5\) tests would give \(BF_6\subset W\). Its rank five
would make \(BF_6=W\), impossible because the latter sees a ghost.
Accordingly the living head of
\(V=BU+(Bw)P_{r-1}\) has at least \(r+2\) effective labels modulo
\(BU\), using a clock complement of the invariant living core.

If \(H=V\), its \(hP_3\) has no nonzero localized row, so \(BU=0\)
and \(r=4\). Its genuine first three marks in \(V=(Bw)P_3\)
give \(h\) proportional to \(Bw\) by head degree comparison.
Then \(w_{18}=0\) since \(h_{18}=0\). The whole \(F_6\) would be
terminal-zero, again contradicting the raw origin model.

If \(H\ne V\), the raw \(h\) read is nonzero. It lies entirely
at one numerical clock \(a\): otherwise its first three moments
on the raw block give more than the available one raw rank.
The exact intersection is
\(H\cap V=h(C-a)P_2\).
After comparison in \(V=BU+(Bw)P_{r-1}\), its generator
\(h(C-a)\) has head degree at most \(r-3\) modulo \(BU\).
If \(r=2\), it would lie in \(BU\) of dimension two, hence
use at most two clocks; adding the raw clock \(a\) cannot
account for the at least five active \(h\) clocks. So \(r\ne2\).

The raw kernel of \(W\) now has the sole condition supplied by
\(h|_G\) at clock \(a\). Therefore choose \(T_0\) supported
entirely at **clock zero**: use literal \(e_1\) if \(h_1=0\),
otherwise \(a=0\) and project the existing \(T_0\) to the
zero fibre. This remains in the true raw kernel and retains
origin read one. Thus \(CT_0=0\), and its grade-six relation
\[
                   L(c)=T_0+u_0+wQ(c),\quad u_0\in U,\ \deg Q\le r
\]
gives the first true comparison relation with scalar part \(XL\).
All masks \(X(P-\text{read})\) below therefore suppress this
entire marker, not merely its original physical coordinate.

The [fixed Gauss omitted-factor check](../erk12-eighteen-two-ghost-f6six-q2-origin/README.md#2-the-fixed-gauss-omitted-factor-test)
will be used throughout: for a factor \(P\mid L\) of degree at
most four, \(J[XP](x)\ne0\) at every omitted root \(x\) of \(L\).
Its split prime 193 checks all 186 factor-root choices, with
product 64. Its use does not assume which original physical
rows read these clock values.

## 2. Length three: the one actual living core clock

Here \(BU=\mathbb R\sigma\) is a localized line at one clock \(\eta\).
The comparison above gives \(h(C-a)\) with a nonzero constant
head coefficient: zero would allow at most two active \(h\)
clocks. Thus \(W=BU+hP_3\), with at least five effective living
\(h\)-labels modulo \(BU\) away from \(a\), plus \(a\).
Actual clock comparison gives annihilators
\(BU+hP_2,BU+hP_1,BU+\mathbb Rh\) at \(\mathcal E_7,\mathcal E_8,\mathcal E_9\),
respectively, of numerical ranks \(14,15,16\). In particular
\(BU\) spends one localized direction of the rank-two comparison
annihilator at nine. The sole first alias \(XL\) and its shifted
copies exhaust the formal kernels by their distinct scalar
leading degrees.

If there is a genuine cubic head \(v\in F_3\setminus U\), its
two clock marks in \(F_5\) give a constant nonzero head
coefficient. Use \(v\) as head before any later core gauge.
The grade-six square gives \(v^2=u_2+vP(c)\), \(\deg P\le3\).
At every nonzero living head off \(\eta\) we have \(v=P(c)\).
There are at least nine such labels: if at most eight, their
first pools vanish by \(bvP_8=0\), with at most the one further
clock \(\eta\). At least four of the effective living head
labels are off \(\eta\), each would have two identical
\(1,v\) peers, giving independent localized contrasts in the
actual comparison annihilator at nine, impossible. Thus the
origin relation on these living rows gives \(L=PQ\)
polynomially. In particular \(P,Q\) are cubics and \(P(0)\ne0\).

* If \(f_4=4\), \(U\subset F_4\), and its paid \(BU\) row
  caps actual \(E_7\) at fourteen independently of \(L_4\).
  Thus \(E_7=\mathcal E_7\). For each localized \(u\in U\),
  \(vu,Cvu\) are genuinely through grade seven. The
  [one-shift leakage rule](../erk12-eighteen-two-ghost-f6six-minimum-backward/README.md#2-measured-comparison-rooms-and-the-two-leakage-budgets)
  puts them in \(U+wP_4\), and head locality forces \(vu\in U\).
* If \(f_4=3\) and \(Bd\ne0\), \(d=Ac-c^2/2\in U\) by its
  paid shifts, so \(Bd\) spans \(BU\); its true grade-two
  product likewise gives actual \(E_7,E_8=\mathcal E_7,\mathcal E_8\).
  Now the three-shift product rule on \(vu\), of grade at most
  eight and localized, again gives \(vU\subset U\).

In either case choose the head gauge \(w=v-u_v\) in a complement
on the joint \((c,v)\) blocks. Multiplication by \(v\) preserves
that complement, so projecting \(v^2\) gives
\(vw=wP(c)\) exactly, with \(P\) the same polynomial (use the
living labels off \(\eta\)). At the first physical failure to
clear \(X(P-v)\) by \(U\), use the
[actual joint-block detector](../erk12-eighteen-nonaligned-r3-hidden-core/README.md#3-actual-living-rank-and-the-jacobi-contradiction):
the block is dormant, its clock \(x\ne0\), and the detector
kills \(U\) with nonzero constant read. The original model
relation has \(T_0=0\) there and forces \(L(x)=0\).
The genuine strict advance of the cleared grade-five contrast
gives \(J[XP](x)=0\) at an omitted root, impossible.

It remains in the cubic branch \(f_4=3,Bd=0\).
Then the actual \(d\) spans the pure raw line \(K\), is
uniform on its support by \(d^2\in K\), and yields the true
indicator \(\chi=d/d_2\), at the sole raw core clock \(\theta=c_2\).
As in the [cubic entrance](../erk12-eighteen-nonaligned-r3-hidden-core/README.md#2-actual-three-shift-head-fit-at-each-quartic-rank),
\(v=Ad\) is nonzero and outside \(U\): row 3 cannot be a strict
origin or row-2 duplicate, and \(F_3=U\) would violate the
outgoing Hermite gain. Its product \(\chi v\in F_5\cap G=K\)
has zero physical row-2 read, so \(v=0\) on the whole raw mask.
We already proved \(L=PQ\) for its genuine cubic head. On every
nonzero clock at which \(Q\ne0\), \(P-v\) is the true local \(U\)
read \(u_0/Q\) by the origin relation, even on a raw peer.
If \(Q(\eta)=0\), mask \(\eta\) by multiplying with \(X-\eta\).
On any remaining \(Q\)-root at the raw core clock \(\theta\),
clear the constant contrast on \(\chi\) by its genuine
indicator. Elsewhere every nonzero head on such a fibre fits
\(P\) by the real square \(v^2=u_2+vP\).
After also marking by \(X\), the corrected input fits grade
five (\(\deg P=3\), at most two marks on the true cubic).
Its first numerical mismatch is off core and head, at a
nonzero omitted root of \(P\), or of \((X-\eta)P\) if masked.
The selected factor divides \(L\) by the simple roots of \(L\).
All \(F_6\) vanish at the mismatch. Strictness therefore gives
the same forbidden Gauss primitive, with factor degree at most
four. All raw taps are retained.

If there is no cubic head then \(F_3=U\), and the outgoing gain
forces \(f_4=4\). The genuine \(BF_3=BU\) test earns actual
tight \(E_7,E_8\) as above. The
[three-shift quartic fit](../erk12-eighteen-nonaligned-r3-hidden-core/README.md#2-actual-three-shift-head-fit-at-each-quartic-rank)
makes two actual uniform masks and gives \(w^2=wP(c)\) with
\(\deg P\le3\). First-moment pooling on living off-core heads
uses the paid degree-eight moments from genuine \(w,Cw\in F_4\)
and gives at least nine labels by the same comparison rank debit;
hence \(L=PQ\). Clear both actual masks in \(X(P-w)\), treating
the raw zero-fibre marker with \(X\). Its first mismatch again
contradicts the omitted Gauss primitive. This completes \(r=3\).

## 3. Length four: the clock-one singularity cannot survive

Here \(U=K\) is raw, and the origin model at terminal gives
\(w_{18}Q(1)=1\). In particular \(w_{18}\ne0,Q(1)\ne0\).
The comparison from §1 is
\[
                    h(C-a)=(Bw)S(c),\qquad \deg S\le1 .
\]
\(S\) is nonzero and \(S(1)=0\) by the actual terminal read,
so \(S\) is a nonzero multiple of \(X-1\).
If \(a\ne1\), the coprime affine factors give a genuine row
\(z\) with \(Bw=z(C-a), h=zS(c)\) and \(W=zP_4\).
If \(a=1\), \(h-\kappa Bw=\mu\) is localized at one,
with nonzero raw read, and \(W=(Bw)P_3+\mathbb R\mu\).
These are the two exact
[minimum-rank comparisons](../erk12-eighteen-two-ghost-f6six-noninv-r4/README.md#5-full-backward-rank-or-different-minimum-rank-orbits),
whose polynomial comparisons give ranks \(14,15,16\) at the
three clock advances. Here \(Bw\) uses at least nine living
labels: the first and square head moments through degrees
nine and seven would otherwise give its separate localizations
in the exact living annihilator \(V=(Bw)P_3\), impossible
since at least six living head labels already exist.
This argument also proves there is no nonzero localized
row in \(V\); two identical living head features are impossible.

By the [stable rank-four quadratic exit](../erk12-eighteen-stable-r4-tight-band/README.md#1-an-actual-visible-quadratic-is-impossible-before-the-tightness-assumption),
\(d=d_2\chi\) is the true uniform raw indicator at clock \(c_2\ne0\).
If it is literal one can clear \(w\) there immediately.
If mixed, it uses both internal ghosts, at one clock.
Their true \(h\) reads sum to zero; they cannot both vanish,
since then the only nonzero raw read is at origin, denying
the true \(T_0\) with origin read one.
Thus \(h(\chi w)=0\), a genuine grade-seven paid product,
makes their \(w\) equal. In either case clear the entire
mask in the genuine head. Its \(v=A\chi\) is nonzero, vanishes
on \(\chi\) by \(\chi v\in K\), and has actual
\[
                   v=wR(c),\quad \deg R\le1,\qquad
                   v^2=wK_4(c),\quad\deg K_4\le4 .
\]
The zero \(U\) terms use the strict physical row-2 read.
If \(v_{18}\ne0\), its actual \(Bv\) adds a terminal-visible row
to \(L_4,L_3\) in the true \(E_7,E_8\) annihilators,
earning the tight \(E_8\) and the existing rank-four exit.

Otherwise \(R\ne0\) has its root at one. The square gives
\(K_4(1)=0\), and \(G_*=K_4/R\) (nonzero, degree at most three)
fits \(v\) at every nonzero head except possibly clock one.
If \(G_*(1)\ne0\), the genuine moment
\(b(wG_*(c)-wv)=0\) forces the first pooled \(bw\) coefficient
at one to be zero. Hence there is a second living head
there. But the true origin relation has \(L(1)=1,Q(1)\ne0\),
so those two heads have equal \(w=1/Q(1)\), forbidden by the
absence of any localized row in \(V\). Thus \(G_*(1)=0\)
and the fit holds at all heads. Comparing on at least nine
distinct living head labels now gives \(LR=G_*Q\) exactly
(degrees at most seven). Put \(P=G_*/R\); then \(L=PQ\) and
\(w=P(c)\) on every actual head away from one, and at one by
\(Q(1)\ne0\) and the genuine relation (the raw marker is at zero).
The actual grade-five contrast \(X(P-w)\), cleared on \(\chi\),
has nonzero model. Its first mismatch is a true offmask dormant
at an omitted nonzero root of \(L\), so strictness gives
\(J[XP]=0\) there. This is the checked fixed Gauss contradiction.

Thus the stable branch is fully excluded. The companion verifies
small exact rank, factor and guard budgets. The only scalar gate
reused is the published characteristic-zero fixed Gauss check
plus the established positive and leakage gates. This is a written
tableau proof, not a new whole-tableau Lean theorem.
