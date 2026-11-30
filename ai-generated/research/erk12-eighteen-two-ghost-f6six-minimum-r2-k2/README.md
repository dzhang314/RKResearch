# Minimum-backward rank-two ingress with both literal ghosts

**Scope.** Work over the reals at strict ERK order twelve and width
eighteen, with exactly two zero output weights, noninvariant \(f_6=6\),
one-escape parameter \(r=2\), and \(k=2\), so both literal
internal ghost axes belong to \(F_5\).
Assume the minimum actual backward rank \(\dim L_5=4\).
This packet excludes \(f_4=3\) and, when \(E_8\) is tight,
a living mask of size three or a nonterminal living mask.
The remaining alternatives are stated exactly below.
It does not prove the general aligned two-zero exit.

Use grade equal to rooted size minus one, \(c=A1\),
\(B=\operatorname{diag}(b)\), \(Y=I-C\),
\(G=\ker B\), \(d=Ac-c^2/2\), \(h=2bYA-bY^2\).
The [two-ghost rank split](../erk12-eighteen-two-ghost-f6six-ingress/README.md)
and the genuine
[minimum backward orbit](../erk12-eighteen-two-ghost-f6six-minimum-backward/README.md#1-minimum-rank-fixes-the-backward-orbit)
give
\[
\begin{split}
 U&\supset G,\quad \dim U=3,\quad \dim BU=1,\quad
 F_5=U+wP_1,quad F_6=U+wP_2,\\
 W&=\operatorname{Ann}(E_6),\quad \dim W=5,
       \qquad W\text{ not clock invariant},\\
 bA&=bY,\quad c_{18}=1,\qquad
 L_j=hP_{j-2}(c),\quad \dim L_j=j-1 \quad(2\le j\le5).
\end{split}
\]
The pure flag has \(F_3\subset U\) by its two consecutive clock
marks through \(F_5\), and \(F_4\subset U+\mathbb Rw\) by its
one clock mark. Thus \(f_4=3\) or 4. If \(f_4=4\), that last
inclusion is equality. If \(f_4=3\), strict pure growth gives
\(f_3=2\), and the outgoing grade-three Hermite gain rules out
invariance of \(F_3\). Its two clock rooms already span the
three-dimensional \(U\), so \(F_4=U\) in that case as well.
Let \(P_a\) denote polynomials through degree \(a\), and
\(\mathcal E_j=E_6+\cdots+C^{j-6}E_6\).

## 1. The exact grade-seven room exists at minimum rank

The line \(BU\) is an actual same-clock eigenline since \(U\)
is invariant and the two literal ghost axes form its kernel under
\(B\). It kills \(E_7\) by the actual grade-four product.
It is disjoint from \(L_4=hP_2\): on the at-least-four distinct
\(h\) labels a degree-two multiplier cannot isolate one.
Thus the actual \(\dim E_7\le14\), and strict growth plus
noninvariance of \(W\) show
\[
               E_7=\mathcal E_7,\quad \dim E_7=14,\qquad
             \operatorname{Ann}(E_7)=BU+hP_2 .
\]
If \(h\) used only four labels, all of \(L_5=hP_3\) would be
invariant, would annihilate \(\mathcal E_7\), and thus would
equal the last rank-four annihilator. The paid outgoing backward
Hermite gain at grade four would put at least two new directions in
the rank-five \(W\), impossible. Hence \(h\) has at least five
active labels and \(BU\) is disjoint even from \(L_5\).
In particular
\[
       W=BU+hP_3,qquad
       \operatorname{Ann}(\mathcal E_8)=BU+hP_1,qquad
       \operatorname{Ann}(\mathcal E_9)=BU+\mathbb R h.           \tag{1}
\]
For the last two equalities, work modulo the invariant line
\(BU\). There are at least five effective \(h\) labels there:
if there were at most four, degree three would separate them
all and make \(W\) invariant again. Polynomial degree comparison
of the consecutive true clock marks then gives exactly the
displayed conditions. Thus the two comparison ranks are 15 and 16.
This does **not** yet equate actual \(E_8\) with \(\mathcal E_8\).

At \(\mathcal E_7=P_7(c)+U+wP_3\) the single formal relation
has scalar part \(XP_*\), where \(P_*=J_5\) or
\(P_*=J_6+\tau J_5\) up to constant, for the fixed \(X\,dX\)
Jacobi polynomials \(J_i\). Its scalar part is nonzero because
there are at least four effective forward head labels.
The original origin anchor and five ordinary moments are paid.
Its first and second shifts exhaust the formal relations in
the subsequent comparison rooms by their distinct scalar leading
degrees and the measured ranks (1). In particular the
one-shift grade-seven leakage works at the actual \(E_7\), even
if actual \(E_8\) is larger: the input grade is seven and only
its clock comparison uses \(\mathcal E_8\).

If \(f_4=3\), \(F_4=U=F_3+CF_3\). The already checked
[one-line three-mask primitive](../erk12-eighteen-two-ghost-f6six-full-backward/README.md#2-tight-band-exits-and-the-remaining-literal-pairs)
applies with exactly this tight \(E_7\) and measured comparison.
Briefly, localized products use the grade-three lift on one
clock and the one-shift scalar leakage, making \(U\) three
uniform masks; the true offmask quadratic, cubic and quartic
tests confine the remaining clocks to zero and one nonzero
ordinary label. At most five total numerical labels cannot
integrate the ordinary degree-eleven rule, by the positive
square of their label hull. This excludes \(f_4=3\) without
any tightness premise on true \(E_8\).

## 2. Tight grade eight forces the one living pair to contain terminal

Now \(f_4=4\). If \(BF_3\ne0\), it is the line \(BU\) and
kills the actual \(E_8\), independently of \(L_3=hP_1\).
Thus \(\dim E_8=15\) and \(E_8=\mathcal E_8\).
Whenever this tightness holds, the grade-eight localized
product proof from the same small-core packet applies with
(1). The invariant core is the two literal raw ghost axes
plus one uniform living mask. Its size is at least two by
its zero ordinary weight pool, and at most two:
a larger mask gives two localized contrasts already exhausting
\(\operatorname{Ann}(\mathcal E_9)\) of rank two, whereas its
actual \(h\) has at least five labels. So it is an opposite
pair, with contrast \(\sigma\) spanning \(BU\);
gauge \(w\) to zero on the masks.

No two different physical living rows off that pair can have
the same \((c,w)\) feature. Any such contrast is localized
and annihilates \(\mathcal E_9\) by its comparison
representation. In (1), an offmask supported nonzero row
would be proportional to \(h\) offmask, which has at least
four clocks and cannot be localized to one. Thus there are
fourteen distinct living offmask features.

If terminal is outside the pair, \(h_{18}=0\) by actual
alignment and strictness and \(\sigma_{18}=0\).
Equation (1) forces \(e_{18}\in E_6\). Its model \(XD_5\)
and the genuine square gauge
\(w^2=H(c)+u+wT(c)\) follow by the exact
[marker calculation](../erk12-eighteen-two-ghost-f6six-nonaligned-r2-contrasts/README.md#2-the-actual-clock-one-literal-marker-and-the-square-algebra),
with \(H=\zeta X(1-X)D_4\ne0\).
In particular the other thirteen offmask features satisfy
\(XD_5=wQ,\deg Q\le2\). For \(Q=0\) there are at most twelve
features across six roots. Otherwise the degree-twelve
eliminant is nonzero by the fixed \(D_5,D_4\) coprimeness:
a common root has twice the multiplicity budget for its
two possible amplitudes, all others at most one.
There cannot be thirteen actual features. Hence terminal
is in the living pair, at clock one.

In that case \(h\) is zero on both members, because it
kills their indicator and vanishes at terminal.
Also \((bA)_{17}\ne0\) by the actual weighted order-eleven
floor, so row 17 is living and outside the same clock-one
pair. Its reflected clock \(t\ne0\) and
\(h_{17}=-b_{17}t^2\ne0\). Now
\[
                   Bw=hR_2(c),\qquad \sigma A=hS_2(c),
                          \qquad \deg R_2,\deg S_2\le2 .
\]
For the first use the actual \(Bw\in\operatorname{Ann}(E_7)\)
and its zero terminal read, eliminating the \(\sigma\) component.
For the second use \(\sigma\in\operatorname{Ann}(E_8)\) from
the genuine tightness, so \(\sigma A\in\operatorname{Ann}(E_7)\);
its terminal read is zero by strictness.
All these rows are zero at both ghosts and the two mask
coordinates.

On the genuine offmask living reverse, divide by the actual
weights, write \(y=1-c\) and \(z=h/b\). Its retained matrix
\(M\) has
\[
        M1=y+z\widetilde S_2(y),\qquad
        My^j=y^{j+1}/(j+1)+zA_{j-1}(y)\quad(1\le j\le4),
                    \quad \deg A_{j-1}\le j-1,
\]
where \(\widetilde S_2\) is a scalar multiple and reflection
of \(S_2\). The first uses exact \(bA=bY\) and removal of the
zero-total clock-one mask whose ordinary donor coefficient
vector is proportional to \(\sigma\). For \(j\ge1\) its
reflected donor reads are already zero. Both genuine ghosts
have zero ordinary weight and zero higher row inputs.
The actual advances of \(z\) and \((y-t)z\) are \(z\) times
polynomials of degrees at most one and two, from the
actual \(hA,h(Y-t)A\) rows. This is a tight useful reverse
model, not an assertion of ordinary rooted reverse order.
The terminal-pair case is not closed here.

If \(E_8\) is not tight, its rank is sixteen by minimum
backward rank, and necessarily \(BF_3=0\), \(F_3=G\).
Indeed \(F_3\subset U\), \(f_3\ge2\), and an additional
pure direction in \(G\) is impossible.
Then the ghosts are physical 2 and 3: \(d_2\ne0\) by
nonduplication of the strict origin, and if physical 3
were living, \((Ad)_3=0\) gives \(A_{32}=0\); then \(d_3=0\)
forces zero clock and a literal origin copy.
This is the other exact remaining minimum \(r=2\) chart.

The companion module checks the small rank/count arithmetic;
all RK flag and primitive deductions above are mathematical.
