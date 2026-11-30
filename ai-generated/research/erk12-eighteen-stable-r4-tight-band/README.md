# A stable one-dimensional raw core cannot support a tight ERK12 rank-four head

**Result.** Let a strict real width-eighteen order-twelve ERK tableau
have \(f_5=5,\ f_6=6\), a length-four one-escape head, and
\(U=F_5\cap\ker B=F_6\cap\ker B\) of dimension one. Write
\(\mathcal E_j=E_6+\cdots+C^{j-6}E_6\) for the actual
clock-generated comparison banks. It is impossible that
\[
 \dim\mathcal E_7=14,\quad \dim\mathcal E_8=15,\quad
 \dim\mathcal E_9=16,\qquad E_8=\mathcal E_8 .
\]
In particular this closes the final nonaligned exactly-three-zero
case and the aligned full-backward \(\dim L_3=3\) subcase here.
The quadratic defect is entirely raw even without that tightness.
No bound on the raw mask size, numerical clock separation, or
individual sign assumption is made. This is not an unrestricted
width-eighteen exclusion.

Grades equal rooted sizes minus one. \(E_j,F_j,L_j\) denote the
genuine numerical, pure and adjoint banks; \(C=\operatorname{diag}(c)\),
\(B=\operatorname{diag}(b)\), \(Y=I-C\), and \(P_j\) denotes scalar
polynomials of degree at most \(j\). The actual form is
\[
          F_5=U+wP_3,\qquad F_6=U+wP_4,\quad CU\subset U,
                   \quad BU=0 .
\]
There are at least six effective actual head labels modulo \(U\)
by noninvariance of \(F_6\). The quadratic \(d=Ac-c^2/2\)
has its first three true clock shifts in \(F_5\), so its projected
head is constant. The possible quartic ranks are three and four,
with \(F_4\subset U+wP_2\) by its first clock mark.

## 1. An actual visible quadratic is impossible before the tightness assumption

Suppose \(d\notin U\), gauge the head by \(d\), and write its
true square \(d^2=u_0+dP(c)\), with \(P\in P_2\).
This polynomial is nonzero: on the living rows \(d\) has
nonzero head since \(\dim BF_5=4\), and \(U\) is raw.

If \(f_4=4\), the independent \(U+dP_2\) is the actual \(F_4\).
Then \(dU\subset H_6=U\) by its genuinely grade-six products
supported on ghosts. On the joint blocks of the actual two
diagonals \(c,d\), choose a complement to \(U\) and take the
head part \(w=d-u_d\) in it. Projection of the square now gives
\(dw=wP(c)\): both multiplication by \(d\) and clock multiplication
preserve this complement. Thus \(d=P(c)\) on every joint block
with nonzero head and \(d\) is local \(U\) on the other blocks.
The true anchored scalar contrast \(X(P-d)\) gives a first
physical prefix not clearable by \(U\) by grade-five separation.
Its failed block is dormant, at a nonzero clock \(x\), and
has a detector killing local \(U\) with nonzero constant read.
Choose one genuine \(U\) correction clearing all its strict
predecessors. The first and second clock marks of this same
correction belong to \(U\); all three inputs fit grade five
(\(d\) is grade two and \(\deg P\le2\)). Their strict outputs
are zero on the detected prefix, where the detector kills
actual \(F_6\). So all three primitives \(J[X^jP](x)\) for
\(j=1,2,3\) vanish. After scaling \(X=xT\), the positive
fixed quadratic Gram for \(T\,dT\) makes \(P=0\), impossible.

If \(f_4=3\), its genuine \(d,Cd,C^2d\) span \(F_4\);
hence \(d^2=dP(c)\) exactly and no \(U\) term occurs.
At the first nonzero actual read of \(X(P-d)\) we have \(d=0\)
and a nonzero clock. If that clock is not the core clock
\(\theta\), all true \(F_6\) reads there vanish since \(U\)
is supported at \(\theta\); the same three exact primitives
contradict the quadratic Gram, with no core correction.
If it is \(\theta\), the first advance is genuinely in
\(E_4=P_4+F_4\), and \(F_4=dP_2\) is zero there. This pays
the exact early \(J[XP](\theta)=0\).
Use the two inputs \(X(X-\theta)(P-d)\) and
\(X^2(X-\theta)(P-d)\) at their first common possible
mismatch, the first nonzero of the former. Its nonzero
scalar model guarantees it exists. It is at a nonzero
clock \(x\ne\theta\), with \(d=0\), and there is no actual
raw contribution from the whole \(\theta\)-fibre.
The true grade-six pure read vanishes there. We obtain
\(J[X(X-\theta)P](x)=J[X^2(X-\theta)P](x)=0\).
These are exactly the
[positive-quartic gate](../erk12-eighteen-two-ghost-f6six-noninv-r4/README.md#2-the-actual-quadratic-is-invisible-and-uniform-on-its-ghost-support):
after scaling by \(x\), its determinant is nonzero by the
explicit sum of squares for
\(150a^4-420a^3+435a^2-200a+36\), \(a=\theta/x\).
Thus \(d\in U\) without a tight-band hypothesis.

The actual \(d_2=-c_2^2/2\ne0\) (otherwise physical 2 is a
literal origin duplicate). Its square is in the raw line
\(H_4\subset U\), so all nonzero coordinates of \(d\) are
equal. Scale to the actual literal indicator \(\chi=d/d_2\)
of its full raw support. This support is at a single clock
\(\theta=c_2\), may include any number of same-clock raw peers,
and excludes physical origin. No assertion about a sole
literal raw axis is used.

## 2. Exact tight-band fit and two Jacobi primitives

Assume the tight comparison of the result. The first
formal kernel on \(\mathcal E_7\) gives, with genuine grade-seven
pure terms,
\[
 F(c)=u_0+wQ(c),\quad F=XP_*,\quad
 \deg Q\le5,\quad P_*\sim J_5\ \text{or}\ J_6+\tau J_5 .
\]
Here \(J_i\) are monic orthogonal polynomials for \(X\,dX\).
As in the
[one-core numerical first-relation proof](../erk12-eighteen-sole-ghost-r4-complete/README.md#1-a-numerical-first-relation-is-enough-even-without-the-origin-axis),
the initial six effective head labels ensure the first
scalar part is nonzero, with originally anchored five
moments. Its next two shifts exhaust the formal kernels
at eight and nine. In particular there are at least eight
effective head labels at the comparison through nine.

There are in fact at least **nine living head labels**.
The first and square head moments \(bwP_9=bw^2P_7=0\) are
paid by \(w,Cw,C^2w,C^3w\in F_5\) (for a square use up to
three shifts on each factor and one exterior mark).
With at most eight living head labels both pools vanish
separately. Each localized nonzero \(Bw\) would then
annihilate actual \(E_6=P_6+U+wP_4\), since \(BU=0\), and
its localization makes it annihilate every \(C\)-advance
of \(E_6\), including \(\mathcal E_9\). The rank of \(BF_5\)
is four so at least four living head labels are present;
their independent annihilators exceed the available two.
This proof does not need \(BF_5\) to be the entire living
part of \(W\) or \(\mathcal E_9=E_9\).

The true \(\chi w\) and its first two clock shifts are
through grade seven, by shifting \(\chi\) at its sole clock
inside the true quadratic line. The established three-shift
grade-eight leakage test in the cited one-core comparison
puts \(\chi w\) in \(U+wP_6\); locality on at least eight
effective labels forces its head coefficient zero.
Therefore \(w\) is uniform on the **whole** actual raw mask
\(\chi\) and can be cleared there. This gauge does not alter
any other raw or living reads. Physical 3 cannot belong to
the mask: \(d_3=d_2,c_3=c_2\) there would give \(A_{32}=0\)
and a literal duplicate of physical 2. The true \(v=A\chi\)
has \(v_3=A_{32}\ne0\), since otherwise physical 3, off the
mask with \(d_3=0\), would be a literal origin duplicate.
Also \(\chi v\in F_5\cap G=U\) and its read at physical 2
is zero, so \(v\) vanishes on the full mask.
Thus the actual cubic has form \(v=wR(c)\), \(R\ne0\) affine
at most.

All four products \(vwC^j\), \(0\le j\le3\), are genuinely
through grade eight. The same three-shift leakage comparison
first eliminates scalar leakage in the initial three, and
then in the final shifted product. Their \(U\) terms are
zero by the full mask gauge. Comparing successive degree-six
head factors on at least eight effective labels gives
\[
               vw=wG_*(c),\quad \deg G_*\le3 .
\]
So \(v=G_*(c)\) on **every** actual nonzero head, including
any raw exterior head. On at least nine living head labels
combine with \(F=wQ\) to get \(FR=G_*Q\) polynomially
(degree at most eight). Hence there exists a nonzero factor
\(P\mid F\), \(\deg P\le3\), fitted on all heads by a
genuine read \(v\) or \(w\). Explicitly take \(P=G_*\)
with \(v\) if \(R\) is constant, \(R\nmid G_*\), or \(R\mid Q\).
Otherwise \(R\) is affine, take \(P=G_*/R\) with \(w\).
Its root of \(R\) is not a root of \(Q\), so the exact
actual relation for \(F\) gives the fit also there.
Both candidate reads and their first two marks are true
through grade five.

Clear the actual raw mask \(\chi\) from both anchored contrasts
as in the cited one-core proof. If \(P(0)\ne0\) the first
model is \(XP\); otherwise it is \(P\), with a factor \(X\)
already. The second contrast is its first clock mark.
The first genuinely nonzero read is off mask and off head,
at a nonzero omitted root of \(P_*\); all of \(F_6\) vanish
there. The two exact primitive requirements contradict the
[checked Jacobi factor gate](../erk12-eighteen-tight-reverse-all-live/README.md#two-paid-primitives-of-an-actual-factor-of-the-origin-model).
Neither predecessor clearance nor a fitted exterior head
requires a nonzero output weight.

For nonalignment the exact backward ranks and noninvariant
advances earn all the comparison guards. For the stated
aligned full-backward corollary, \(\dim L_3=3\) forces
\(\dim L_4=4\); the true \(E_7,E_8\) are tight at 14,15 by
the same gains. The actual first relation and its shifts
cap \(\mathcal E_9\) at 16, and noninvariant \(L_3\)
gives its sixteenth comparison direction. This last argument
does not claim true \(E_9=16\) in the aligned case.
Combining with the
[one-pure stability packet](../erk12-eighteen-three-zero-k1-stability/README.md)
now excludes **every first-nonaligned exactly-three-zero case**,
with other pure-rank branches treated in their separate packets.

The stock module checks the new head-label and grade
budgets. The exact scalar positive and Jacobi tests are
the existing checked gates; the actual tableau deductions
are written rather than a new native Lean theorem.
