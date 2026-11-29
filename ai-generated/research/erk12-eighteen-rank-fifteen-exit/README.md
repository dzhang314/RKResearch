# All-live eighteen-stage ERK12 must have full rank sixteen at grade eight

**Scope.** For a strict real width-eighteen tableau of ordinary
rooted order at least twelve with all \(b_i\ne0\),
\[
 bA=bY,\qquad \dim L_5=5,\qquad h\in K^\times Bd,\qquad
 \dim E_8=16,\qquad L_3=BF_3=\operatorname{Ann}(E_8).
\]
In particular \(f_3=2\). This does not exclude the resulting
rank-sixteen aligned case or any tableau with zero weights.

We use the notation and reviewed entries of the
[unaligned-backward packet](../erk12-eighteen-unaligned-backward/README.md).
That packet supplies the first three conclusions above and excludes
\(f_4=4\) when \(\dim E_8=15\). In this note we exclude the other
case \(f_4=3,\ \dim E_8=15\). The same spectral and numerical proof
works for any all-live case satisfying the exact ingress flags there;
it does not use the alignment \(h\parallel Bd\) once those flags
have been established.

## 1. The measured narrow \(C\)-band

By strict numerical growth, \(E_6,E_7,E_8\) have exactly dimensions
\(13,14,15\). The same paid outgoing Hermite comparisons on the full
annihilators make these three rooms noninvariant (the proof uses only
these three adjacent dimensions). Write
\[
  F_5=U+wP_{r-1},\quad F_6=U+wP_r,\quad 2\le r\le 4
\]
as in the previous packets. Then
\[
           E_j=P_j(c)+U+wP_{j+r-6}(c)\quad(6\le j\le 8).
\]
The actual comparison room at the next step is \(E_8+CE_8\), not
a claim that the full \(E_9\) has rank sixteen. The origin relation
from \(Ce_1=0\) gives three independent formal relations at
this step, whereas noninvariance of \(E_8\) gives the lower rank
sixteen. Thus \(E_8+CE_8\) is exactly the rank-sixteen bank
\(P_9(c)+U+wP_{r+3}(c)\), with those three relations as its
entire kernel. In particular at least \(r+4\) head labels are
effective. The exact grade-eight three-shift comparison and
origin-pencil test of the
[tight-reverse packet](../erk12-eighteen-tight-reverse-all-live/README.md)
therefore apply, regardless of \(\dim E_9\).
Every such grade-eight comparison uses genuinely paid rooted
columns and the actual fixed origin pair \(e_1\in E_6\).
We recall the scalar end of that test: if \(P\mid P_*\), where
\(P_*\) is the actual degree-five or degree-six origin model,
and \(\deg P\le3\), its two primitives at a nonzero omitted
root \(x\) of \(P_*\) cannot both vanish:
\[
                          J[XP](x)=J[X^2P](x)=0.                    \tag{1}
\]

As before \(d\ne0\); otherwise physical row 2 has clock zero
and can be merged into the origin, contradicting the stage floor.
If \(r=4\) and \(d\) has a nonzero head coefficient, the existing
[quadratic-head exit](../erk12-eighteen-tight-reverse-all-live/README.md#1-the-original-quadratic-defect-is-itself-a-head)
excludes it using the genuine terminal marker \(e_{18}\in E_6\).
For \(r\le3\) the three paid shifts of \(d\) already force \(d\in U\).
So it suffices to assume \(d\in U\).

## 2. Three invariant modes close even without fitting a polynomial head

For \(r=2\), \(F_3\subset U\) by its two clock shifts.
Strictness and the \(f_4=3\) cap give \(f_3=2\), and the outgoing
Hermite gain makes \(F_3\) noninvariant, so \(F_4=F_3+CF_3=U\).
The localization and algebra proof in §4 of the previous packet
uses only the grade-eight comparison bank: if \(u\in U\) has one
label and \(z\in U\), all \(C\)-shifts of \(uz\) have grade eight.
With scalar leakage removed, a head polynomial of degree at most
four cannot isolate one out of at least six effective labels.
Thus \(uz\in U\). Finite coordinate interpolation makes \(U\)
the span of three genuine disjoint masks, at most three
numerical labels. The grade-four pure errors vanish off
these masks, and the three actual masked column sums there
annihilate the fixed two-dimensional \(F_3\), hence lie on
one line. The three-moment calibration in that same proof gives
at most two off-mask clocks (zero and at most one nonzero).
The ordinary scalar Gram requires at least six, contradiction.
No assumption on individual weight signs is present.

## 3. One or two invariant modes: a mixed cubic fit

For \(r=3,4\), \(U\) has at most two dimensions. If \(d\)
uses two dirty labels, \(F_3=\langle d,Cd\rangle\)
is invariant, and the outgoing degree-three Hermite gain
contradicts \(f_4=3\). Thus \(d\) has exactly one dirty label.
With \(F_3=\langle d,Ad\rangle\) noninvariant,
\(v=Ad\) must escape \(U\): otherwise \(F_3\subset U\)
would already equal the invariant two-dimensional core
(the one-dimensional case is immediate).
The actual \(F_4=\langle d,v,Cv\rangle\) intersects \(U\)
only in \(Kd\), by independence of the first two head
powers. Also \(d^2\in F_4\) is localized, so its degree-at-most
\(r-2\) projected head cannot isolate a label. Consequently
\(d^2\in Kd\): the actual \(d\) is uniform there.
We can equivalently normalize \(d\) to its support
indicator and \(v\) to its actual \(A\) image.

For a localized \(u\in U\), \(vu\) and every \(C\)-shift of
it stay through grade eight (use the degree-three \(v\)
and the invariant grade-five \(u\)). For
\(vw,C(vw),\ldots,C^{r-1}(vw)\) all are likewise actually
paid through eight, by shifting the grade-five head bank.
Use the measured grade-eight comparison. The localized
products lie in \(U\) because a degree \(r+2\) head cannot
isolate one of at least \(r+4\) effective labels. Thus \(U\)
is preserved by the true multiplier \(\operatorname{diag}(v)\),
as well as by \(C\). Choose a complement and head gauge on
each joint physical block of \((c_i,v_i)\).
These two diagonal operators preserve that complement.
On it the scalar-leakage-free expressions for the \(r\)
shifts of \(vw\), with coefficients of degree at most \(r+2\),
compare successively on the at least \(r+4\) marks.
They yield the numerical equality
\[
                      vw=P(c)w,\qquad \deg P\le3 .
\]
The actual grade-three \(v\) has \(v=u_v+w R(c)\),
\(\deg R\le r-3\), \(R\ne0\), since its two clock shifts
belong to \(F_5\). In particular \(P\ne0\): otherwise on
every block where \(w\) is effective, \(v_B=0\), making
\(R(c_B)=0\) there by the quotient identity for \(v\).

Write the actual origin pair as
\[
                   e_1=P_*(c)+u_* -wQ(c),\qquad \deg Q\le r .
\]
For any effective joint block \(B_0\) with \(v_{B_0}=P(c_{B_0})\),
quotient by the local core \(U_{B_0}\).
If \(P(c_{B_0})\ne0\), it cannot contain physical origin:
the true \(v_1=0\). Thus
\[
     P(c_{B_0})[1_{B_0}]=R(c_{B_0})[w_{B_0}],\qquad
     P_*(c_{B_0})[1_{B_0}]=Q(c_{B_0})[w_{B_0}].
\]
At an effective block where \(P(c_{B_0})=0\) the first equality
still gives \(R(c_{B_0})=0\), independent of the physical-origin
correction in the second equation. Therefore \(P_*R=PQ\)
by comparing degrees at most \(r+3\) on at least \(r+4\)
distinct effective labels. There is no division at a
shared zero.

If \(R\) is constant, or if its possible root does not
root \(P\), or if it also roots \(Q\), then \(P\mid P_*\).
Keep the original \(f=v\) and the polynomial \(P\).
The only remaining case is affine \(R\mid P\) with
\(R\nmid Q\). Put \(W=P/R\), so \(P_*=WQ\) and
\(\deg W\le2\). Take \(f=w\) and use \(W\) in place of \(P\).
On every nonzero-clock effective block, \(w=W(c)\,1\)
modulo \(U\): for \(R(c)\ne0\) this is the first quotient
equation, and when \(R(c)=0\), \(Q(c)\ne0\) and the origin
is physically absent, so it follows from the origin
equation. No condition at clock zero is needed for this
choice of \(f\), which is only used with positive clock powers.
For both choices write the final polynomial as \(P_f\mid P_*\).

## 4. Actual first-prefix test of the fitted factor

Consider the numerical contrast \(C(P_f(c)-f)\).
Its nonzero scalar model \(XP_f\) through grade five
implies it cannot numerically be in \(U\).
Modulo \(U\), its possible nonzero blocks are only
nonzero-clock joint blocks with \(w=0\): this is already
shown for the choice \(f=w\), and for \(f=v\) it follows
from the exact equality \(vw=P(c)w\). On each such
detection block the class \([1]\) is nonzero, so the
actual origin profile gives \(P_*(x)=0\); and its clock
\(x\ne0\) is omitted from \(P_f\). For \(f=v\), indeed
\(w=0\) implies \(v_B1_B\in U_B\), forcing \(v_B=0\)
if \([1]\ne0\). This keeps all repeated actual clocks
and all different joint blocks at a single clock.

Choose the first physical prefix whose restriction of
this contrast is not in the restriction of \(U\).
Since \(U\) splits across the joint blocks, there is a
row detector supported on the offending block up to
and including the first new coordinate, killing the
restriction of \(U\) but not the constant vector there.
Normalize that constant read to one. One actual member
of \(U\) corrects all preceding coordinates, because
the preceding prefix was in its restriction. The
same correction multiplied by \(C\) works for the
once-more-shifted contrast. Both input pairs have
grade at most five: for \(f=v\) this is its true grade
three, and for \(f=w\) both \(Cw,C^2w\in F_5\).
The correction is grade five, independent of the
shape of full \(E_9\) or \(E_{10}\).

At the detector, strict advancement of either corrected
input is zero. The detector kills all of \(F_6\),
since \(w=0\) on its block and it kills \(U\).
Hence those genuine advances give
\(J[XP_f](x)=J[X^2P_f](x)=0\).
This is the forbidden omitted-root gate (1).
It completes the rank-fifteen exit.

Finally \(\dim E_8\le16\) by \(BF_3\) orthogonality
and \(f_3\ge2\); its rank is therefore exactly sixteen.
Both this forward row space and \(L_3\) have dimension at
least two, so \(L_3=BF_3=\operatorname{Ann}(E_8)\).
This also makes \(E_9\) exactly rank seventeen by strict
growth and the common quadratic row, and \(E_{10}\)
exactly rank eighteen by genuine numerical growth, but
does not assert a \(C\)-generated grade-ten room.
All new deductions are written and use the existing
exact scalar gate; no new native Lean theorem is claimed.
