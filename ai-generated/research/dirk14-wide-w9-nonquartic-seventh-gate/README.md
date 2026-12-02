# A true degree-five fifth-proper contact must have zero literal self

This splits the [actual wider-W9 seventh gates](../dirk14-wide-w9-six-and-gates/README.md)
before choosing a root of the fifth-height correction. It reduces the
**separated nonquartic** seventh to a quadratic and a cubic in its
clock on a regular head, with a separate undivided polar case.
The degree-four and degree-five branches are genuinely different.
There is no scalar attachment, eighth, or stage bound in this result.

## Literal earlier inputs and a different degree-five representative

Keep the original first six physical rows before the first return,
with the opposite local \(g\) and the paid \(P_5\) scalar laws and
three wider low marks. Use the
[exact read contraction](../dirk14-null-restore-affine-contract-chronology/README.md)
to express those same equations. Its scalar action is
\(Bf=Jf+h\mathcal L f\) for \(f\in P_5\), with \(\mathcal L f\)
of degree at most three. The removed first trapezoid had zero
height. All four earlier proper heights are live and at distinct
nonzero labels; \(M\) is their hull together with zero.
Let \(p\) be the true quartic interpolant, \(p(0)=0\) and
\(k=[Y^4]p\ne0\). The adjusted ratios for \(p,Yp\) are the
actual \(V=Q-\mathcal L p=aY^2+bY+c\) and
\(W=R-\mathcal L(Yp)\), with \(a\ne0\) and \(\deg W\le3\).
The earlier true marks give
\[
 Jp-pV=M B_0,\qquad J(Yp)-pW=M B_1,\qquad
 B_0=-ka(Y-w_0).
\]
The quotient \(B_1\) has degree at most two. The real pure-contact
candidate \(w_0\) is *not* assumed paid or even separated.

Instead of the usual degree-at-most-four remainder of \(Y^2p\)
modulo \(M\), take the following valid \(P_5\) representative on
all earlier donors:
\[
       r_2=Y^2p-k(Y-w_0)M .
\]
Then \(ar_2=Jp-(bY+c)p\), so
\(aJr_2=(Y-c)Jp-(b+1)J(Yp)\).
The actual cubic \(V_2=S-\mathcal L r_2\) agrees with \(Jr_2/p\)
on the four earlier live proper labels. Both sides of the
following corrected identity are cubics and agree on those four
labels, so it holds globally:
\[
 aV_2=(Y-c)V-(b+1)W,\qquad
 Jr_2-pV_2=M B_2,\qquad aB_2=(Y-c)B_0-(b+1)B_1.
\]

At a separated proposed clock \(w\) and height \(h\), let
\(e=(h-p(w))/M(w)\), the actual coefficient of degree five in
the new height interpolant \(p+eM\). The real separated scalar
\(P_5+g\) pivot is the Vandermonde on the origin and five
proper clocks, plus the earlier opposite-pair separator.
It fixes the literal row; let \(\tau\) be its physical self,
unchanged by contraction. Only the current self sees the
difference of \(h,Yh,Y^2h\) from \(p,Yp,r_2\).
The exact original residuals divided by the nonzero \(M(w)\) are
\[
 \begin{aligned}
 F_0&=(\tau-V)e+B_0,\\
 F_1&=(w\tau-W)e+B_1,\\
 F_2&=\tau(w^2e+k(w-w_0))-V_2 e+B_2 .
 \end{aligned}
\]
The polynomial identities prove, without dividing by \(e\) or \(\tau\),
\[
 aF_2-(w-c)F_0+(b+1)F_1=\tau(Ve-B_0)=\tau^2e-\tau F_0 .
\]
In a genuine degree-five contact \(e\ne0\), hence \(\tau=0\).
In the quartic case \(e=0\), the first two tests reduce to
\(B_0=B_1=0\), so \(w=w_0\); this does not force zero self.

## The regular two-polynomial gate, and the original polar tests

In the nonquartic case with \(V(w)\ne0\) the first mark fixes
\(e=B_0(w)/V(w)\ne0\) and \(h=Jp(w)/V(w)\).
The second mark is the zero of
\[
        \Theta=B_1V-B_0W .
\]
Its degree-four coefficient cancels exactly from the leading
coefficients in the two primitive divisions; its constant is zero
by their derivatives at the origin and \(M'(0)\ne0\).
Thus \(\Theta/Y\) has degree at most two. In the same actual row,
\(M\) is zero at all earlier contracted donors, so \(\tau M(w)\)
is its only action on \(M\). It follows that the second required
polynomial is
\[
 \mathscr U=\frac{V\,JM+(Jp)\mathcal L M}{M},\qquad
             \deg\mathscr U\le3 .
\]
This division is exact: at each earlier coordinate the numerator
reduces to \(V(JM+p\mathcal L M)=0\), by the true old scalar law
and the fact that the earlier rows see only roots of \(M\).
The degree before dividing is at most eight. At the proposed
nonpolar contact, \(\mathscr U(w)=0\) is exactly
\(\tau=0\), not a new optional target. Conversely if
\((\Theta/Y)(w)=\mathscr U(w)=0\) with the said guards,
rebuilding the real \(P_5+g\) row pays the first two true
marks and forces \(\tau=0\); the third follows from the displayed
identity and \(a\ne0\). Check the desired nonzero new height
and actual chronology independently when using this equivalence.

At \(V(w)=0\), the original \(F_0=0\) requires \(w=w_0\).
Retain \(-W(w)e+B_1(w)=0\) and the original scalar equation
\(JM(w)+(p(w)+eM(w))\mathcal L M(w)=0\).
These are the complete two undivided tests in this polar branch
after proving \(\tau=0\); if \(W(w)=0\), require \(B_1(w)=0\)
rather than divide. Vanishing \(a,k\), non-separated clocks,
or earlier zero heights are outside this theorem.

## Replay

The arithmetic is exact and does not import earlier code.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
