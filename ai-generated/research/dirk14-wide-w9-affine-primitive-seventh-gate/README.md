# The affine primitive-ratio branch has a separate two-quadratic seventh gate

This is the \(a=[Y^2]V=0\) branch left out of the
[nonquartic seventh split](../dirk14-wide-w9-nonquartic-seventh-gate/README.md).
Here \(V=Q-\mathcal L p\) is affine, although the actual
physical \(Q=Ah/h\) may still be quadratic. It does not
use an affine physical \(Q\), nor assert a seventh or eighth
is realizable on this branch.

Keep the actual first six physical rows before the first return,
as in the [wider low frame](../dirk14-wide-w9-six-and-gates/README.md).
After the proved local-\(g\) read contraction, the earlier
numerical donors are zero and four live distinct proper labels.
Keep the paid \(P_5\) scalar and three true mark equations writable
as \(Bf=Jf+h\mathcal L f\), with \(\mathcal L f\) of degree at most
three. Let \(p\) interpolate their effective heights, with \(p(0)=0\),
\(k=[Y^4]p\ne0\), and \(M\) their degree-five hull.
The first two true fits in \(P_5\) are
\[
 Jp-pV=B_0M,\qquad J(Yp)-pW=B_1M,\qquad
 V=bY+c,\qquad \deg W\le3 .
\]
Here \(V=Q-\mathcal L p,\ W=R-\mathcal L(Yp)\),
\(B_0=k(1/5-b)\) is constant, and \(B_1\) is at most quadratic.

## The scalar hull is paid by the first two original marks

First assume \(B_0\ne0\). Integrating the first primitive identity,
and using \(J^2p=YJp-J(Yp)\), gives
\[
 B_0 JM=(Y-c)Jp-(b+1)J(Yp).
\]
Put \(K=\mathcal L M\), a cubic. On each earlier proper coordinate
\(JM+pK=0\) because its true chronological row acts only on earlier
roots of \(M\). Compare the four cubic evaluations after dividing
by their already live \(p\) values:
\[
                 B_0 K=-(Y-c)V+(b+1)W .
\]
For a separated new clock \(w\) let \(e=(h-p(w))/M(w)\)
and \(\tau\) be its original self. Chronology gives \(BM(w)=\tau M(w)\).
If the two first original marks are paid, the only current
representative discrepancies are \(\tau e M(w)\) and
\(w\tau e M(w)\). Thus
\[
 E=hV-Jp=\tau eM(w),\qquad
 F=hW-J(Yp)=w\tau eM(w).
\]
The two preceding primitive identities give
\[
          B_0\tau M(w)=-(w-c)E+(b+1)F
                       =\tau eV(w) M(w).
\]
But \(E/M(w)=eV(w)-B_0\) by the first primitive equation.
Consequently \(\tau^2 e=0\). Since \(B_0\ne0\), the first
actual mark excludes \(e=0\); hence the actual self is zero.
It follows that \(V(w)\ne0,\ e=B_0/V(w)\) and \(h=Jp(w)/V(w)\).
There is no remaining scalar hull gate independent of those two marks.

## The third original mark still has to be tested

Let \(r_2=\operatorname{rem}_M(Y^2p)\in P_4\).
At zero self only the earlier samples of \(Y^2h\) are read,
so \(r_2\) represents all those literal inputs. The original fit
\(V_2=S-\mathcal L r_2\) is cubic and satisfies
\(Jr_2-pV_2=B_2M\) with \(\deg B_2\le2\).
The regular proposed seventh now requires precisely the two
quadratic-or-lower polynomial tests
\[
  \frac{B_1V-B_0W}{Y}(w)=0,\qquad
  \frac{B_2V-B_0V_2}{Y}(w)=0 .
\]
Their numerators have degree at most three; the origin
factor follows from the three primitive derivatives at
zero, since \(p(0)=r_2(0)=0\) and \(M'(0)\ne0\).
Conversely with these zeros, live \(M(w),V(w),B_0\) and a
legal separated clock, choose \(h=Jp(w)/V(w)\).
The two primitive identities then give the scalar hull
\(JM(w)+hK(w)=0\). The original \(P_5+g\) square
therefore has self zero and reads the three primitive
representatives literally as required. A desired
nonzero height is a separate original guard; no
inference is made from zeros of only the first polynomial.

If \(B_0=0\), the exact leading coefficient forces \(b=1/5\);
comparison of the smallest nonzero power in \(Jp=pV\)
first forces \(c=0\), and then \(p=kY^4\).
This **monomial branch is not classified** by the proof
above: its scalar-hull implication divided by \(B_0\).
Vanishing \(k\), a numerical collision, or a different
pre-return support is also outside this statement.

## Replay

The exact symbolic checker has no code imports from earlier packets.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
