# A genuine delayed unequal split after a nonquartic fifth proper

This is an exact **eight-row reverse prefix**, paying all
80 original reads, with the first nonflat off-pair copy
now at physical row eight. It escapes the
[earliest-split timing cap](../dirk14-two-pair-early-split-no-next/README.md)
and the [pure-fifth cap](../dirk14-two-pair-pure-fifth-delayed-split-cap/README.md).
The first trapezoid at a separate numerical label is
not yet returned. There is no scalar attachment, ordinary
order claim, or width-bound improvement.

## Designing the first five actual proper heights

Work in shape units with the latest separated fifth at
\(w=1\) and the four earlier proper heights from
\[
 p=Y(2Y-1)(7Y^2-7Y+1)/14 .
\]
Choose the first two true proper labels \(r,u\) as the
two roots of \(Y^2-(15/28)Y+25/448\).
For \(s=r+u,t=ru\), their actual scalar height ratio is
equivalent, after removing only the live \(r,u,r-u\), to
\[
                  s^2-28st^2-9st+63t^2-3t=0 ,
\]
satisfied by the stated rationals.
With \(V=525/1768-107Y/221\) the affine adjusted fit
interpolates \(Jp/p\) at the first two. Also
\(B_0=1/5-[Y]V=756/1105\ne0\).
The earlier degree-five hull is exactly
\[
 M=(Jp-pV)/B_0
   =Y(Y^2-(15/28)Y+25/448)(Y^2-(95/63)Y+5/9).
\]
Thus the other two propers are the two roots of the last
quadratic, distinct and real; either can be earlier in
physical chronology. The four positive clocks lie,
respectively, in \((.141,.142),(.394,.395),(.640,.641),
(.867,.869)\), disjoint from \(0,w\), with nonzero exact
heights.

The exact original fitted \(W,K=\mathcal L M\) are genuine
quadratics; the original third fitted primitive \(U\) is
cubic. The replay gets each from its four actual values
at the proper roots using the exact inverse of \(p/Y\)
modulo \(M/Y\). Thus the true scalar and first-mark degree
drops are \(C_3=R_3=0\), in the notation of the
[original two-pair grade ledger](../dirk14-two-pair-dropped-cubics-six/README.md).
This does not impose affine physical \(Q\).

At the separated fifth \(w=1\), the actual zero-self
choice has
\[
 h_w=-221/11585,\qquad
 p_5=p+e_0M,\quad e_0=-6048/1655\ne0 .
\]
Here \(h_w=Jp(w)/V(w)=p_5(w)\).
Both independent adjusted marks \(J(Yp)(w)=h_w W(w)\)
and \(Jr_2(w)=h_w U(w)\), with
\(r_2=\operatorname{rem}_M(Y^2p)\), and the original scalar
hull equation \(JM(w)+h_w K(w)=0\), hold exactly.
In particular this is **not** a quartic fifth.
One helpful shape identity is
\(J^3p=Y^4(Y-1)^2(Y-5/8)/210\),
so the two primitive values \(J^2p(1),J^3p(1)\) vanish.

## Delayed genuine same-label copy on the actual rows

The earlier height polynomial \(p_5\) now has degree
five and the earlier numerical hull is \(N=(Y-1)M\)
of degree six. For \(j=0,1,2\) the exact representatives
\(f_j=\operatorname{rem}_N(Y^j p_5)\) all lie in \(P_5\).
Each \(Jf_j(1)\) is exactly zero, as the replay checks
independently. At the earlier live fifth height this
means the actual three adjusted ratios at \(1\) are
zero. A new unequal height at this same numerical
label is therefore possible with literal self zero:
the earlier donor values are exactly the \(f_j\)
samples, and the new unequal value is read by no
self tap. The actual \(P_5+g\) square on the earlier
seven physical columns sets its prescribed scalar
and \(g\) outputs. At this stage no additional hull
obstruction from \(N\) is implied by the lower
degree-five scalar laws. The new unequal height
separates the two actual same-clock columns beyond
the polynomial and local-\(g\) columns.

The literal replay keeps the original trapezoid at
physical \(1\) and uses scale \(5/6\) on the proper
shape clocks. The fifth and its repeat are then
both physical \(5/6\), different from that first
trapezoid. All original rows are rebuilt exactly
in \(\mathbb Q(\sqrt2,\sqrt{205})\), with all 80
physical scalar and marked checks in both \(z,v\)
chronologies. A second unequal height is also
replayed. The seventh and eighth physical selves
are both exactly zero. The leaving literal physical
\(Q_2\) stays nonzero. No signed scalar shares or
later original row has been assigned.

## Replay

Exact SymPy rational and biquadratic field arithmetic;
no code predecessor import.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
