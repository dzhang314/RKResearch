# The first four proper donors are live and no earlier off-pair repeat can split

This is a **literal low-read** lemma for the original local-\(g\)
contraction. It does not assume the three cubic drops, a
scalar quadrature, a diffuse pooled amplitude, or a width bound.
It is useful before applying the
[separate triple-drop obstruction](../dirk14-two-pair-triple-drop-structural-cap/README.md).

Keep a single contracted numerical origin, the original
zero-height trapezoid at physical \(Y=1\), and its actual
opposite-\(g\) return if it has already occurred.
Use the [exact original read contraction](../dirk14-null-restore-affine-contract-chronology/README.md)
only on that first pair. Any other repeated proper label has
\(g=0\) at both literal copies, and is not the numerical
trapezoid label. The true laws continue for \(P_5+g\) and
the three original \(h,Yh,Y^2h\) marks. Thus in the contracted
ledger \(Bf=Jf+h\mathcal L f\) for \(f\in P_5\), and
\(\mathcal L f=\mathcal T f-6f(1)\);
\(\mathcal T\) is zero on \(P_2\) and \(\mathcal T(Y^3)\)
is the constant scalar cubic coefficient.

## The first one or two distinct proper labels

At the first distinct proper \(r\), numerical donors on that
row are only zero and \(r\).
The true \(Y^2\) comparison \(B(Y^2)=rB(Y)\) gives
\(r\ne1\) and \(h_r=r^3/[36(r-1)]\ne0\), because \(r\ne0\).
The literal \(Y^3\) comparison on the same two donors
then gives \(\mathcal T(Y^3)=3(r-1)(r-2)\).
This also excludes an immediate first-trapezoid return as
the first contracted proper label (\(r=1\)) in this frame.

A proposed extra copy at the same \(r\), before another proper
label, has zero scalar input for \(M_2=Y(Y-r)\).
Both old and new rows at \(r\) give \(JM_2(r)+h\mathcal L M_2(r)=0\).
Since \(\mathcal L M_2=-6(1-r)\ne0\), their heights agree.

After two distinct proper labels \(r,u\), use
\(M_3=Y(Y-r)(Y-u)\).
Its exact scalar correction is
\[
                  \mathcal L M_3=3(r-1)(r-2u).
\]
This is live: otherwise the true original scalar hull value
at the second actual row would require \(JM_3(u)=0\), but
\(JM_3(u)=u^3(2r-u)/12\ne0\) when \(u=r/2\ne0\).
At a new extra same-label copy of \(r\) or \(u\) before a
third distinct proper, both scalar \(M_3\) outputs are zero.
Subtracting their two true laws forces their heights equal.
These steps remain valid through flat copies from an earlier
placement. If a distinct second proper is already the
first-trapezoid return, it is evaluated with its proper
contracted height, not deleted.

## A nonflat extra copy after three distinct proper labels is impossible

Let \(M_4\) be the monic hull of zero and the three distinct
previous proper labels, and \(p\in P_3\) their actual effective
height interpolant with \(p(0)=0\).
The earliest two distinct proper heights are live; besides
the first computation above, a hypothetical second zero
height would make the earlier first proper tap zero from
\(Bh=0\), leaving only zero and the current proper in the
scalar \(P_2\) read, impossible as below.
Previous flat copies do not change the height representative.

At a genuine unequal-height extra copy at a proper \(y\ne0\),
both \(M_4,YM_4\) are in \(P_5\) and zero on all actual donors,
including the new same-label self. Subtract the earlier true
same-label law for each from the new one.
The nonzero height difference forces their two \(\mathcal L\)
values zero, hence
\(JM_4(y)=J(YM_4)(y)=0\).
The three true marked representatives are \(p,Yp,Y^2p\),
all in \(P_5\). Only the new self sees the height difference.
Thus the adjusted evaluations satisfy \(W(y)=yV(y)\),
\(U(y)=y^2V(y)\). Using the already actual older row at
the same \(y\) gives \(J^2p(y)=J^3p(y)=0\), also if that
earlier same-label height had been zero. No division by
that earlier height is needed in this step.

Normalize \(y=1\). Since \(p(0)=0\), \(J^3p\) is divisible
by \(Y^4(Y-1)^2\). It is nonzero from the live first proper
height; hence \(\deg p=3\) and after making \(p\) monic,
\[
               p=Y^3-Y^2+Y/5 .
\]
On the other hand \(M_4=Y(Y-1)(Y^2-sY+t)\).
Its two true zero primitives uniquely give \(s=1,t=1/5\).
The other two earlier proper labels are consequently roots
of \(p\), so at most one of the three earlier heights is
live, contradicting the first two. This does not require
a hypothetical third proper height to be live beforehand.

## No first zero height at the first four distinct proper labels

Before four distinct contracted proper labels, the arguments
above prevent any extra-pair nonflat donor, independently of
the first return timing. At a supposed first zero-height
distinct proper, all earlier proper heights are live, and
there are at most three such earlier numerical labels.
Combine coefficients only for genuinely equal-height flat
copies in these three **specified read tests**.
The needed zero outputs of \(h,Yh,Y^2h\)
(at least the first \(r\) of them for \(r\le3\) previous
labels) give the Vandermonde equations on the earlier
combined taps times their actual live heights. All
those combined taps are zero. Thus on scalar inputs
the row can only read zero and the current nonzero
label \(y\). Since its height is zero, its true scalar
outputs through \(P_2\) are \(Jf(y)\), which would
give \(y^3/3=y(y^2/2)\), impossible.
This proves liveness of all first four distinct proper
heights, even when the originally paired trapezoid returns
among them. It does not allow a zero individual weight
that invalidates this original normalized read frame,
or silently merge arbitrary repeated profiles.

## Replay

Exact hull/primitive and Vandermonde identities. No code imports.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
