# Two omitted reverse slots cap the full-band 7+13 chart

This is an exact **architecture obstruction**, not an
unrestricted DIRK lower bound. It explains why the
[independent affine high direction](../dirk14-seven-old-affine-high/README.md)
does not suffice to finish the currently tested
[seven-old P4 bank](../dirk14-seven-old-nonpromoting-double/README.md).
No numerical continuation or singular crossing is used.

## Actual band and chronological hypotheses

Keep a physical seven-old decoder fold with two literal
integrated old copies, late correction \(N\), and 13 actual
late rows. In reflected coordinate \(X=1-c\) let \(B_2\)
be the quadratic hull of the two old copy clocks (one is
\(X=1\)). Require all visible old scalar weights to be
supported at those copies. Write \(Z_m\) for the
cumulative actual polynomial/stage residuals through size
\(m\), \(W_m=Z_m^\perp\) on the late rows. Assume
\[
 B_2P_4\subset Z_7,\qquad B_2P_5\subset Z_8 .
\]
These are the actual verified bands for the prescribed
P4 bank once its two size-six restores make the ordinary
late stage profiles pure through size seven; no arbitrary
vector rank is being substituted for a rooted band.

Use the two *last physical reverse* rows, with reflected
clocks \(x_1,x_2\) distinct from each other and from the
two roots of \(B_2\). These are the first two forward
new slots. On the first eleven physical reverse rows
require all scalar weights live and at least seven
distinct numerical clocks. In particular scalar
evaluation of \(P_6\) followed by weighting is
injective there. A live single proper repeat with the
other scalar labels distinct satisfies this hypothesis.

For an actual order-fourteen completion the following
identities hold in this fold, without a high flag
assumption:
\[
 N^\top W_8\subset W_7,\qquad
          N^\top(b p)-b Jp\in W_7\quad(p\in P_6).
\]
For the first, on any actual through-size-seven input
\(v\) the difference \(Z(Av)-NZ(v)\) is the evaluation
of \(JD_7v_{\rm old}-D_7A_{\rm old}v_{\rm old}\).
It vanishes at both actual integrated old copies
and has degree at most five, hence lies in \(B_2P_3\).
Apply an element of \(W_8\) and use the genuine grafted
input. For the second, test ordinary order at each
true size-at-most-seven input with at most six
additional reflected clock pads on its root primitive.
The difference of the ordinary scalar primitive terms
is zero by exact scalar quadrature and integration by
parts, since the old decoder is polynomial and the
old copy evaluation and integration are literal.
The remaining residual functional is the displayed
adjoint difference. This is the same actual weighted
identity as in the
[original grade proof](../dirk14-twenty-repeated-pair-gates/README.md).

## Exact two-slot cap

Set \(\Phi_4=B_2(X)(X-x_1)(X-x_2)\). Restrict \(W_8\)
to the first eleven reverse positions. This restriction
is injective: any residual in its kernel is supported
on those two omitted coordinates, and testing it with
\(B_2\) and \(X B_2\) forces both entries to vanish
by the stated separations. If \(\dim W_8\ge5\),
the restrictions of \(bP_6\) and \(W_8\) have dimensions
at least seven and five in an eleven-dimensional space.
Thus a nonzero \(p\in P_6\) and \(w\in W_8\) pair
with \(b p=w\) on the first eleven positions.

Test by \(\Phi_4P_3\subset Z_8\): the two omitted
entries and both old copy terms are zero, yielding
\(\int_0^1 p\,\Phi_4P_3=0\). The scalar quadrature
degree is at most \(6+4+3=13\).
The input discrepancy \(b p-w\), supported only
at the two later reverse coordinates, remains there
under the causal action \(N^\top\). The preceding
true adjoint identities therefore give
\(\int_0^1 (Jp)\,\Phi_4P_2=0\), since this test band
is in \(Z_7\) and also vanishes at both omitted
coordinates. Here the scalar degree is at most
\(7+4+2=13\).

Integration by parts on the first tests uses the
factor \(X-1\) at the right endpoint and \(Jp(0)=0\)
at the left. Hence \(Jp\) kills
\[
                    (\Phi_4P_3)' + \Phi_4P_2 .
\]
This is **all \(P_6\)**: the two dimensions are four
and three; an intersection derivative would have a
primitive divisible by \(\Phi_4\) and with derivative
zero at its four distinct roots. The primitive would
then have degree at least eight if nonzero, but its
degree is at most seven. Equivalently the monomial
basis determinant is the discriminant of \(\Phi_4\),
checked symbolically. Using \(Jp/X\in P_6\) now forces
\(\int_0^1 X(Jp/X)^2=0\), impossible when \(p\ne0\).
Therefore \(\dim W_8\le4\).

## Consequence for the actual high branch and restore collisions

A continuing local-\(D_2\) flag with live \(\lambda\),
a live nonflat repeat marker \(G\) and a truly diffuse
\(H\) has \(G,H,YH,Y^2H\in W_8\) by the actual primitive
defects and clock padding. Either live \(C_3\) in the
grade-five scalar defect or live \(R_3\) in the actual
transpose of \(YH\) puts \(Y^3H\) there too. When \(H\)
is live at at least four distinct proper singleton
levels outside the local pair, these five modes are
independent. They contradict the two-slot cap.
Dropping both cubics instead gives the
[strict degree-two contracted fourth-clock obstruction](../dirk14-nine-old-local-second-all-delays/core.md)
for the continuing four-singleton opening. The
verified affine variation is real but cannot complete
this full-band five-mode architecture.

A collision is not an alternative independent donor
for the verified two-mode restore. At the first
forward new \(a\), \(\sigma_0(a)=J\sigma_0(a)=0\) and
\(\sigma_1(a)\ne0\). Let \(x=r_{\rm physical}/s\) be
the true second-forward clock in old units. If
\(x=a\), the \(\sigma_1\) restore fixes the sum of
the two new taps equal to the first row's self tap.
The second stage row then differs from the first
only by a multiple of their coordinate difference,
so they are identical on every rooted profile
by induction. If \(x\) is an old copy clock the
earlier new tap is forced zero by the \(\sigma_1\)
restore, and the same argument duplicates that
literal old copy. At any other root \(x\) of
\(\sigma_0\), both available \(\sigma_0\) input
values vanish but \(J\sigma_0(x)\ne0\), so the
second-forward restore is impossible. These statements
neither exclude other \(Z_7\) ranks nor prove a
bound for tableaux outside this decoder/flag geometry.

    PYTHONDONTWRITEBYTECODE=1 python replay.py | diff - replay.txt
    sha256sum -c SHA256SUMS
