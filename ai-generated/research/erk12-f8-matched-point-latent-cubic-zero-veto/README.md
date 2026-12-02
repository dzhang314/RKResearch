# The latent honest-old cubic line cannot cross an active interleaved origin

This is the genuine one-missing-correction cell for a
matched point-contact two-old stage allocation. Use local
old effective clocks \(u,1\) with \(u\ne0,1\), older Euler
at \(u\), and a quadratically honest old \(1\) receiving
from \(u\) with tap \(1/(2u)\). The true polynomial parts
of the actual scalar quadratic defects vanish. The
separate active origin and the real first two nonzero
scalars precede the old \(1\) scalar mate, as in the
last-mate topology. Their real clocks \(s,t\) are distinct
and nonzero and differ from 1.
All allowed signed and exterior real values are included.

Assume the genuine scalar cubic part is one live line
carried by \(f=Ld\), and the true scalar fourth polynomial
parts lie in that line and its true clock prefix.
The later old \(1\) trace is not separately correctable
through four. More precisely, any true nominal-zero
combination with zero scalar polynomial part has zero
value at the old \(1\) history. Additional spikes at the
literal last contact are harmless for this premise.
The old \(u\) correction \(d\) is actual and available.
These hypotheses are what survive the
[latent-old rank cap](../erk12-f8-matched-point-latent-old-width)
when \(d\) is pure old, one old correction is missing,
and the cubic polynomial part is live. No fifth or high
compatibility is needed for the local veto below.

## Original ratios, not assigned old evaluations

Here \(d=LY-Y^2/2,\ e=LY^2-Y^3/3,\ f=Ld\).
At old \(u\) one has \(d=-u^2/2,f=0\); at old \(1\),
\(d=0,f_1=-u/4\) and \(e_1=u/2-1/3\).
On nonterminal scalars \(d=0\). By the cubic scalar line
and the actual noncorrectability of old \(1\),
\[
  e=\eta f,\qquad \eta=-2+4/(3u)
\]
there. An old \(u\) discrepancy is harmless because \(d\)
already corrects it. For the actual quartic outputs on
nonterminal scalars, write
\[
              Lf=fH(Y),\qquad LY^3-Y^4/4=fQ(Y)
\]
for affine \(H,Q\). These express containment in the genuine
\(f,Yf\) scalar line and clock mark, and require no division
by any particular scalar value of \(f\). The old \(1\)
values of these affine quotients are
\(H(1)=0,\ Q(1)=1/u-2u\), because \(f,Yf\) agree there
and a scalar-zero excess cannot change the original old
\(1\) reading. The \(H,Q\) statements concern the actual
two primitive inputs \(f,Y^3\), not their nominal substitutes.

At the first nonzero scalar \(s\), earlier origins can only
supply zero nonconstant lower values. The two actual taps on
old \(u,1\) are
\[
 A_s=s^2(3-2s)/(2u),\quad B_s=s^2(s-1),\quad
 f_s=u s^2(2s-3)/4 .
\]
These solve the original \(LY=s^2/2,\ LY^2=s^3/3+\eta f_s\).
If \(f_s=0\), then \(s=3/2\), but the true \(Lf\) there is
\(B_s f_1\ne0\), immediately violating the affine quotient
statement. Hence \(2s-3\ne0\). The actual earlier values now
give \(H(Y)=-(Y-1)/(2s-3)\) and determine \(Q\) uniquely
from \(Q(1)\) and the original \(Q(s)\).
The first \(s\ne1\) by the real old mate chronology.

## The receiving zero at either early position

If the receiving zero is before \(s\), its two old taps must
solve the original same two equations with homogeneous right
sides after substituting \(e=\eta f,\ f=(-u^2/2)A\).
The effective determinant is \(-u/3\ne0\).
Both old nonorigin taps vanish, so every nonconstant word
there has its actual zero value. Its earlier old-origin
coefficients, if any, are on identical zero histories.
It cannot change the original first and second nonzero
read equations, even if its physical column later sends
a coefficient.

If the separate zero lies after \(s\) and before \(t\), its
nonconstant donors are the two true old \(u,1\) and \(s\).
Write \(h=f_0\). As at any actual next receiver with these
three donors, its old \(u\) tap is \(-2h/u^2\). The pure
\(Y,Y^2\) moment equations solve the two remaining taps on
old \(1,s\), with determinant \(s(s-1)\ne0\).
If \(h=0\), all three taps vanish, so the origin is again
sterile for subsequent nonconstant reads.
If \(h\ne0\), on that exact original zero row one obtains
\[
 \frac{(Lf)_0}{h}=-\frac{s+1}{3},\qquad
 \frac{(LY^3)_0}{h}=-2u-\frac{2(s-2)}{3u}.
\]
Subtract the original required \(H(0),Q(0)\).
The first residual is
\[
    -\frac{s(2s-1)}{3(2s-3)} ,
\]
so \(s=1/2\) is the only allowed possibility. There the
independent second residual is exactly \(-1/(4u)\ne0\).
Thus the genuine live origin cannot interleave at this position.

## The next original nonzero receiver

Once no earlier origin contributes to the original reads,
the second real nonzero scalar \(t\) uses effective old
\(u,1,s\). An origin after both cannot affect it either.
Use the actual \(h=f_t\) without assuming it live.
Then the original four through-four reads are precisely the
[earlier two-affine equations](../erk12-f8-three-old-distinct-live-cubic-early-veto).
Solving only for the old-one and \(s\) taps uses the
live determinant \(s(s-1)\). The remaining two original
residuals after clearing their live denominators have
undivided resultant in \(h\)
\[
                -36t^2u(s-t)^2(2s-3)(t-1)\ne0.
\]
All factors are the original nonzero/distinct guards,
including \(t\ne1\) because its actual old-one mate is
later. No individual affine coefficient or \(h\) is divided.
Thus this genuine second row is impossible regardless of
the original placement of the separate zero. No other
old bank, cofactor rank, or unrestricted stage bound is
excluded by this local argument.

## Replay

Requires Python 3 and SymPy.

    python3 -B verify.py | cmp - verify.log
    sha256sum -c MANIFEST.sha256

It recomputes the true origin ratios, both original second
receiving numerators, and their undivided exact resultant.
