# The first next contact after five quartic heights is forced to have zero self

This is a local consequence of the **three original** wider-W9
primitive marks. The zero self in the
[moving quartic eighth](../dirk14-wide-w9-moving-zero-self-family/README.md)
was not a free simplifying choice within that shape. The conclusion
does not apply to the genuine degree-five fifth-proper height
representative or to an earlier independent exceptional-height donor.

Keep the opposite local-\(g\) pair and the exact
[read contraction](../dirk14-null-restore-affine-contract-chronology/README.md).
At the proposed contact assume its only available earlier contracted
numerical donors are zero and the five earlier proper labels, all
distinct. Their true effective heights are prescribed by one quartic
\(p\), with \(p(0)=0\) and \(k=[Y^4]p\ne0\).
Let \(M\) be their monic degree-six hull. The new clock \(x\) is
off this hull. In particular this covers the **first physical return**
of the opposite pair, when the earlier first copy was the zero-height
trapezoid removed in the read ledger. The retained return has half its
literal height, and its self tap is unchanged: doubling its own
column and halving its row cancel exactly. For an ordinary separated
position before the return the new self is also unchanged. No
physical stage or rooted product is being compressed.

Let \(J\) be the zero-constant primitive. Keep the actual
contracted \(P_5\) scalar laws and the three paid mark fits with
\(V=aY^2+bY+c,\ a\ne0\):
\[
 Jp-pV=B_0M,\quad J(Yp)-pW=B_1M,\quad
 Jr_2-pV_2=B_2M,\quad r_2=Y^2p-kM,\quad B_0=-ka.
\]
As in the genuine quartic family, \(V,W,V_2\) are the actual
ratios with their \(P_5\) corrections removed, not freely chosen
rational functions. In particular
\[
 aV_2=(Y-c)V-(b+1)W,\qquad
 aB_2=(Y-c)B_0-(b+1)B_1 .
\]
The first identity follows by integrating
\(ar_2=Jp-(bY+c)p\), and comparing cubics on the four
earlier independent proper labels; the second follows by
substitution in the three displayed divisions.

For proposed effective height \(H\) and actual self \(\tau\), put
\(\delta=(H-p(x))/M(x)\). On every earlier donor the inputs
\(h,Yh,Y^2h\) are represented by \(p,Yp,r_2\), respectively.
Their actual discrepancies at the current self are
\(M(x)\delta,\ xM(x)\delta,\ M(x)(x^2\delta+k)\).
Since all three representatives are in \(P_5\), use the already
paid scalar primitive laws on them. The exact original residuals
divided by the live \(M(x)\) are
\[
 F_0=(\tau-V)\delta+B_0,\quad
 F_1=(x\tau-W)\delta+B_1,\quad
 F_2=\tau(x^2\delta+k)-V_2\delta+B_2 ,
\]
where the fits are evaluated at \(x\).
The two polynomial identities above give the undivided equation
\[
 aF_2-(x-c)F_0+(b+1)F_1
 =\tau(V\delta-B_0)=\tau^2\delta-\tau F_0 .
\]
With all three marks true, \(F_0=0\) excludes \(\delta=0\)
because \(B_0\ne0\). The displayed identity forces \(\tau=0\)
over the reals. No amplitude or tap was divided before proving
its required nonvanishing.

Consequently the actual \(V(x)\) is live, \(\delta=B_0/V(x)\),
and the second true mark requires
\[
                 \Theta(x)=0,\qquad \Theta=B_1V-B_0W .
\]
Its terms of degree three cancel because
\([Y]B_1=-k[Y^3]W\); the constant term is zero by differentiating
the two primitive divisions at zero and using \(M'(0)\ne0\).
Thus if both the linear and quadratic coefficients of \(\Theta\)
are live, its only admissible separated root is the already
exhibited nonzero root \(-[Y]\Theta/[Y^2]\Theta\), with
\(H=Jp(x)/V(x)\). If \(\Theta\) loses degree, the asserted zero-self
necessity still holds but this root classification is not assumed.
One may then use the independent local zero-self ninth cap *after*
the actual first nonflat return, not as a replacement for this earlier
contact argument.

No scalar fit or upper/lower stage bound is asserted. The upstream
actual quartic family is public at `1716c25f`; replay below verifies
the exact local algebra without any predecessor code import.

## Replay

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
