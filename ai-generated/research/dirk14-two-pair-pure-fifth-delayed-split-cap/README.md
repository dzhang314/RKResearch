# A pure separated fifth cannot furnish the next unequal proper repeat

This is a scoped obstruction in the
[two-pair dropped-cubic chart](../dirk14-two-pair-dropped-cubics-six/README.md).
It concerns a first off-pair unequal split **after** five actual
distinct proper numerical donors and zero in the contracted
read ledger. Their heights are all on one polynomial
\(p\in P_4,\ p(0)=0\), live at the five propers. It leaves an
actual degree-five height representative (nonquartic fifth),
different earlier exceptions and different low laws outside scope.

Keep the original \(P_5+g\) and three true marked laws; the
degree drops \(C_3=R_3=0\) make the shifted primitive fits
\(V=Q-\mathcal L p\), \(W=R-\mathcal L(Yp)\) both of degree at
most two. The proposed second pair is off the local former
trapezoid label and has zero \(g\) at both physical copies.
Let \(M\) be the monic degree-six hull of the six earlier
contracted numerical labels. This proof refers to the actual
continued read ledger, not to merging a physical stage.

At a proposed unequal height \(H\ne p(x)\) at one of the
existing nonzero proper labels \(x\), the literal first two
marks require \(\tau=V(x)\) and \(W(x)=xV(x)\). In fact
\(p,Yp\in P_5\) represent those inputs on every earlier donor;
only the current self sees the new discrepancy. The earlier
true values are \(Jp=pV,\ J(Yp)=pW\) on all six labels.

If \(\deg p\le3\), the two primitive differences have degree at
most five, so they are zero as polynomials. The first identity
forces the constant part of \(V\) to vanish by comparing the
lowest nonzero power in \(p\), and \(V=Y/(d+1)\) makes \(p\)
a monomial of degree \(d=\deg p\). Then \(W=Y^2/(d+2)\);
the required relation at \(x\ne0\) is impossible.
The same first identity holds for degree four with affine \(V\):
its degree is still at most five. It again forces \(p\) monomial,
and interpolation on the live proper labels gives \(W=Y^2/6\).
This also fails the actual required \(W(x)=xV(x)\).

Now take \(k=[Y^4]p\ne0\) and \(V=aY^2+bY+c\) with \(a\ne0\).
Exact interpolation gives
\[
 Jp-pV=B_0M,\quad B_0=-ka\ne0,\qquad
 J(Yp)-pW=B_1 M .
\]
Here \(B_1\) is constant because \(W\in P_2\).
Use \(r_2=Y^2p-kM\in P_5\) for the actual third mark.
The exact identity \(ar_2=Jp-(bY+c)p\) and its primitive
show that the adjusted fit \(U=S-\mathcal L r_2\) satisfies
\(aU=(Y-c)V-(b+1)W\) on the earlier four or more distinct proper
coordinates, hence as a cubic identity. At the proposed repeat
\(M(x)=0\), so the actual third mark requires
\(U(x)=x^2V(x)\) as before. Substituting \(W(x)=xV(x)\)
gives \(V(x)^2=0\). Consequently \(V(x)=W(x)=0\) and the
original prior values give \(Jp(x)=J(Yp)(x)=0\).

Put \(\beta=B_1/B_0\) and \(D=W-\beta V\), a quadratic with
leading coefficient \(1/6\), since
\[
               J((Y-\beta)p)=pD .
\]
The leading statement follows by comparing the degree-six
terms, with the same live leading coefficient \(k\).
Differentiate:
\[
               D p'=((Y-\beta)-D')p.
\]
The lowest nonzero term in \(p\) at zero (which has positive
degree) forces \(D(0)=0\): if its constant were nonzero,
the left side would start one degree earlier.
Also \(D(x)=0\) by \(V(x)=W(x)=0\), and \(x\ne0\) by
separation from the actual origin. Hence \(D=Y(Y-x)/6\).
Since \(p(x)\ne0\), the affine expression \((Y-\beta)-D'\)
vanishes at \(x\), with leading coefficient \(2/3\). Thus
\[
       Y(Y-x)p'/6=(2/3)(Y-x)p .
\]
Cancel the exact nonzero polynomial \(Y-x\) (not its value at
the repeat) to get \(Yp'=4p\). This makes \(p=kY^4\), contradicting
the required \(Jp(x)=0\) at a nonzero \(x\). No signed scalar
attach or presumed particular weights are used.

## Replay

Exact polynomial identities used in the original marks and
the last Euler cancellation, no code imports.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
