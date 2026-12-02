# A truly off-site helper cannot delay the first z vertical to W8

This is a **uniform low-grade implication** in the indicated
pending-two-returns chronology of the specified \(8+12\)
old null-restore fold. It is not an unrestricted tableau
exclusion. It supplies the vertical premise in the earlier
[fixed-r/u chronological tap cap](../dirk14-raw-helper-moving-z-vertical-cap/README.md)
even when the first \(D_4\) discrepancy happens to be zero.

Keep the actual low shape \(0,1,r,u,z,w,v\) before either
return, with a unique physical origin, \(1\) the original
zero-height trapezoid, \(r,u\) singleton proper labels,
\(z\) the first copy of the later nontrap repeat and \(w\) the
genuinely off-site, individually unweighted, live-\(H\) helper.
All seven numerical labels in this prefix are separated.
The only repeated labels in the full new group are the
trapezoid and \(z\); all sites are disjoint from weighted old
sites, and the returned trap would have the same live weight
and opposite \(g\). Keep the actual \(D_0=D_1=0\), true
\(D_2=\eta^3G,\ D_3=\eta^4(3G/2+\lambda H)\),
and \(H=\eta^{-1}\mathcal M G-G/2\), with
\(\mathcal M=N^\top\) in reverse chronology.
The two physical labels \(r,u\) have live individual weights,
and the actual helper \(H_w\ne0\).

## Why both individual laws cannot hold at z

The original weighted exactness tests give \(W_{10}\)
and \(W_9\) as in the [literal raw
inlet](../dirk14-affine-p-raw-helper-inlet/README.md).
The nonzero helper entry gives nonzero \(H\) pools at all
proper labels, so the pure singleton heights at \(r,u\)
are live. The common scalar \(D_4/\eta^5\) and true first
marked \(\mathcal M H/\eta\) ratios after pooling are affine
(excluding the known \(9G/5\) term in \(D_4\)).
Write \(P\) for the former's affine polynomial in \(Y\).
At \(r,u\) and at the helper these laws hold individually.

Use the true first-two proper clocks, with
\[
 h_r=\frac{r^3}{36(r-1)},\qquad
 h_u=-\frac{u^3(2r-u)}{36(r-1)(r-2u)},\qquad
 \lambda=3(r-1)(r-2).
\]
The original \(r,u\) scalar hull tests give
\[
        P_1=\frac{18(r-1)(r-u)^2}{5(2r-u)}\ne0.
\]
Here \(r\ne1\) and \(r-u\ne0\) by distinctness; the
original second scalar hull excludes \(r=2u\),
and \(2r=u\) would give a zero \(h_u\), forbidden.
All occurrences of \(r,u\) themselves are nonzero.
Let \(M_4=Y(Y-r)(Y-u)(Y-z)\), \(J\) be the
primitive with zero constant, and
\(K=P-\lambda(r+u+z)-6M_4(1)\).
The actual helper donor functional has zero output
on its four remaining numerical \(M_4\) inputs after
subtracting the trap; hence \(K(w)=0\).
Its live-height amplitude may be divided out, but
its zero weight is never divided out.
Thus \(K(Y)=P_1(Y-w)\).

Let \(p\in P_3\) interpolate the original first
heights \(0,h_r,h_u,h_z\) at \(0,r,u,z\).
Assume both individual settled laws hold already at
the first \(z\). Then the true scalar \(M_4\) output
at each \(y=r,u,z\) gives
\[
       JM_4(y)+p(y)P_1(y-w)=0 .
\]
The actual first raw mark at \(y\) is
\(Jp(y)/p(y)+\lambda p_3-6p(1)\) if \(p(y)\ne0\);
the same undivided equation holds for \(p(y)=0\).
At the helper its actual ratio is \(\lambda p_3-6p(1)\),
because the live scaled donor functional integrates no
constant, linear or quadratic terms and pays the true
cubic term. Thus its projected affine ratio would require
\(Jp(y)=a(y-w)p(y)\) at all three early labels for some
constant \(a\).

The polynomial \(J[p+(a/P_1)M_4]\), of degree at most
five, now vanishes at \(r,u,z\) and has a double
zero at \(0\). It is \(\tau YM_4\); comparing leading
terms gives
\[
             p=\tau((YM_4)'-5M_4).
\]
Here \(\tau\ne0\) since \(p(r)=h_r\ne0\).
At \(r,u\) the original height ratio therefore forces
\[
        (r^2-4ru+u^2)z=-ru(r+u).
\]
If the left coefficient vanishes then \(r+u=0\);
that in turn gives the impossible coefficient \(6r^2=0\).
Thus \(\Delta=r^2-4ru+u^2\ne0\), and \(r+u\ne0\)
because otherwise \(z=0\).

With this exact \(z\) and the displayed \(p\), direct
polynomial integration gives the identity
\[
 JM_4(z)+p(z)K(z)
   =\frac{6r^2u^2(r-u)^4(r+u)}{5\Delta^3}\,(z-w)^2.
\]
The factor is live by the guards just proved, and
\(z\ne w\), so the original scalar residual cannot
be zero. This contradiction includes an initially
zero \(h_z\); the derivation at \(z\) used no division
by it.

## The actual grade consequence

At least one of the two original affine outputs
must have a genuine individual discrepancy at the
first physical \(z\). From actual ordinary order
fourteen, the corresponding difference
\(D_4/\eta^5-9G/5-HP(Y)\) or
\(\mathcal M H/\eta-HQ(Y)\) lies in \(W_9\):
\(H,YH\in W_9\), and \(Q\) is the true affine
first-mark ratio. Because its pooled vector is
zero, the difference lives on the two actual pair
axes. Remove its trap direction using \(G\).
The nonzero first \(z\) entry then gives the
pure vertical \(e_z-e_{z'}\in W_9\). No marked
or scalar tube at the second \(z\) is assumed.
This does not close a changed chronology, a second
off-site zero helper, a shared old site,
or a rank/dimension change of the old fold.

Requires Python 3 and SymPy; no code imports.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
