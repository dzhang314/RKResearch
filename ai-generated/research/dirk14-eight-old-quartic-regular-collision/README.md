# A true regular-gate collision on the opposite quartic branch

This is a **local exact nonexistence diagnosis**, not a separated
ninth or a global exclusion. On the
[opposite old-radical orientation](../dirk14-eight-old-quartic-opposite-a/README.md)
a numerical near-hit of the unguarded regular ninth equations
closes as an exact, unique local algebraic root. The root is
not a scalar attachment: its proposed ninth is the already
paid first proper separated $r$ label, and **no scalar weights
on that collection of numerical labels can integrate even
its degree-twelve hull**. This is separate from the
[zero-self collision deflation](../dirk14-eight-old-quartic-zero-self-deflation/README.md).

## The regular amplitude also has a removable early collision factor

Let $X=\eta Y$ and write $x_*=\eta t$ for the forced regular
ninth clock. The same six paid proper numerical labels have
physical hull $E_6(X)$ and normalized hull including origin
\[
              M(Y)=\eta^{-7} X E_6(X).
\]
With actual early representative $p$, take $n=[Y^6]p$,
$d=Y-m$ and $f=nM-dp$ as in the
[regular quotient proof](../dirk14-eight-old-quartic-high-control-rank/README.md).
The desired regular height at the forced label is
$h_*=p(t)-nM(t)/d(t)=-f(t)/d(t)$.
The known scalar hull is $\Omega=X\Phi E_6 L_3$, and its
polynomial cofactor is
$M_\Omega(x)=\int_0^1(\Omega(X)-\Omega(x))/(X-x)\,dX$.
At any true remaining scalar root it is the actual integral
of the factor quotient, even for a repeated root.

For all six already paid proper labels, the earlier exact
height match is $M_\Omega(x_i)p(x_i/\eta)=x_iU$ with the
constant cofactor $U=\eta^3\alpha$. This also gives zero
for the difference at $x=0$, since $p(0)=0$. Hence
\[
 B(x)=\frac{M_\Omega(x)p(x/\eta)-xU}{xE_6(x)}
\]
is an exact polynomial quotient before choosing the next
root. On the true scalar candidate equation $L_3(x)=0$
the cleared amplitude satisfies the identity
\[
 d(x/\eta)\bigl(M_\Omega(x)h_*(x/\eta)-xU\bigr)
       =xE_6(x) S(x),\qquad
 S(x)=d(x/\eta)B(x)-n\eta^{-7} M_\Omega(x).
\]
Here the variable version of $h_*$ means $p-nM/d$.
The standalone $S$ has degree at most twelve. At a
separated nonpolar regular ninth, cancel $xE_6(x)$
and test $S(x)=0$ instead; its remainder modulo $L_3$
is at most quadratic. This removes the same early
co-site obstruction independently of an auxiliary
projected pairing denominator. This is an amplitude check,
not replacement of the separate clock equation or remaining
sufficiency guards.

## The actual near-hit and its strict quadrature obstruction

Switch the lower analytic circuit to the **opposite old null**
and the **larger monic late fifth radical**, keeping the
same unnormalized plus radical for the sixth height. Use the
true quartic Gram and late comparisons, with the second
filler as the paid eighth. For the diagnostic drop only the
necessary separation of the proposed ninth from the earlier
hull; this is an algebraic extension of the regular chart,
**not** a physical tableau parameterization at its collision.

At the rationalized center in the replay, the six conditions
are the original old orientation, the remaining exact
scalar moment, the scalar quartic at the eighth, the true
eighth determinant, and the regular ninth clock and raw
amplitude. With a radius $10^{-72}$ and a fixed invertible
preconditioner, the outward derivative defect has row sums
below $.001$, and the center correction is below one third
of the radius. Banach gives a unique common real zero in
the corresponding local cube. It lies near
$(r_{\rm old},r_{\rm late})=(.2326396398,1.459058333)$, with
$s\simeq .9342535327$ and $x_*\simeq .2136938914$.
The proof uses the explicit guard intervals, not these
decimal summaries.

Here $S(x_*)$ lies strictly in $(-.000406,-.000404)$,
so the exact identity above and the raw amplitude equation
force $x_*E_6(x_*)=0$. The candidate is nonzero and does
not coincide with any of the other five earlier proper
labels, so it is **exactly** $x_*=\eta r_{\rm late}$.
The two scalar roots not assigned by the eighth or this
collision remain simple, real and distinct from all the
other physical labels. Thus the actual distinct-site hull
is the degree-twelve polynomial $\Omega/(X-x_*)$. Its
integral is $M_\Omega(x_*)$, strictly between
$8\cdot10^{-10}$ and $1.1\cdot10^{-9}$.

Every weight assignment on these twelve numerical labels,
including any two physically split weights at the colliding
label, gives zero on that very hull. Therefore it cannot
integrate degree twelve, which is already required by
ordinary order fourteen. This rejects this exact local
root even if a duplicate at the same nodes were allowed.
It does not claim that other separated roots, zero-self
branches, or changed sets of nodes are impossible. No
other order-14 width claim is made.

## Replay

SymPy and python-flint. The source integrates the saturation
polynomial and uses the manifest-pinned outward differentiation
circuit. No numerical root search is part of the certificate.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
