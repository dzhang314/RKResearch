# A saturated scalar gate for the tenth after a regular projected ninth

For the constant-cofactor, regular projected chart,
this reduces either actual tenth to the same linear
remainder modulo its two unused scalar roots. It
does not require solving an original tenth to test
its surplus. All conditions below are for a local
tenth on already fully joined scalar/old/ninth data;
they do not pay any later row or full weighted order.

## The literal quotient rank

Use the shifted variables and original input quotient
of the [projected two-gate proof](../dirk14-null-restore-projected-budget/README.md):
$p$ is the actual pooled degree-six height
representative with $p(0)=0$, $M$ the early seven
numerical labels, $n=[Y^6]p$, $d=Y-m$,
$f=nM-dp\in P_5$, and $\ell=[Y^5]f$.
The four remainder polynomials are
\[
 r_0=p,\quad r_1=-f,\quad r_2=-df,\quad r_3=-d^2f+\ell M .
\]
Let $L_j$ interpolate $Jr_j/p$ on the six proper
numerical labels, and $L_1=C$ be the true cubic.
Write $L_j^{\rm proj}$ for the same target with
its original projected receiver correction.
The actual physical early pivot is $P_6+g$ on
eight rows. Eliminating it gives four quotient
features on each prospective new column,
\[
 E_j=\frac{d^j h-r_j}{M},\qquad
 V_j=\frac{h L_j^{\rm proj}-Jr_j}{M}.
\]
The target formula here is at a real candidate
scalar site with nonzero height. Its short
quotient follows by applying the original
scalar and $g$ laws to a representative $r_j$;
the $h$-terms from that representative are
already in the definition of $L_j$.
A changed shifted basis only changes the
original high dynamics by known degree-at-most-three
lower ratios, so the old receiver rule adds
the same correction times $[Y^5]L_j$.
The target $L_1$ is unchanged because this
leading coefficient is zero.

The already paid regular ninth at $t$ has
column $E_*=(\varepsilon_*,0,0,-\ell)$
with $\varepsilon_*\ne0$. The prospective
tenth at $y$ has $E_2=d(y)E_1$, and the
ninth column has this same equality.
Assume $E_1(y)\ne0$, so these two physical
columns are independent. The paired
projected input relation provides coefficients
$q$ with $q\cdot E=q\cdot E_*=q\cdot V=0$.
Assume $q_3\ne0$. Then the equation
$Z_2=d(y)Z_1$ and $q\cdot Z=0$ are independent
linear hyperplanes, and their intersection is
precisely the span of the two available columns.
Thus **all** original tenth scalar/marked and
three projected-high targets can be paid if
and only if $V_2-d(y)V_1=0$. This uses the
original early pivot, distinct input clocks,
nonzero paired rank and receiver coefficient;
it does not cover the loss of $E_1$ or $q_3$.

By integration by parts,
$Jr_2-d Jr_1=J^2 f$. The true tenth equation is
therefore exactly
\[
 h(y)\{L_2^{\rm proj}(y)-d(y)C(y)\}=J^2 f(y).
\]

## Exact removal of the paid incidences

Use $X=\eta Y$, the six physical early proper
hull $E_6$, and $x_9=\eta t$. Let $L_3$ be the
hull of the three projected receiver sites.
For general $x$ set
\[
 D(x)=\frac{\Lambda\!\left((L_3(X)-L_3(x))/(X-x)\right)}
             {\Lambda(L_3)} .
\]
The numerator uses a monic polynomial divided
difference, so $D$ is a quadratic polynomial in
$x$, not a root-specific rational function.
The old denominator is the original live
receiver. At a real receiving label the
corrected length is
\[
 L_2^{\rm proj}(x/\eta)
       =L_2(x/\eta)+[Y^5]L_2\,\eta^{-5} E_6(x)D(x).
\]
Let $F_\Omega(x)=\int(\Omega(X)-\Omega(x))/(X-x)\,dX$,
the actual cardinal numerator at any root of the
full scalar hull. With live scalar scale, cofactor,
cardinal numerator, proper height and distinctness,
the tenth equation becomes $N(x)=0$ for
\[
 N(x)=xU\{L_2^{\rm proj}(x/\eta)
                   -d(x/\eta)C(x/\eta)\}
             -F_\Omega(x)J^2 f(x/\eta).
\]
The following are **exact** polynomial incidences:
at the origin both terms vanish; at each of the six
early proper labels the correction $E_6$ vanishes,
the two primitive fits give $h(L_2-dC)=J^2 f$,
and the paid cardinal height gives $F_\Omega h=xU$;
at $x_9$ the already paid original ninth makes
$V_1=V_2=0$, with the same height match. As all
eight roots just listed are distinct, the monic
polynomial $X E_6(X)(X-x_9)$ divides $N$.
This factor is live at each of the two unused
roots and can be removed without discarding an
allowed tenth.

If $K_2$ is the monic hull of those two unused
roots, reduce the quotient by $K_2$. Only a
linear remainder $a_0+a_1X$ remains. For a
separated live tentative tenth the true test
is its own vanishing of this remainder.
If both roots meet the rank guards above and
$a_1\ne0$, the existence of a tenth at one of
them is equivalent to
\[
 a_0^2-[X]K_2\,a_0a_1+K_2(0)a_1^2=0.
\]
If $a_1=0$ it is instead the test $a_0=0$; if a
specific root fails a guard it requires a separate
original rank analysis. These are conditional
chronological compatibility statements, not an
arbitrary move of the chosen spare root or a
certification of the eleventh or terminal restore.

## Same-root independent check

On the [certified existing ninth](../dirk14-null-restore-inverse-ninth-joint/README.md)
both $E_1$ pivots and $q_3$ are strictly live.
The factored remainder is computed and checked
at both actual receivers, with
\[
 -2.25\cdot10^{-6}<a_0<-2.24\cdot10^{-6},
 \qquad 9.91\cdot10^{-6}<a_1<9.93\cdot10^{-6}.
\]
The displayed resultant lies strictly in
$(-5.05,-5.02)\cdot10^{-13}$; both roots fail.
This is a separate reduction and agrees with
the direct physical comparisons on the fixed
fixture. No other parameter sheet is excluded.

    sha256sum -c SHA256SUMS
    PYTHONDONTWRITEBYTECODE=1 python3 -B replay.py | diff -u expected.txt -
