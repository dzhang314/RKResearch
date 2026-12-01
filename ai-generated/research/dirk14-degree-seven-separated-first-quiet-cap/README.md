# Separated four-dirty donors force the already excluded first-quiet component

This dispatches a specified real 11-old degree-seven architecture,
not unrestricted 20-stage DIRK14. It uses a full-rank physical
feature matrix $P_7+hP_2$, actual $F_6=hP_2$, and $\dim F_7=4$,
where $h=Ac^2-c^3/3$ and $F_m$ consists of actual rooted
discrepancies through tree size $m$. The first physical old row
has clock zero. Assume the next four physical rows have distinct
nonzero clocks and nonzero heights, and that the **sixth** row is
quiet (zero height), the first quiet row after the origin.
Its clock is not assumed distinct or repeated. There is no choice of
seventh row allowing that old decoder. Dirty origin returns before
the first quiet copy, different low or decoder ranks, and the
general problem remain outside this statement.

A common nonzero rescaling normalizes the first proper clock to $1$.
Write the next three proper clocks $r,z,w$. The four inherited live
dirty labels force $F_7=hP_3$ via literal clock pads; then the size-seven
product of two three-bush reads forces $h^2\in hP_3$. Thus the true
height is a single cubic on all live dirty coordinates. The same
clock pads on the four original distinct labels force $F_5=hP_1$,
and $Ac=c^2/2$. Therefore the actual six scalar and three marked
column reads have precisely the degrees
\[
 Ac^j=c^{j+1}/(j+1)+h T_j(c),\quad
 T_0=T_1=0,\ T_2=1,\ \deg T_j\le j-2\ (3\le j\le5),
 \qquad A(c^jh)=hR_j(c),\quad \deg R_j\le j+1\ (0\le j\le2).
\]
The rooted grade proofs are as in the
[fixed-six cap](../dirk14-degree-seven-frozen-six-rank-four-cap/README.md).
No scalar positivity or global quadrature is imposed here.

## Dispatch the actual third/fourth chart

The algebra of the
[separated fourth and fifth marked determinant](../dirk14-eight-old-diffuse-d2-separated-five-cap/README.md)
uses just these physical chronological reads and the distinct live
clocks. Let $H=(at+bt^2+ct^3)/6$ (the height interpolant through
the origin and first three proper rows; here scalar $c=1-a-b$),
$C=t(t-1)(t-r)(t-z)$, and $J$ the primitive vanishing at zero.
The exact true first mark gives $JH+HF=k C$ with affine $F$.

* If $k=0$, comparison at the lowest nonzero degree shows $F$ has
  zero constant and $H=\lambda t^m$ for $m\in\{1,2,3\}$,
  $\lambda\ne0$. On the first three live clocks the actual first
  two marked reads then show, by their degree bounds,
  $R_j=t^{j+1}/(m+j+1)+\lambda T_{m+j}$ for $j=0,1$.
  At a first height change at any nonzero clock $x$, the inputs
  $h-\lambda c^m$ and $c(h-\lambda c^m)$ are nonzero only at
  the new self among its donors. The two displayed identities
  force the same physical self tap to be both $x/(m+1)$ and
  $x/(m+2)$, impossible. Thus the fourth dirty height is still
  monomial, and a sixth proper zero height is impossible, even
  at an existing dirty label. A quiet clock zero would instead
  duplicate the original quiet $(c,h)=(0,0)$ feature row.
  This excludes the monomial branch without using the earlier
  restored frame's global moment argument.
* If $k\ne0$, the original derived chart and its polar-safe
  fourth equation apply. In the notation of that calculation,
  $\theta=-k/F(w)$, $L=H+\theta C$ is the interpolation of the
  first five actual heights, $P_5=(t-w)C=t\Pi$, and
  $L_1=tL-\theta P_5=tM$, where $\Pi$ is the four-dirty hull and
  $M=L-\theta\Pi$. The exact coefficient of the fifth
  determinant is $-\theta D^2/(60 A E)$; all four factors in
  the denominator and numerator are live by the prior original
  fourth-contact guards. The letters $A,D,E$ in this scalar
  coefficient are the three shape quantities of that source,
  not tableau entries.

## First quiet must repeat the fourth proper clock

At any proposed sixth quiet clock $q$, the two true marked
differences have inputs $(c-q)h$ and $c(c-q)h$.
On every earlier actual donor these agree respectively with
$(t-q)L$ and $(t-q)L_1$. The same equality holds at self since
$t-q=0$ there, so it is unaffected by a same-clock repeat.
They are polynomials of degree at most five. Both marked
outputs must vanish; their scalar primitives at the quiet row
force
\[
                 J^2L(q)=J^2L_1(q)=0 .
\]
With $\mu,\nu$ the cubics interpolating $J^2L/h,J^2L_1/h$
on the four prior live labels, the exact fifth identity is
\[
 J^2L_1\,\mu - J^2L\,\nu
 =-\frac{\theta D^2}{60 A E}\,t^3(t-1)(t-r)(t-z)(t-w)^3 .
\]
Consequently $q$ must lie in $\{0,1,r,z,w\}$.
The choice $0$ is a duplicate quiet coordinate and singular.
At a previous dirty $q=1,r,z$, both original heights used
for interpolation there are live, so the two needed zero
primitives give $\mu(q)=\nu(q)=0$ as well. The left side then
has at least a double root, while the exact right side is
simple there by the pairwise distinct nonzero clock guards
and the nonzero scalar coefficient. This leaves only $q=w$.

## All original repeat-w moment components

Since all six physical input values of the scalar hull $t\Pi$
are zero, the actual quiet scalar row requires $J(t\Pi)(w)=0$,
without using or dividing by the quiet self tap.
Write $C=tP_3$ and $\Pi=(t-w)P_3$. Then
$M=H+w\theta P_3$. The two original marked equations become
\[
 \begin{aligned}
 J^2L(w)&=J^2H(w)-\theta J(t\Pi)(w)=J^2H(w),\\
 J^2(tM)(w)&=J^2(tH)(w)-w\theta J(t\Pi)(w)=J^2(tH)(w).
 \end{aligned}
\]
These exact integrations hold for either sign of $w$. After
dividing just the nonzero factors $w^3,w^4$ and rational
constants, the two equations are
\[
 10a+5bw+3cw^2=0,\qquad 5a+3bw+2cw^2=0 .
\]
They force $b=-cw$ and $a=cw^2/5$. Since $a+b+c=1$ the
denominator $w^2-5w+5$ is nonzero and
$(a,b,c)=(w^2,-5w,5)/(w^2-5w+5)$. Thus this is exactly the
[certified moving first-quiet family](../dirk14-degree-seven-moving-first-quiet/README.md);
there are no extra polar components or stripped solutions of the
three original moments. The paid six row actions determine the
actual sixth row uniquely by rank six. The separate
[actual seventh obstruction](../dirk14-degree-seven-moving-first-quiet-seventh-cap/README.md)
now covers both dirty and quiet seventh candidates.

## Replay

The canonical arithmetic dependency is
../dirk14-eight-old-diffuse-d2-separated-five-cap/replay.py.
With Python and SymPy:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
