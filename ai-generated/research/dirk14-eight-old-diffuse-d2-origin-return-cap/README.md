# Exact earliest-origin-return cap in the restored diffuse-D2 frame

Keep the hypotheses of the
[restored rank-four theorem](../dirk14-eight-old-restored-rank-four-local-d2-cap/README.md)
up to and including its rank statement: the regular
eight-old decoder and actual restore, twelve individually
live late weights, two distinct proper old overlaps,
no late row at the old endpoint $X=1$, and true $D_0=D_1=0$.
Instead of overlap-local $D_2$, let true $H=D_2$ have
a **nonzero pooled off projection**. Assume a repeated
off site and that the second reverse origin occurs
immediately after exactly two different nonzero reverse
clocks. This exact cap excludes ordinary order fourteen
under these hypotheses, regardless of old-overlap
placement or the signs of the scalar weights.
Later return and repeat-free clocks are not excluded.
The [positive five-row prefix and scalar rule](../dirk14-eight-old-diffuse-d2-origin-return-prefix/README.md)
are separate: the obstruction uses new sixth physical
row conditions.

## Group count and true low flag

There are ten physical off rows. The necessary
$H\in W_{11}$ gives $\overline{HB}\perp P_7$ on
distinct off sites. Polynomial cardinals show that
a nonzero such projection needs at least nine sites.
A repeat leaves at most nine distinct off sites, so
there are exactly nine, all with live pooled defect.
The first reverse row has clock zero and zero self
tap from true $D_0=D_1=0$, hence zero height.
A sole origin could not be in the nine-site support.
Thus there is exactly one repeat, a return to origin,
with genuine height $\chi\ne0$. It cannot precede
two distinct nonzero donors: with at most one,
$D_1=0$ kills any tap to a nonzero site, giving zero
$D_2$. We handle the earliest remaining timing.

By independence of the four pads $H P_3$ and the
restored rank-four theorem, $W_8=HP_3$,
$W_9=HP_2,W_{10}=HP_1,W_{11}=HP_0$.
Thus the six true scalar and three true marked
equations are exactly those in the prefix packet.
Write $JP(v)=\int_0^v P(t)\,dt$. Normalize the
first nonzero clock to $1$, even if negative in
physical $X$: the row and height scale by its first
and third powers.

## Five forced rows, including the polar pivot

The first clocks are $0,1,r,0$ with $r\ne0,1$.
The first proper row is trapezoidal with height $1/6$.
If $q$ is the true second height, its scalar row
through degree two is $(r-d-k,k,d)$,
$k=(q-r^3/6)/(1-r)$ and $d=r/2-k/r$. Even at an
overlap, $q=0$ would imply $k/6=0$ by the first
marked read, contradicting the scalar formula.
At the return, true $D_1=0,D_2=h$ fix the taps
on $1,r$ to $\chi/(1-r),\chi/[r(r-1)]$.
Its third scalar equation gives $T_3(0)=1+r$.
Since $T_3(1)=3/2$, the second row's true third
scalar defect minus $qT_3(r)$ is

$$
             r(r^3-2r^2+12rq-6q)/12 .
$$

This rules out $r=1/2$ and forces
$q=-r^2(r-2)/(6(2r-1))$; $r=2$ would give
the rejected $q=0$. The first mark fixes the
return self tap independently of $\chi$ and $D_0=0$
fixes the other origin tap. Read $R_0$ at $1,r$
and $T_4,R_1$ on $1,r,0$. The return values
are independent of $\chi$ since nonorigin taps
are proportional to $\chi$ and both origin
values of $Xh$ vanish. The same reasoning
applies to $T_5(0)$ and $R_2(0)$ below.

At the next separated clock $v$ use $C=t(t-1)(t-r)$
and $K(P)=[t^2]P+T_3[v][t^3]P+T_4[v][t^4]P$,
where $T_j[v]=T_j(v)$. The scalar action on $P_3$
fixes the pooled taps on $0,1,r,v$; the degree-four
hull requires $\ell h+n=0$ with
$\ell=K((t-v)C)$, $n=J((t-v)C)$, both at $v$.
The actual second marked input on all donors is

$$
  P(t)+(vh-P(v))C(t)/C(v),\qquad
  P\in P_2,\quad P(0)=0,\ P(1)=1/6,\ P(r)=rq .
$$

Write its scalar execution minus $hR_1(v)$ as
$g_0+g_1h+g_2h^2$. The necessary cleared residual
$g_0\ell^2-g_1n\ell+g_2n^2$ is

$$
  \frac{v^5(r-v)(v-1)[(r^2-4r+1)v+r(r+1)]^2}
       {200(r-2)^2(2r-1)} .
$$

There is **no division by $\ell$**. Put
$D=r^2-4r+1$, $E=5r^2-14r+5$, $U=r^2-3r+1$.
Separation forces $D\ne0$, $r\ne-1$ and
$z=v=-r(r+1)/D$. The scalar pivot is
$3r^2(r+1)^2U/[10(r-2)D^2]$. If $U\ne0$
it gives $h_z=-r^2(r-2)(r+1)E/(6D^3)$.
At the **polar** pair $U=0$ the pivot and its
constant vanish. The original unmultiplied
mark residual reduces modulo $U$ to

$$
     (1-3r/2)\bigl(h-(r/3-1/2)\bigr)^2 .
$$

All denominators are units in this quotient,
and its nonzero coefficient gives the same
unique real height. If $h_z=0$ (possible a priori
at an overlap) then $E=0$ and the actual
degree-five scalar read is pure. But the
polynomial $t(t-z)C$ vanishes at every donor,
with true oriented primitive at $z$ equal to

$$
       -\frac{r^5(r-2)(r+1)^4(2r-1)U}{15D^6}\ne0 ,
       \qquad E=0 .
$$

The exact numerator is coprime to $E$. So all
three proper heights are live. The first mark
at $z$ fixes the literal origin split: transferring
$\Delta/\chi$ to the returned origin pays $\Delta$
without changing scalars, $Xh$ or $X^2h$.
Consequently the true $T_5,R_2$ read at $1,r,0,z$
agree with the prefix formulas using $\chi=1$.
The replay checks all their rational denominators
under $r(r-1)(r+1)(r-2)(2r-1)DE\ne0$.

## The literal sixth row cannot occur

The sixth clock $x$ is separated from $0,1,r,z$
(the only repeat is used). It could be an old overlap;
its height is unguarded. Set $C_4=t(t-1)(t-r)(t-z)$.
The five pooled scalar taps are fixed on $P_4$;
$(t-x)C_4$ gives the degree-five equation
$\ell h+n=0$, with $K$ now using $T_5$ as well.
Let $P_j\in P_3$ interpolate the true $t^j h$
values at $0,1,r,z$ for $j=1,2$. The input is

$$
     P_j(t)+(x^j h-P_j(x))C_4(t)/C_4(x) .
$$

Neither mark depends on the origin split. Applying
the scalar action and subtracting $hR_j(x)$ gives
two actual quadratics. The same linear clearing,
**without division by the new pivot**, gives

$$
 \frac{-x^5(x-1)(x-r)[D x+r(r+1)]^3 A_j(r,x)}
 {300\cdot 2^{j-1}(r-2)^2(2r-1)D^2E^2}.
$$

The replay reconstructs $A_1,A_2$ as polynomials of
$x$-degrees one and two and verifies

$$
 \operatorname{Res}_x(A_1,A_2)
 =10r^2(r-2)^3(r-1)^2(r+1)^2(2r-1)^3D^3\ne0 .
$$

The removed factors are only old clock matches,
nonzero at the separated candidate. The
specialized nonzero resultant precludes any
common finite root, even if a leading coefficient
drops. No sixth row is possible, regardless of
new height or old-overlap placement.

## Replay

Run python3 -B replay.py with SymPy and the sibling
origin-return-prefix causal.py pinned in SHA256SUMS.
Compare against expected.txt and run
sha256sum -c SHA256SUMS. These are exact polynomial
and rational-function checks only.
