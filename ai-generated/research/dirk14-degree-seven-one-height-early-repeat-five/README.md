# A different literal nonmonogenic five-row degree-seven old prefix

This exact real positive prefix has original ranks $F_5/F_6/F_7=2/3/4$
and an actual independent repeat **before** the second separated
pseudo row. It is not an eleven-row old bank or a full DIRK14
tableau. In particular no local sixth or later completion is
asserted. It differs from the
[delayed-repeat one-label fixture](../dirk14-nonmonogenic-one-dirty-label-polar/README.md).

Use original clock $c=A\mathbf1$, scale the first proper clock
to $1$, and use $Jp(x)=\int_0^x p(t)\,dt$. Let $F_j$ be the
actual original rooted discrepancy span through grade $j$.
Assume $C(2)$, $h=Ac^2-c^3/3$ supported on the **one numerical
label** $1$, and $\dim F_5=2,\dim F_6=3$. These ranks and $C(2)$
are the minimum ranks of interest for the
[proper-copy old decoder](../dirk14-old-invariant-annihilator-cap/README.md).
Put $H=1/6$, $g=Ah-h/2$.
The chronology in this chart is $(0,1,r,1,z)$, with the two
coordinates at $1$ genuinely different.

The first proper row is trapezoid, and the first separated
$h=0$ row $r$ is integrated $P_2$ on $0,1,r$. In particular
\[
 g_r=\frac{r^3}{36(r-1)}\ne0,\qquad B=3(r-1)(r-2),\qquad
 Ac^3-c^4/4=\tfrac32 h+B g .
\]
The last identity is forced by $F_5=\langle h,g\rangle$,
calibrated on the two actual earlier proper rows.

## Genuine earlier repeat at 1 and actual fifth

Write the repeat height as $H+\delta$, $\delta\ne0$. Solving
$P_2$ fixes the pooled scalar tap at $1$ to
$1/2-\delta/(r-1)$ and the scalar tap into $r$ to
$\delta/[r(r-1)]$. The true cubic then gives
\[
 g_{\rm rep}=\eta\delta,\qquad \eta=(r-\tfrac12)/B .
\]
The actual $Ah=h/2+g$ chooses the split between the two
physical $1$ rows and fixes the repeat self tap
$1/2+H/(r-1)+\eta$. This regular chart takes $r\ne0,1,2,1/2$.
It does not require $H+\delta$ to be nonzero.
The two live distinct $g$ labels now give
$F_6=\langle h,g,cg\rangle$ by padding. Accordingly
$Ac^4-c^5/5=\frac95 h+g T_4(c)$ and $Ag=gR_0(c)$,
where $T_4,R_0$ are affine and calibrated from the actual
earlier proper rows.

At a separated $h=0$ clock $z$ with mark $g_z$, the scalar
$P_3$ law determines four pooled taps on $0,1,r,z$.
The actual $Ah=g_z$ splits the two existing physical $1$
coordinates (division only by $\delta$). If $W_1$ is their
pooled tap, the contribution of the marked repeat to $Ag$
is exactly $\eta(g_z-H W_1)$, independent of $\delta$.
The fourth scalar read and first $g$ action therefore reduce
to $\ell g_z+n=0$ and $a g_z^2+b g_z+c_0=0$.
The replay verifies from these two original outputs that the
undivided combination $a n^2-bn\ell+c_0\ell^2$ is
\[
 \frac{3z^3(z-r)(r-1)(z-1)}{100(r-2)(2r-1)^2}
       \big[(r^2-4r+1)z+r(r+1)\big]^2.
\]
So with separated clocks the physical solution uses
\[
 D=r^2-4r+1,\quad z=-\frac{r(r+1)}{D},\qquad
 g_z=-\frac{r^3(r+1)^2(2r-1)(5r^2-14r+5)}
                {36(r-1) D^4}.
\]
The first equation rules out $D=0$ under $r\ne0,-1$
(the value $r=-1$ would give a zero clock $z$).
The new scalar pivot is proportional to $U=r^2-3r+1$.
At either polar root $U=0$ the two affine terms vanish,
but the **original** marked residual is
$(33-12r)(g_z-(5/36-5r/12))^2/5$, with nonzero coefficient.
It is the same formula for $g_z$ in both embeddings.
No pole is inferred from the divided scalar equation.

## Exact literal rational fixture

Choose $r=1/3$, $\delta=-1/6$. The actual fourth height is zero
but its old marked value is $g_{\rm rep}=1/120\ne0$.
With $z=2$ the literal lower triangular rows, showing trailing
zeros only implicitly, are
\[
 \begin{pmatrix}
 0\\
 1/2&1/2\\
 4/27&-1/108&7/36\\
 0&1/20&3/4&1/5\\
 2&-2&-3&5&0
 \end{pmatrix}.
\]
The third and fifth have $g=-1/648,-1/3$ respectively.
Before counting any new quiet stage, the replay performs
an independent complete **85-tree** census on these rows
and checks the precise spans
$F_5=\langle h,g\rangle$, $F_6=\langle h,g,cg\rangle$,
$F_7=\langle h,g,cg,c^2g\rangle$. It verifies that the five
physical rows on the proposed $P_7+F_6$ coordinate feature
matrix are independent. In particular the two physical
$1$ rows have different actual low profiles, not just a
formal repeated node.

## Replay

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -

No repository runtime prerequisites; Python and SymPy suffice.
