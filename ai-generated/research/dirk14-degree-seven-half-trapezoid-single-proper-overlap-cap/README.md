# Uniform fourth-off obstruction for the scaled half-trapezoid proper overlap

This rules out ordinary order fourteen **in the exact single-proper-overlap
localized-residual frame** of the
[scaled-Jacobi overlap theorem](../dirk14-degree-seven-half-trapezoid-scaled-jacobi-overlap/README.md).
It allows all real signs and all possible chronological placements in
that frame. Its hypotheses include one actual new origin off the old
measured hull, one nonzero shared physical label, six distinct proper
off labels, individually nonzero new weights, and the genuine
localized size-eight residual. The separate [positive five-row
prefix](../dirk14-degree-seven-half-trapezoid-scaled-overlap-third-off/README.md)
remains valid. The result is not an unrestricted width-twenty lower
bound and does not cover another overlap count, a repeat, or a different
size-eight normalization.

## Literal transfer to the off-coordinate array

Use the actual lower triangular weighted reverse matrix $\widehat A$.
The cited chronology makes its first rows the zero origin and the
shared proper row at $q$, followed by the six distinct nonzero
proper off rows. Let $x_1$ be the first off label. The actual
$\mathbf D_2$ is coordinate-local at $q$. With the true six-site
cofactor $\boldsymbol\theta$ and $\mathbf g=\boldsymbol\theta/\mathbf w$,
the shared donor tap into every off row is $k g_i$ for a fixed
nonzero $k$ (from the actual $M\mathbf D_2$).
For off outputs the scalar primitive errors through degree two
are zero, and the errors at degrees three, four, five are
$\mathbf g$ times polynomials of degrees $0,1,2$, respectively:
this is the actual $W_{10},W_9,W_8$ rank statement. The two actual
reads of $\mathbf g$ and $X\mathbf g$ on those rows are respectively
$\mathbf g P_1$ and $\mathbf g P_2$, since
$M\boldsymbol\theta\in W_9$ and $M(X\boldsymbol\theta)\in W_8$.
These two input vectors are zero at origin and shared $q$.

Remove the shared donor $k g_i$, and retap it to origin and $x_1$
as $(1-q/x_1) k g_i$ and $(q/x_1)k g_i$. Both donors occur by
the first off row (the latter is then its actual self), so this
is a real causal change on scalar and marked inputs. Its action
change on a scalar polynomial $p$ is exactly

$$
 k g_i\big((1-q/x_1)p(0)+(q/x_1)p(x_1)-p(q)\big).
$$

It preserves constant and linear actions. Its quadratic height
is $kq(x_1-q)g_i$, nonzero at every off row. For each marked
input the change is also a fixed multiple of $\mathbf g$,
because its original value at $q$ is zero and the replacement
values are at two fixed actual coordinates. Thus the affine
and quadratic bounds of the two marked multipliers persist.
We did not identify any old and new stage profile or
transport multiplication through a same-clock compression.

Rescale this real auxiliary array so its first proper clock is
$1$ (works also when $x_1<0$). Let $h$ be its *actual* quadratic
primitive defect, so the true first proper trapezoid has $h_1=1/6$.
For scalar inputs through degree five and the first two marks,
the transferred real row laws are

$$
\begin{aligned}
 \widetilde A p(x_i)&=Jp(x_i)+h_iK(p)(x_i),\\
 K(1)&=K(t)=0,\quad K(t^2)=1,\quad K(t^3)=3/2,\quad
 K(t^4)\in P_1,\quad K(t^5)\in P_2,\\
 \widetilde A h&=hR_0,\qquad
 \widetilde A(Xh)=hR_1,\qquad R_0\in P_1,\quad R_1\in P_2 .
\end{aligned}
$$

Here $Jp(x)=\int_0^x p(t)\,dt$ in the normalized reverse clock.
The constant cubic coefficient is inherited and its value
$3/2$ comes from that first true trapezoid. All proper heights
are nonzero. No marked read of $X^2 h$ is used.

## Third actual proper row, including the polar square

Write $r$ for the second proper clock. Its actual scalar
$P_2$ rule and vanishing cubic hull give

$$
 h_r=\frac{r^3(2-r)}{6(2r-1)} .
$$

The original cubic hull is inconsistent at $r=1/2$
and gives forbidden zero height at $r=2$, so neither
is dropped by a division. Clocks $0,1,r$ are distinct.
The actual rows at $1,r$ determine $K(t^4)$ and $R_0$
by affine interpolation of their genuine output ratios.

At a proposed third proper clock $t$, let $H$ be its
unknown actual height. Use the scalar hull
$P=x(x-1)(x-r)(x-t)$. Its output is zero, so
$U_3=V_3H$ with $U_3=-JP(t)$ and $V_3=K(P)(t)$.
Put

$$
 D=r^2-4r+1,\quad F=r^2-3r+1,\quad E=5r^2-14r+5,\qquad
 V_{3,n}=(4r^2-13r+4)t+r^2+r .
$$

Then $V_3=V_{3,n}/[10(r-2)]$. Let $G_2$ interpolate the
true first three height inputs (origin, $1,r$), and
$C=x(x-1)(x-r)$. On the four donors of this prospective
row the original marked input is
$G_2+(H-G_2(t))C/C(t)$. Multiply its actual read
equation by the earned $C(t)$ before any elimination.
When $V_3\ne0$, substituting $H=U_3/V_3$ gives exactly

$$
 -\frac{t^4(r-t)^2(t-1)^2(Dt+r^2+r)^2}
             {2(2r-1)V_{3,n}^2}.
$$

Every separated regular candidate is therefore

$$
 z=-r(r+1)/D,\qquad
 h_z=\frac{r^3(r-2)(r+1)^2 E}{6D^4}.
$$

If $D=0$, the necessary numerator $r(r+1)$ would
also be zero, impossible in that stratum. A zero
$r+1$ gives the forbidden clock $0$, and $E=0$
gives forbidden height zero.

If $V_3=0$, also $U_3=0$. The exact resultant in $t$
has only the possible factors $r,\ r+1,\ 2r-5,\ 5r-2,\ F$.
Already exclude $r=0$; the next three yield collisions
$t=0,r,1$, respectively. When $F=0$ the only scalar
polar is $t=r+1$. In the original multiplied marked
equation the entire expression specializes, in the
quadratic field, to

$$
 (1/2-r)\big(H-5(r-1)/6\big)^2 .
$$

This gives the same $z,h_z$ as the displayed
rational formulas, in both real embeddings, without
dividing by $V_3$. In particular $D,E$ are live and
the original scalar $P_3$ row is valid also at the polar.
All the actual third-row low data used below are now
fixed uniformly.

## No fourth proper row: regular and all original polar cases

The scalar $K(t^5)$ and the marked $R_1$ are calibrated
from the three actual proper rows $1,r,z$, with nonzero
heights. The true normalized row on these labels
is defined by its unique proper $P_3$ fits, not by
any arbitrary interpolation of higher rooted order.

Let $G_3$ interpolate the four old height values on
$0,1,r,z$. For a candidate fourth nonzero clock $t$,
let $C=x(x-1)(x-r)(x-z)$ and now set
$U_4=-J(C(x)(x-t))(t)$, $V_4=K(C(x)(x-t))(t)$.
The true scalar $P_5$ action on this hull requires
$U_4=V_4 H$. Define $V_{4,n}=10(r-2)DE V_4$; the
multiplier contains only already guarded factors.

The centered second mark $Xh-t h$ has actual donor
input $(x-t)G_3(x)$: the new self entry is zero, so
this identity holds even if its independent height
is unknown. It gives the necessary original equation

$$
 J((x-t)G_3)(t)+H\big(K((x-t)G_3)(t)-R_1(t)+tR_0(t)\big)=0 .
$$

For $V_4\ne0$, substitute $H=U_4/V_4$. Its exact factor
is

$$
 -\frac{t^3(r-t)(t-1)(Dt+r^2+r)^3}
           {6(2r-1)V_{4,n}} .
$$

It has only the forbidden clocks $0,1,r,z$.

If $V_4=0$ we instead require the original $U_4=0$.
The exact resultant, after excluding already guarded
nonzero factors, has four possible irreducible factors
in the earlier real clock $r$:

| Factor | Monic gcd of the two original undivided scalar polynomials in the factor field |
| --- | --- |
| $r^2-3r+1$ | $t-z$ |
| $7r^2-22r+7$ | $t-z$ |
| $r^3-4r^2+6r-7$ | $t-r$ |
| $7r^3-6r^2+4r-1$ | $t-1$ |

The exact gcd identities are in the irreducible
quotients, so hold in each real embedding. Hence
all original scalar-polar candidates collide before
another marked read is needed. The required fourth
distinct proper off row cannot exist. This closes
the stipulated single-overlap frame but not another
physical rank pattern.

## Replay

The exact rational identities, original resultants and
four small factor-field gcds require only Python and
SymPy. No numerical root fitting or internal tableau
repository import is used in the arithmetic replay.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
