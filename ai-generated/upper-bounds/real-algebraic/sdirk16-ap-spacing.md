# A one-spacing obstruction for a sixteen-stage strict SDIRK design

The [archived AP/AP method](sdirk14-order9-movable-double-merge/README.md)
keeps its exact order-nine construction and sealed inputs. In its
two-bank design, keep the six-row forward bank, common diagonal $G$,
fourth reverse clock $C_*$ and two literal protected mergers. Move only
the reverse arithmetic-progression spacing $H$, add two new scalar
sites, and retain the archive's one-line raw reverse discrepancy rule.
The virtual count is $6+(4+8)=18$, with two exact diagonal-twin
redirects. **No guarded spacing in this design gives ordinary order
ten.** This is not a general sixteen-stage exclusion.

## The scalar and early mixed equations

Use physical reflected clocks
$Y_0=G, Y_1=G+H, Y_2=G+2H, Y_3=C_*,Y_4=1-Gv, Y_5=1-Gw$, with protected forward ports $v,w$.
Write $H_*$ for the archived spacing, $r=G+H_*$, $t=G+2H_*$,
and $B_H$ for the six-site hull. Let $Q_4$ be the hull of the
four fixed sites, and $W_i^*$ the archived cardinal masses.
The old rule pays degree eight and
$\epsilon=\mathcal I(Y^3B_{H_*})\ne0$, where
$\mathcal I f=\int_0^1 f(Y)\,dY$.

Put $A_r=W_r^*Q_4(r)$, $A_t=W_t^*Q_4(t)$ and
$\alpha=A_r(H-H_*)(2H-H_*)$, $\beta=2A_t(H-H_*)(H-2H_*)$.
For the monic quadratic $q$ of the two added sites,
$B_8=B_H q$. Degree-nine quadrature requires
$\mathcal I(B_8)=\mathcal I(YB_8)=0$. The old quadrature makes
these $\alpha q(r)+\beta q(t)=0$ and
$r\alpha q(r)+t\beta q(t)+\epsilon=0$. With
$D_H=(H-H_*)(2H-H_*)(H-2H_*)$, they give
$$
 D_H q(Y)=D_H(Y-r)(Y-t)
 -\frac{\epsilon}{H_*^2}\left[
 \frac{H-2H_*}{A_r}(Y-t)+\frac{2H-H_*}{2A_t}(Y-r)\right].
$$
On eight distinct sites these conditions pay degree nine by cardinal
interpolation (the shared
[`exact_two_more`](../../lean/RKCert/ReviewedNative/PaidNodalQuadrature.lean#L48)
identity). No positivity is needed.

Keep the unprotected reverse live order $0,2,1,3,6,7$, then the
isolated protected sites $4,5$. With $\nu_i=\mathcal I(B_8/(Y-Y_i))$,
the one-line rule on the archive's two actual excess inputs $K$
gives the second live row only one previous tap. Its two target
values $\nu_0\boldsymbol\mu_0-\nu_2\boldsymbol\mu_2$ must be
proportional to $K(1)$, where
$\boldsymbol\mu_i=(J-I)K(Y_i/G)$ in unit reverse clocks.
To compute this determinant, use the cubic interpolants of the
actual reverse $g$ and $xg$ as a basis instead: the decoder removes
a leading multiple of the $g$ interpolant, and the normalized
$g$ interpolant is the cubic deficit. The basis change is invertible.
Both interpolants equal $g_1=1/2$ at the first site. The test reduces
to $\nu_0\mu_1 Z-\nu_2\mu_{2a-1}Z=0$ with $a=1+H/G$,
$\mu_x=E_x(J-I)$ and
$Z=(X-1)\operatorname{Interp}_{a,2a-1,C_*/G}(g_2,g_3,g_4)$.

The two shifted values of $Z$ have a common guarded factor with
polynomial payloads of degrees six and ten in $a$, computed symbolically
from the sealed AP formulas. To clear the other denominators put
$L=W_0^*(G-C_*)(G-Y_4)(G-Y_5)$. Evaluating the degree-seven cardinals
against the old quadrature gives
$$
 \nu_0=2LH^2 q(G)+\epsilon/(2H_*^2),\qquad
 \nu_2=\epsilon/[2(H-H_*)(2H-H_*)],\qquad
 q(G)=2H_*^2+2\epsilon/(H_*\alpha)+\epsilon/(H_*\beta).
$$
After multiplication by $D_H$, their degrees in $\lambda=H/G$
are five and one. The resulting one-tap numerator $P(\lambda)$
has degree eleven. This is necessary for the chosen one-line rule,
not a universal rooted order condition.

## One actual order-ten read and its incompatibility

Work first with unit diagonal and forward clocks $x=(1-Y)/G$.
The forward $g=Ax-x^2/2$ has rooted grade two and zero
formal model. Take the actual grade-four derivative combination
$V=x^4+u x^2g+v_1g^2$, with formal model $X^4$. With the fixed
forward decoder $D_f$ set $h=D_fV-X^4$ on the head. It vanishes at
both protected clocks by literal evaluation and their purity.
The fixed cubics $D_f(x^2g),D_f(g^2)$ are independent (their
degree-two/degree-three minor is checked) and vanish at the
protected pair. Evaluation at any two distinct added clocks off
that pair is thus invertible: otherwise a nonzero cubic has four
distinct roots. Choose $u,v_1$ to zero $h$ at both added clocks.
It is then the negative monic hull of these four complement
forward clocks.

The output $b^\top C^4AV$ is a genuine order-ten rooted combination
(one size-five child and four leaves), with physical target $1/50$.
The decoder feed $(EJ-TE)D_f$ and the exact size-five suffix model
give primitive error $(EJ-TE)h$. Transpose the weighted suffix
transport to the raw reverse operator. For $f(y)=(1/G-y)^4$,
$r_f=D_r(f|_{\rm old})$ and $R=f-r_f$, scalar integration by parts
turns this read into the pairing of $h$ with $FJR-SFR$. Here $F$
is weighted evaluation and $S$ is the causal group operator; its
grouped law is $MLf=FJr_f+SFR$. The integration by parts uses only
degree-nine scalar moments, since $h$ has degree four.

On the old four reverse sites, $R$ is a multiple of the actual
quadratic defect by the decoder frame $(1,y,y^2,g)$.
The old values of $K_1=y^3-D_r(y^3)$ give the same nonzero line.
Subtracting a suitable multiple of $K_1$ from $R$ leaves the monic
old quartic. At the four earliest unprotected live rows, its site
values are killed by $S$ regardless of spare taps, since they
see only those old labels. The complement has $h=0$. The
remaining $K_1$ discrepancy line is killed by the degree-four
cardinal sum $\sum_i h((1-Y_i)/G)/B_8'(Y_i)=0$.

Writing $Q_{\rm old}=\prod_{i=0}^3(Y-Y_i)$ and
$Q_{\rm port}=(Y-Y_4)(Y-Y_5)$, the literal physical order-ten
error is $-\mathcal I(Q_{\rm port}q\,J Q_{\rm old})$:
$h$ contributes $-G^{-4}$, the reverse primitive contributes
$G^{-5}$ and the physical grade-nine scaling gives $G^9$.
After clearing $D_H$ its numerator is
$$
 U(\lambda)=-\mathcal I\bigl(Q_{\rm port}(D_Hq)JQ_{\rm old}\bigr).
$$
Here $Q_{\rm old}=(Y-G)(Y-C_*)[(Y-G)^2-3H(Y-G)+2H^2]$, so
$U$ has degree at most five; the replay verifies equality.
The outward exact certificate puts the 16-by-16 Sylvester
determinant of $P,U$ in $[19493,19494]\cdot10^{-110}$ over the
actual sealed real coefficient box, with every pivot separated.
Thus no root is shared, including with multiplicity.

The scope assumes defined AP formulas and nondegenerate reverse
frames, the nonzero common shifted factor, $G D_H\ne0$, distinct
AP and eight real scalar sites, nonzero actual weights, and the
stated two merges and grouped discrepancy. A repeated or coincident
added site is outside this chart; an otherwise distinct clock at
zero causes no division. The resultant itself gives no conclusion at
a singular spacing or for unrestricted stage counts.

## Scalar obstruction at four degenerate spacings

At $H=0,H_*/2,H_*,2H_*$, order ten is already impossible if all
nonzero output weights remain at the six prescribed reflected labels
$Y_0,\ldots,Y_5$ and at most two additional labels. Let $S$ be the
set of supported reflected labels outside the archived six-site hull
$B_{H_*}$. At $H=0$ or $H=H_*$ the AP gives no new label. At
$H=H_*/2$ it retains $Y_2=r$, and at $H=2H_*$ it retains $Y_1=t$.
Thus $|S|\le3$. The monic degree-nine polynomial
$$
 B_{H_*}(Y)Y^{3-|S|}\prod_{z\in S}(Y-z)
$$
vanishes at every nonzero-weight stage. Its integral is the archived
$\epsilon\ne0$, since $\mathcal I(Y^jB_{H_*})=0$ for $0\le j\le2$.
This contradicts the scalar quadrature of order ten in the reflected
clock $Y=1-c$. Coincident stages may retain independent weights or
be pooled; this argument assumes neither physical merges nor any
primitive identities. Other singularities and additional output
support are outside this corollary.

Run `python3 -B sdirk16-ap-spacing.py` (requires SymPy for the
two symbolic payloads). It imports the three original hash-checked
inputs without copying or changing them, and uses their directed
seed box and exact symbolic arithmetic. It does not isolate or
sweep any new clocks. This is written mathematics with an exact
arithmetic replay, not a new Lean theorem.
