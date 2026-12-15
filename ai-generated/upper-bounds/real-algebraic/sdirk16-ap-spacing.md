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

For any archived six-site hull $B$ with $\mathcal I(Y^jB)=0$
for $0\le j\le2$ and $\epsilon=\mathcal I(Y^3B)\ne0$, scalar
precision nine requires at least four new labels of **nonzero
pooled weight** outside its roots. Otherwise their set $S$ gives
the monic degree-nine polynomial
$$
 B(Y)Y^{3-|S|}\prod_{z\in S}(Y-z).
$$
It has integral $\epsilon$ but zero quadrature: it vanishes on
the pooled support, and a cancelling fibre contributes zero
even when its individual rows are not polynomial zeros.

In the two-port design this rules out $H=0,H_*/2,H_*,2H_*$
with output supported on the six prescribed reflected labels and
at most two additional labels. At $H=0$ or $H=H_*$ the AP gives
no new label; at $H=H_*/2$ it retains $Y_2=r$; at $H=2H_*$
it retains $Y_1=t$. Hence there are at most three new labels.
There is no assumption about physical merges or primitive
identities and no conclusion about other singularities.

Run `python3 -B sdirk16-ap-spacing.py` (requires SymPy for the
two symbolic payloads). It imports the three original hash-checked
inputs without copying or changing them, and uses their directed
seed box and exact symbolic arithmetic. It does not isolate or
sweep any new clocks. This is written mathematics with an exact
arithmetic replay, not a new Lean theorem.

## Releasing one old clock in the separate three-port design

The [three-port prototype](../../research/real-sdirk9-triple-port-altered-grade/README.md)
uses a different reverse decoder and three protected redirects.
Consider keeping five of its six archived reflected labels,
moving its last old reverse clock $S_*$, and adding three fresh
representatives. This would use $7+(3+9)-3=16$ stages, but fixes
only the support, not a tableau. In $Y=1-c$, assume the pooled
output support is contained in the five retained labels and the
four moved or added labels. The preceding test forces the latter
four, $z_1,\ldots,z_4$, to be distinct, off the old six, and of
nonzero pooled weight.

Let $B_5$ be the retained hull, $B_6=(Y-S_*)B_5$ and
$A=\mathcal I(B_5)=W^*_{S_*}B_5(S_*)$. The archived three
sextic moment equations pay scalar precision eight. Testing
the new monic degree-nine hull against that old quadrature
leaves only its value at $S_*$ plus the old discrepancy
$\epsilon=\mathcal I(Y^3B_6)$. Thus a necessary scalar condition is
$$
 \prod_{j=1}^4(S_*-z_j)=-\epsilon/A.
$$
Using the sealed [root box](../../research/real-sdirk9-triple-port-altered-grade/root.json)
(center divided by $2^{312}$, radius $2^{-160}$), form the
archived labels $G,R,S_*,1-Gv,1-Gw,1-Gz$ and integrate the hulls
coefficientwise by $\mathcal I(Y^k)=1/(k+1)$. Exact rational
intervals give $S_*\in[0.954445413,0.954445414]$ as the old
maximum, $\epsilon\in[1459275,1459276]\cdot10^{-12}$,
$A\in[2816589,2816590]\cdot10^{-9}$, and
$-\epsilon/A\in[-518101,-518100]\cdot10^{-9}$.

Keeping the old range is impossible since all factors would be
nonnegative. Separately, if all clocks are in $[0,1]$, one or
three of the four labels exceed $S_*$. Three would give product
magnitude at most $S_*(1-S_*)^3<10^{-4}$, too small. Exactly one
must therefore exceed $S_*$ in that interval. This is a scalar
restriction on this support change, not a stage or nonlinear-order
result.
