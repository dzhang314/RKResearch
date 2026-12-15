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

### A rank obstruction before the grouped reverse equations

The three-port design cannot give order ten in **fifteen stages**, even
if both later old reverse clocks move and one abandons the archived
grouped reverse equations. With the archived reverse decoder and the
first two live clocks fixed, it cannot give order ten in **sixteen
stages** either. These are restrictions on the specified three-port
design, not on all strict SDIRK methods.

For the first claim keep the seven-row forward head, common diagonal
$G$, three exact twin redirects, and a suffix with the archive's exact
forward feed through tree size five. Let $B$ be the forward suffix
primitive in reverse chronological coordinates and assume a lower
triangular reverse primitive $L$ with diagonal $G$ satisfying
$$
 \sum_i b_i u_i(B\mathbf v)_i=\sum_i b_i(L\mathbf u)_i v_i
 \tag{A}
$$
for the actual virtual suffix weights $b_i$. In the archive, nonzero
individual weights allow literal weighted transposition; if any
weight is zero, (A) is still an assumption. All three protected
columns of $L$ are unread by the unprotected rows. No hypothesis on
the number of scalar sites, the signs of the weights, or a reverse
decoder is needed.

Write $P(Y)\coloneqq\prod_{i=1}^3(Y-p_i)$ for the hull of the three
fixed reflected port labels $p_i$. The [head's actual null sources
through size five](../../research/real-sdirk9-triple-port-altered-grade/README.md#a-third-protected-port-at-net-zero-stage-cost)
realize both $P$ and $YP$ on the suffix, by the exact feed. They
remain zero on the head under multiplication by $I-C$ or extension.
An order condition for an extension or a root leaf attachment costs
at most one additional vertex. Thus up to five such operations are
available. Transposing their suffix matrices against the actual
weights reverses the word, and the corresponding formal operation
for a transposed primitive is $JK(Y)\coloneqq\int_0^Y K(x)\,dx$:
in the reflected variable the forward integral runs from $Y$ to $1$.
This transposition uses a bilinear weighted sum, not positivity. The
exact twin redirects preserve the rooted weights, so the calculation
can be made before contraction.

After deleting the protected reverse coordinates, write $C_r$ for
the diagonal matrix of reflected clocks and define $q_i\coloneqq
b_iP(Y_i)$ using the physical reverse weights $b_i$. A reverse word
of length at most four produces a vector $\mathbf v$ and a model
polynomial $K$ from $(\mathbf1,1)$ by $(C_r,Y)$ and $(L,J)$.
The preceding tests give
$$
 \begin{pmatrix}
 \mathbf q^{\mathsf T}\\ \mathbf q^{\mathsf T}C_r\\
 \mathbf q^{\mathsf T}C_r^2\\ \mathbf q^{\mathsf T}\! L\\
 \mathbf q^{\mathsf T}C_rL
 \end{pmatrix}\mathbf v
 =
 \begin{pmatrix}
 \mathcal I(PK)\\ \mathcal I(YPK)\\ \mathcal I(Y^2PK)\\
 \mathcal I(PJK)\\ \mathcal I(YPJK)
 \end{pmatrix}.
 \tag{1}
$$
The third test uses $YP$ followed by one additional mark, so it
also costs only five operations on a size-five source. All five
formulas extend to linear combinations of words. On the five
monomial columns the determinant lies in
$[-15119180,-15119179]\cdot10^{-24}$ by the sealed root box:
column $j=0,\ldots,4$ is
$(m_j,m_{j+1},m_{j+2},m_{j+1}/(j+1),m_{j+2}/(j+1))^{\mathsf T}$,
where $m_j=\mathcal I(PY^j)$. Thus the five rows are independent
and kill all length-at-most-four vectors of zero model.

Conversely, there are four independent vectors of zero model.
The [same commutator as in the word stage floor](../../lean/RKCert/ReviewedNative/NonsingularACWordStageFloor.lean)
does this without fitting any reverse taps:
$$
 H\coloneqq C_rL-LC_r-L^2 .
 \tag{2}
$$
It is invertible (triangular with diagonal $-G^2$) and raises
the word length by at most two while killing the model, since
$YJ-JY=J^2$. Apply it to $\mathbf1,C_r\mathbf1,C_r^2\mathbf1,
H\mathbf1$. The first three are distinguished by (1), and
$H\mathbf1$ is nonzero and has zero model. This gives at least
$5+4=9$ unprotected reverse rows, hence at least $7+9=16$
stages after the three redirects.

### Exclusion at sixteen stages with the archived reverse decoder

Only in this part use the grouped design with six distinct
live sites disjoint from the three isolated protected sites.
Use three old rows and one fresh representative per site.
Each live site has nonzero pooled mass and nonzero fresh share. Keep the first two old and first two live group clocks at
$G,R$ in that order, and put the moved third old clock at a
distinct live site. The three fresh live labels other than the old
ones are unrestricted. Keep the degree-one reverse decoder, but
do not impose the prototype's particular taps or any pointwise
exactness through length three.

From now on use the unit coordinate $X=Y/G$ and divide the reverse
primitive $L$ by $G$; $J$ is integration in $X$ and
$\mu_y K=(JK)(y)-K(y)$. Let $\mathbf x=L\mathbf1$ be the literal
unit clocks. Write $M$ for the normalized signed means of physical
rows, $E$ for evaluation at the six live sites, and $S$ for the
unit lower triangular grouped transport there. The assumed
literal row identity and decoder are
$$
 \begin{aligned}
 ML&=EJD_r+S(M-ED_r),\\
 D_r\mathbf1&=1,\qquad D_r\mathbf x=X,\qquad D_r\mathbf g=0,\\
 \mathbf g&\coloneqq L\mathbf x-\mathbf x^{\odot2}/2,\qquad
 \mathbf d\coloneqq L\mathbf x^{\odot2}-\mathbf x^{\odot3}/3.
 \end{aligned}
 \tag{3}
$$
Here $D_r$ uses only the three old rows, where it has the archived
frame $(\mathbf1,\mathbf x,\mathbf g)$. The physical row sums
agree with the assigned clocks: (3) on constants gives
$ML\mathbf1=EX$, the old row sums are prescribed, and the unique
fresh share at each live site is nonzero. In a vector expression,
multiplication by $X$ means multiplication by the appropriate
diagonal clock matrix; it commutes with taking a same-clock mean.

Equality in the rank count gives exactly four independent
length-at-most-four vectors of zero model. Their projection onto
the first three physical reverse rows has rank three: apply (2)
to the first three clock monomials and use the distinct old
clocks and the invertible leading block of $H$. Let $Z$ be the
space of means of such vectors whose first three physical
coordinates are zero. Then $\dim Z\le1$. Also $Z$ is annihilated
by the row of pooled weights times $P$ by (1). Every entry of
that row is nonzero. Therefore if both $\mathbf u$ and
$X\mathbf u$ belong to $Z$, then $\mathbf u=0$: otherwise
$\mathbf u$ is a singleton-supported eigenvector of the diagonal
matrix of distinct live clocks, which the row cannot kill.

By (3) the means of $\mathbf g,X\mathbf g,X^2\mathbf g,L\mathbf g$
are all zero. If $g_3\ne0$, the first three of these vectors span
the three old coordinates, because $g_1,g_2,g_3$ are nonzero.
If $g_3=0$ but $(L\mathbf g)_3\ne0$, use
$\mathbf g,X\mathbf g,L\mathbf g$ instead. In either case the
mean $\mathbf u=M\mathbf d$ and its mark $X\mathbf u$ belong to
$Z$: subtract the required combinations of the zero-mean vectors
to cancel the old coordinates. Consequently $M\mathbf d=0$
in these cases.

All zero-model word vectors of length at most three are
generated by $\mathbf g,X\mathbf g,L\mathbf g,\mathbf d$:
expanding the length-three words using $L\mathbf1=\mathbf x$
leaves exactly these defects and the clock monomials. Whenever
$K$ of degree at most three has its old values in the span of
those four profiles, subtract them from $K(\mathbf x)$ to get
an old-null word combination of model $K$ and mean $EK$. Its
primitive minus the literal clock evaluation $(JK)(\mathbf x)$
is a zero-model word of length at most four. Cancel its old coordinates using
the same zero-mean spanning set of length at most four as
before. It follows from (3) that $SEK-EJK$ belongs to $Z$.

The first two live rows, at $1,a=R/G$, have only one possible
strict tap between them. On $K(1)=0$ the first two entries of
$SEK-EJK$ are therefore $-\mu_1K,-\mu_a K$. If the old
zero-model span at length three has rank three, take
$K=X-1,X(X-1)$: the two rows have nonzero determinant. That
already contradicts $\dim Z\le1$.

Otherwise the three old rows have pure rank two. If the third
old clock is $b$, write its strict taps as $(b-1-t,t)$.
Here $g_1=1/2$, $g_2=2a-1-a^2/2$, and
$g_3=2b-1-b^2/2+t(a-1)$. The rank-two span is
$(\mathbf g,X\mathbf g)$ on those rows. The first two rows
fix $L\mathbf g=\mathbf g+(X-1)\mathbf g/(2g_2)$ and
$\mathbf d=2(L+X)\mathbf g/3$ on the old block.
At row three the second relation factors as
$3d_3-2((L\mathbf g)_3+bg_3)=2t(a-1)(2a-b-1)$.
If $t=0$, the first relation is
$(a-b)(b-1)(a+b-4)=0$. Substituting $b=2a-1$ in
the first relation otherwise gives the two possibilities
$$
 (b,t)=
 \left(2a-1,\frac{-2(a-1)(3a-5)}{a^3-7a^2+10a-2}\right),
 \quad (4-a,0).
$$
Now $K=(X-1)h$, $h\in\mathcal P_2$, has correctable old values
exactly when $g_3h(a)-g_2h(b)=0$. The $3\times3$ determinant
on $h=1,X,X^2$ of the two rows $\mu_1K,\mu_a K$ and this
constraint is respectively in $(-1076,-1075)$ and $(98,99)$.
Thus the two rows remain independent on the allowed inputs,
contradicting $\dim Z\le1$ in both cases.

It remains to check $g_3=(L\mathbf g)_3=0$, where the previously
used zero-mean vectors need not span the old block. Directly
from the third row, $t=(b-1)/((a-1)(a-3))$, so the possible
third clocks satisfy
$$
 b^2-4b+2-\frac{2(b-1)}{a-3}=0.
 \tag{4}
$$
Write $Q=X^2-D_r\mathbf x^{\odot2}=(X-b)(X-r)$.
Its old evaluations are proportional to $\mathbf g$, by
the decoder frame. Their values at $1,a$ give
$r=(2g_2(1-b)-a(a-b))/(2g_2(1-b)-(a-b))$.
Thus $\mathbf u=M\mathbf d=SEQ-EJQ$ by (3), with
$u_1=2/3-(b+r)/2$. The vector $(X-b)\mathbf u$ is in
$Z$: $(X-b)\mathbf d$ is already zero on the third old row,
and the first two old coordinates can be removed by
$\mathbf g,X\mathbf g$ without changing the means.

For $K_j=(X-b)(X-1)X^j$, $j=0,1$, use the same two
profiles to remove its first two old values; its third is
already zero. Apply $L$, subtract the clock polynomial
$JK_j$, and add $(JK_j)(b)\mathbf d/d_3$ to remove the
third old value, where $d_3=b^2+b-1+t(a^2-1)-b^3/3$.
Corrections on the first two old rows again have zero mean.
This puts $SEK_j-EJK_j+(JK_j)(b)\mathbf u/d_3$ in $Z$.
Since $(1-b)u_1\ne0$, its first two coordinates must be
proportional to those of $(X-b)\mathbf u$. Eliminating the
proportionality factors forces a zero determinant of these
two rows on $j=0,1$:
$$
 \mu_a K_j,\qquad
 (a-b)d_3\mu_1 K_j+(1-a)u_1(JK_j)(b).
 \tag{5}
$$
The exact interval replay brackets both roots of (4) in
$(0.715595435,0.715595436)$ and $(4.516117969,4.516117970)$
using opposite endpoint signs. It checks the divisions,
$d_3\ne0$ and $(1-b)u_1\ne0$, and puts the determinants in
$(0.392,0.393)$ and $(10.747,10.748)$. This excludes the last
case, without assuming interior clocks or sign restrictions.

Run `python3 -B sdirk16-triple-port.py` from this directory
for the exact rational interval checks. It reuses the sealed
three-port arithmetic and root proof, without changing that
packet. The reasoning above is written mathematics; no new
Lean theorem or unrestricted SDIRK10 bound is claimed.

### Allowing both later old reverse clocks to vary

Keep the assumptions of the preceding sixteen-stage exclusion except
that the common second old and live clock is an arbitrary $a\ne1$ in
the coordinate $X=Y/G$. The third old clock $b$ may be any other live
site. In particular the seven-row head, exact feed, weighted adjoint,
isolated protected redirects, distinct live sites off the ports with
nonzero pooled masses and fresh shares, and grouped decoder (3) with
its invertible old frame all remain in force. This does not tighten the unrestricted
strict SDIRK10 stage bounds.

Let $t$ be the second strict tap in old row three, so its strict taps
are $(b-1-t,t)$. The calculations below use
$$
 g_1=\tfrac12,\qquad
 g_2=2a-1-a^2/2,\qquad
 g_3=2b-1-b^2/2+t(a-1).
 \tag{6}
$$

**When $(g_3,(L\mathbf g)_3)\ne(0,0)$.**
The five zero-mean profiles $\mathbf g,X\mathbf g,X^2\mathbf g,
L\mathbf g,XL\mathbf g$ span the three old coordinates in length
at most four. If $g_2\ne0$, use the first three when $g_3\ne0$,
or $\mathbf g,X\mathbf g,L\mathbf g$ otherwise. If $g_2=0$,
$(L\mathbf g)_2=(a-1)/2\ne0$; use $\mathbf g,X\mathbf g,
L\mathbf g$ when $g_3\ne0$, or $\mathbf g,L\mathbf g,
XL\mathbf g$ otherwise. The means vanish by (3) and same-clock
multiplication. Correcting $\mathbf d,X\mathbf d$ on the old block
then puts $M\mathbf d,XM\mathbf d$ in $Z$, hence $M\mathbf d=0$.

The old restrictions of $\mathbf g,X\mathbf g,L\mathbf g,\mathbf d$
span all old zero-model profiles through length three. For $K$
of degree at most three whose old values are in this span,
subtract those old values using these now zero-mean profiles.
After applying $L$ and subtracting the clock evaluation of $JK$,
the length-four corrections above clear the old block again.
Thus $SEK-EJK\in Z$. For $K(1)=0$ its first two coordinates
are $-\mu_1 K,-\mu_a K$. If the old length-three span had rank
three, use $K=(X-1)X^j$, $0\le j\le2$. The first two minors of
these two rows have gcd $a-1$, so their rank is two, contradicting
$\dim Z\le1$. The old span has rank at least two (use
$\mathbf g,X\mathbf g$ when $g_2\ne0$, and $\mathbf g,L\mathbf g$
otherwise). It therefore has rank two.

Write $Q=X^2-D_r\mathbf x^{\odot2}$. The decoder frame implies
$Q(\mathbf x)$ on the old block is proportional to $\mathbf g$.
The grouped identity gives $M\mathbf d=SEQ-EJQ=0$, so the first
row forces the $X$ coefficient of $Q$ to be $-4/3$. If $g_2=0$,
$g_3\ne0$ would already give rank three, as above. For $g_3=0$,
$Q=(X-a)(X-b)$, and $d_2=(a-1)/3$ with
$(L\mathbf g)_2=(a-1)/2$ gives $3d_3=2(L\mathbf g)_3$ from
the old span $\mathbf g,L\mathbf g$.

If $g_2\ne0$, the old span is $\mathbf g,X\mathbf g$.
The first two old rows determine
$L\mathbf g=\mathbf g+(X-1)\mathbf g/(2g_2)$ and
$3\mathbf d=2(L+X)\mathbf g$ there and hence throughout that block.
Thus in both cases the third row satisfies
$$
 0=3d_3-2\bigl((L\mathbf g)_3+b g_3\bigr)
   =2t(a-1)(2a-b-1).
 \tag{7}
$$
For $g_2=0$ this gives $b=2a-1$ or, if $t=0$, $b=4-a$:
in the latter case $a,b$ are the two roots of $X^2-4X+2$.
Neither candidate has $a+b=4/3$ at a root of this quadratic,
contrary to the required $X$ coefficient of $Q$.

For $g_2\ne0$, the third old row of the $L\mathbf g$ relation
gives $b=4-a$ if $t=0$, or
$t=-2(a-1)(3a-5)/(a^3-7a^2+10a-2)$ if $b=2a-1$.
The undivided equation cannot hold with zero denominator:
$a\ne1$ would force $a=5/3$, where the denominator is $-4/27$.
The two old equalities $Q(a)=2g_2Q(1)$ and $Q(b)=2g_3Q(1)$
first determine the constant term $-2(a+1)/(3(a-3))$
(the undivided first equality forbids $a=3$), then force $a=2$
for $b=4-a$ and $4a^2-7a+1=0$ for $b=2a-1$. The former is a
collision. In the latter branch $K=(X-1)h$ with $\deg h\le2$
is correctable exactly when $g_3h(a)-g_2h(b)=0$.
Append this constraint to the two rows $\mu_1 K,\mu_a K$.
Their determinant on $h=1,X,X^2$ must vanish since $\dim Z\le1$.
After removing nonzero factors, the resulting sextic has
remainder $(885-2039a)/512$ modulo $4a^2-7a+1$. This cannot
vanish at a root of the quadratic, which has no rational roots.

**When $g_3=(L\mathbf g)_3=0$.**
Project the four-dimensional zero-model space through length four
onto the third old coordinate and the first two live means:
$$
 \pi(\mathbf v)\coloneqq(v_3,(M\mathbf v)_1,(M\mathbf v)_2)^{\mathsf T}.
 \tag{8}
$$
The kernel contains $\mathbf g,L\mathbf g$, independent since their
first two old values have determinant $(a-1)/4$. They can also
correct any first two old values, leaving $\pi$ unchanged. Thus the
image has dimension at most two, whether or not $g_2$ vanishes.

The two third-row equations give, without any division by $g_2$,
$$
 \Delta\coloneqq b^2-4b+2,\qquad
 (a-3)\Delta=2(b-1),\qquad (a-1)(a-3)t=b-1 .
 \tag{9}
$$
Here $b\ne1$ ensures $\Delta,a-3\ne0$. After substituting
$a=3+2(b-1)/\Delta$, the old frame determinant is
$b^2(b^2-3b+1)/\Delta^2\ne0$.
Put $z=S_{21}$. For the three polynomials $K_j=(X-b)X^j$,
$0\le j\le2$, correct their first two old values using
$\mathbf g,L\mathbf g$ (the third is already zero), apply $L$, and
subtract the clock evaluation of $JK_j$. The projections are
$$
 \mathbf v_j\coloneqq
 \bigl(-(JK_j)(b),-\mu_1K_j,zK_j(1)-\mu_a K_j\bigr)^{\mathsf T}.
 \tag{10}
$$
The old input vanishes and its means equal $EK_j$, so these entries
follow from triangularity and (3). The degree of $K_j$ is at most
three, and the primitive costs one additional letter.

The polynomial $Q$ above is $(X-b)(X-r)$ with
$r=(b^3-6b^2+12b-4)/b^2$, by the old frame. The primitive defect
of $Q$ corrected to old zero differs from $\mathbf d$ only by
multiples of $\mathbf g,L\mathbf g$, since $D_r\mathbf x^{\odot2}$
is affine. Consequently, writing $(d_3,u,v)^{\mathsf T}=
\mathbf v_1-r\mathbf v_0=\pi(\mathbf d)$, the image also contains
$$
 (b d_3,u,av)^{\mathsf T}
 \quad\text{and}\quad (b d_3,u,v+zu+(a-1-z)d_3)^{\mathsf T}.
 \tag{11}
$$
The first is the projection of $X\mathbf d$. For the second correct
$\mathbf d$ to the constant $d_3$ on the old block, then apply $L$.
Triangularity gives the third old value $b d_3$, and (3) gives the
two means using the constant decoder value $d_3$.

The three determinants with first two columns $\mathbf v_0,\mathbf v_1$
and third column $\mathbf v_2$ or one of (11) all vanish.
Their numerators are affine in $z$. Eliminating $z$ from the first
against the other two gives resultants whose gcd is, up to a
nonzero rational factor,
$$
 b^2(b-2)(b-1)^3(b^2-5b+2)\Delta^3(b^2-3b+1).
$$
This cannot vanish: $(b-2)(b^2-5b+2)=(b-a)\Delta$ and the other
factors are excluded by the frame and distinct clocks. The
[exact replay](sdirk16-movable-clocks.py) checks the denominator
guards and all polynomial identities. This closes only the stated
sixteen-stage architecture; the real strict SDIRK10 interval remains
15–17. The proof is written mathematics with exact algebra, not Lean.

### Separating the old and live reverse chronologies

Keep the sixteen-stage hypotheses of [the movable-clock argument](sdirk16-ap-spacing.md#allowing-both-later-old-reverse-clocks-to-vary), except for the link between the old and live chronologies. Write the old clocks as $1,a,b$ and the first two distinct live clocks as $y,z$, all in units of $G$. The other four live clocks can be in any order. The three old labels still occur among the six live ones.

* **No permutation works** if both $y,z$ are old labels. In particular, one must introduce a label outside the old three in one of the first two live positions.
* If $y=1$ but $z$ is completely free, **at most twelve real triples** $(a,b,z)$ survive the first-two-row conditions. In six or fewer, $z$ has algebraic degree six; in the other six or fewer, it has degree sixteen. In particular no rational $z$ can work.

These are necessary conditions in the specified seven-row-head, three-port grouped architecture, not existence claims or a new unrestricted strict SDIRK10 bound.

**Regular case.** Suppose $(g_3,(L\mathbf g)_3)\ne(0,0)$. The proof of $M\mathbf d=0$ and the rank-at-most-one restriction on $SE-EJ$ on correctable cubics in the linked argument use no live ordering. We first exclude old pure rank three through length three, in which case every cubic is correctable. On $(X-y)X^j$, $j=0,1,2$, the first two rows are $-\mu_y,-\mu_z$. For $y\ne0$, divide their minors on columns $(0,1),(0,2)$ by $y^2(z-y)$. They become
$$
 \frac{yz-y-z^2+3z}{6},\qquad
 \frac{2y^2z-2y^2+yz^2-3z^3+12z^2}{24}.
$$
Their resultant in $z$ is $y^2/6912$. For $y=0$ the first row is evaluation at zero, so the second must vanish on both $X,X^2$, requiring $z=2$ and $z=3$. This rules out rank three for **any** distinct $y,z$.

Thus the old pure rank is two. Equations (6) and (7) of the linked argument, including the undivided relation
$2g_2((L\mathbf g)_3-g_3)=(b-1)g_3$, give the two cases below. That relation remains true for $g_2=0$, since then $g_3=0$ by rank two. The monic quadratic $Q=X^2-D_r\mathbf x^{\odot 2}$ is obtained by matching its old evaluations to $2Q(1)\mathbf g$. With $D=a^3-7a^2+10a-2$ the cases are
$$
\begin{array}{c|c|c}
 b&t&Q\\ \hline
 4-a&0&X^2-4X+2\\
 2a-1&-2(a-1)(3a-5)/D&
 X^2-\dfrac{2(a-1)(2a-3)}{(a-2)^2}X+
 \dfrac{2(a-1)^2}{(a-3)(a-2)} .
\end{array}
$$
The denominators are nonzero by the old frame determinant and the undivided third-row equation. Since $M\mathbf d=0$, the first row requires $\mu_y Q=0$. For each old choice of $y$ this numerator is coprime to $a^2-4a+2$, so $g_2\ne0$ in the cases at issue.

For $K_j=(X-y)X^j$, $0\le j\le2$, append to the rows $\mu_y K_j,\mu_z K_j$ the row
$$
 \det[\mathbf g, X\mathbf g, K_j(\mathbf x)]_{\rm old}.
$$
This last row tests correctability. The resulting determinant must vanish, since on its last row's kernel the first two rows have rank at most one. For each ordered pair $y,z$ of distinct old labels, its numerator and the numerator of $\mu_yQ$ are coprime in $a$, with just the following exception. When $b=2a-1$ and $y=b$, the gcd is proportional to $4a^3-24a^2+39a-17$, a factor of the numerator of $g_3$. Its vanishing also forces $(L\mathbf g)_3=0$ by the undivided relation above, outside the regular case.

If $y=1$ and $z$ is free, only $b=2a-1$ survives, with $4a^2-7a+1=0$. For each such $a$, after dividing out $z-1$ the determinant is a cubic in $z$. Eliminating $a$ requires
$$
 11z^6-110z^5+307z^4-124z^3-172z^2+96z-12=0,
$$
irreducible over the rationals. This gives at most six triples.

**Exceptional case.** Suppose $g_3=(L\mathbf g)_3=0$. Use (9) in the linked argument, so $a=3+2(b-1)/(b^2-4b+2)$, and put $k=S_{21}$. The projection (8) onto old row three and the first two live means has rank at most two on zero-model words through length four. For $K_j=(X-b)X^j$, $0\le j\le2$, the columns in that image are now
$$
 \mathbf v_j=
 (-(JK_j)(b),-\mu_y K_j,kK_j(y)-\mu_z K_j)^{\mathsf T}.
$$
With $r=(b^3-6b^2+12b-4)/b^2$ and $(d,u,v)^{\mathsf T}=\mathbf v_1-r\mathbf v_0$, the two further columns from (11) are
$$
 \mathbf v_3=(bd,yu,zv)^{\mathsf T},\qquad
 \mathbf v_4=(bd,u+(y-1)d,v+ku+(z-1-k)d)^{\mathsf T}.
$$
Here the $y-1$ term is necessary when the first live label moves. The same correction of $\mathbf d$ to the constant $d$ on all old rows gives that term directly from (3).

A live row at $b$ with no strict live taps is impossible. In fact the old row $\mathbf e_3^{\mathsf T}(L-I)$ equals $\mu_bD_r$: both use only old coordinates and they agree on $\mathbf 1,\mathbf x,\mathbf g$ by the clock and the two exceptional equalities. Thus the difference $\lambda$ of the mean row at $b$ and $\mathbf e_3^{\mathsf T}$ satisfies $\lambda L=\lambda$, $\lambda X=b\lambda$, $\lambda\mathbf 1=0$. It kills every word, but the five polynomial and four zero-model columns already span all nine coordinates. This contradicts the nonzero fresh share.

This excludes $y=b$. If $z=b$, the determinant on columns $0,1,2$ is $-b^2(y-b)^4y^2k/24$, forcing $k=0$ when $y\ne0$. If $y=a=0$, then $br\ne0$ by coprimality. Each of columns $0,1,2$ has third coordinate equal to its first plus $k$ times its second; the first two columns are independent since $b\ne0$. The same relation on column 3 forces $bkbr=0$, again $k=0$.

For $(y,z)=(a,1)$ eliminate $k$ by taking resultants of the minor on columns $012$ against the minors on $013,014,023$. Every irreducible factor of their gcd divides
$$
 b(b-1)(b-2)(b^2-4b+2)(b^2-5b+2)(b^2-3b+1),
$$
excluded by the frame and distinct old clocks. The minor on $023$ removes a spurious quintic factor.

Finally take $y=1$, $z\ne1,b$. Eliminate $k$ from $012$ against $013,014$, and divide both resultants by $b^2(b-1)^3(z-1)(z-b)$. The two remaining polynomials have resultant in $z$ proportional to $(b-1)^4$ times an irreducible degree-sixteen polynomial with exactly six real roots. Their penultimate subresultant is linear in $z$ with leading coefficient coprime to that polynomial; hence each possible $b$ gives at most one $z$. Eliminating $b$ instead yields $(z^2-5z+1)^2$ times an irreducible degree-sixteen polynomial, up to a constant. A quadratic $z$ is impossible: the second remaining equation has degree four in $b$ and retains its leading coefficient at both quadratic roots, which would bound the degree of $b$ by eight. This completes both assertions.

Run `python3 -B sdirk16-live-chronology.py` for the exact SymPy arithmetic, including the irreducibility checks and real-root counts. This is a written proof with exact elimination, not a Lean theorem.

### The first live clock cannot be 1

Under the preceding grouped sixteen-stage hypotheses, **the first
live clock cannot be $1$**, regardless of the second live clock $z$
or the order of the other four. This excludes the at most twelve candidate
triples left by the first two rows. It does not change the
unrestricted strict SDIRK10 bounds.

**Four equations at the last live site.** Denote its clock by $T$.
Let $\mathbf v$ be a zero-model combination through length four
and let $R$ interpolate $M\mathbf v$ at the first five distinct
live sites, with $\deg R\le4$. In the exceptional case we require
the additional equality $R(b)=v_3$. Define
$$
 \mathcal M(F)\coloneqq\int_0^1P(Y)F(Y/G)\,dY .
$$
We claim
$$
 \mathcal M(X^j(X-T)R)=\mathcal M(X^j(JR-R))=0,
 \qquad j=0,1 .                                         \tag{12}
$$
Indeed correct $R(\mathbf x)-\mathbf v$ to zero on the three old
rows without changing its means or model. In the regular case use
the length-four zero-mean profiles after (6). In the exceptional
case the third entry is already zero, and $\mathbf g,L\mathbf g$
clear the other two. The resulting vector $\mathbf f$ has length
at most four, model $R$ and decoder zero. Thus (3) gives
$ML\mathbf f=SM\mathbf f$. But $M\mathbf f=ER-M\mathbf v$ is
supported on the last site, so $X-TI$ and $S-I$ both kill it.
Equation (1) now gives (12): the clock terms need powers through
two and the primitive terms through one. Here the physical weights
times $P$ pool on each site because $M$ takes the normalized
same-clock means. No assumption that arbitrary corrections have
zero means is needed.

**A nonzero vector of means.** Choose $\mathbf w=SEK-EJK\in Z$
with $K(1)=0$. In the regular case take
$$
 K(X)\coloneqq (X-1)\big(ag_3-bg_2+(g_2-g_3)X\big).
$$
Its second factor $h$ satisfies $g_3h(a)=g_2h(b)$, so the earlier
correctability argument applies. In the exceptional case use
$$
 H(X)\coloneqq(X-1)(X-b),\qquad
 K(X)\coloneqq H(X)\big(X(JH)(b)-(J(XH))(b)\big).
$$
Here $K(b)=(JK)(b)=0$. Clear the first two old coordinates of
$K(\mathbf x)$ using $\mathbf g,L\mathbf g$, apply $L$, subtract
$(JK)(\mathbf x)$ and clear the first two coordinates again.
The old third entry stays zero by triangularity and
$K(b)=(JK)(b)=0$. This gives the required zero-model vector of length at most
four with means $\mathbf w$. In both cases
$w_1=-\mu_1 K$ and $w_z=-\mu_z K$, indexing means by live clock:
the only strict tap in the first two rows multiplies $K(1)=0$.
The replay proves $|w_1|\ge2^{-10}$.

Write $\mathbf v_0$ for an old-null preimage of $\mathbf w$ in
the zero-model space. With $\mathbf v=\mathbf v_0$, interpolation
gives $R(1)=w_1\ne0$ and
$$
                 w_1R(z)-w_zR(1)=0 .                    \tag{13}
$$
Whenever (12) applies, the determinant $F(T)$ of (12) and (13)
on $1,X,\ldots,X^4$ vanishes. Only two rows depend on $T$, both
affinely, so its degree is at most two.

**Regular case.** Direct evaluation excludes $T=a,b$. Thus the live
set is $\{1,z,a,b,u,T\}$. Let $B$ be the monic hull of the first
four sites. Apply the same correction argument to $B(\mathbf x)$:
the means are $EB$, supported on the final two sites. Since
$(S-I)EB$ is supported on the last site, (1) gives
$$
 D_T(B)\coloneqq\mathcal M((X-T)(JB-B))=0 .
$$
Let $L_4$ be the monic hull of $1,z,a,b$. If $u$ is penultimate,
$B=L_4$. Otherwise remove the penultimate site ($a$ or $b$) from
$L_4$ to form $L_3$; then $B=(X-u)L_3$. Define
$$
 U(T)\coloneqq\mathcal M((X-T)L_4),\qquad
 V(T)\coloneqq\mathcal M(X(X-T)L_4).
$$
Apply (1) to \(L_4(\mathbf x)\) and the degree-two mark
\((X-u)(X-T)\). It gives \(V(T)=uU(T)\):
the marked column vanishes on all six live sites and \(P\)
vanishes on the three protected ones. Hence
$U(T)D_T(XL_3)-V(T)D_T(L_3)=0$, without division. In every case
the required penultimate polynomial has nonzero Sylvester
determinant with $F$.

**Exceptional case.** Put $\mathbf u=M\mathbf d$. Equation (3)
on the quadratic $Q=(X-b)(X-r)$ of the earlier argument gives
$u_1=2/3-(b+r)/2$. The replay checks $u_1d_3\ne0$.
The vector $(X-b)\mathbf d$ has zero third old entry; clear its
other two old entries with $\mathbf g,L\mathbf g$ without changing
its means. Thus $(X-b)\mathbf u\in Z$, and its first entry is
nonzero. Since $\dim Z\le1$, it is proportional to $\mathbf w$.
Consequently
$$
 w_b=0,\qquad w_1(z-b)u_z=w_z(1-b)u_1.                  \tag{14}
$$

If $T\ne b$, take $\mathbf v=\mathbf v_0$. Then
$R(b)=w_b=0=v_3$, so (12) applies. The determinant obtained from
$F$ by replacing (13) with $R(b)=0$ must vanish too. Their
Sylvester determinant is nonzero.

If $T=b$, choose a nonzero combination
$\mathbf v=\alpha\mathbf v_0+\beta\mathbf d$ satisfying $R(b)=v_3$.
This is one linear constraint on two coefficients. Its interpolant
is nonzero: otherwise $\beta d_3=0$ forces $\beta=0$, then
$\alpha w_1=0$ forces $\alpha=0$. Now $R(b)=\beta d_3$,
$R(1)=\alpha w_1+\beta u_1$ and $R(z)=\alpha w_z+\beta u_z$.
Using (14) gives
$$
 d_3(z-b)\big(w_1R(z)-w_zR(1)\big)+w_z u_1(z-1)R(b)=0 .
$$
This row and (12) at $T=b$ have nonzero determinant, also
impossible.

Run `python3 -B sdirk16-last-gate.py` with SymPy. The exact
interval checks use the sealed head and Cartesian supersets of
the preceding real root pairs: $2\times6$ regular and $6\times6$
exceptional. The terminal determinants have absolute lower bounds
$2^{-33}$ and $2^{-64}$ respectively. This is a written proof
with exact arithmetic, not a Lean theorem.

### The first live clock must be fresh

Under exactly the same grouped sixteen-stage hypotheses, **none of
the three old labels $1,a,b$ can be first in the live chronology**.
The preceding arguments exclude $y=1$, both-old pairs and, in the
exceptional case, $y=b$. It remains to consider $y=a,b$ with $z$
outside the three old labels. No assumption on the order of the last
four sites is needed.

We reuse (12). A correctable polynomial $K$ with $K(y)=0$ gives the
two known entries $w_y=-\mu_yK$, $w_z=-\mu_zK$ of the zero-model
means as before. In place of (13), use
$$
                w_yR(z)-w_zR(y)=0.
$$
All uses of this row below include a check that $w_y\ne0$.

**Regular case.** Let $x$ be the old label other than $1,y$, and
$g_x$ the old entry there. Take
$$
 K(X)\coloneqq (X-y)\big(2g_x-x+(1-2g_x)X\big).
$$
On the old block it equals $2(1-x)(X-y)\mathbf g$ and is therefore
correctable. To obtain a finite list of necessary pairs $(a,z)$ use
the numerator of $\mu_y Q$ and the earlier three-row determinant
on $(X-y)X^j$, $0\le j\le2$, divided by $z-y$. In the last row
below remove the factor $4a^3-24a^2+39a-17$ from the first equation:
its vanishing forces $g_3=(L\mathbf g)_3=0$. Each first equation
is coprime to $2g_2$. Eliminate $a$ by a resultant and take the
square-free part in $z$. The degrees and counts are
$$
\begin{array}{cc|rr|r}
 b & y & \deg_a & \deg_z & \text{pairs retained}\\ \hline
 4-a & a & 3&6&9\\
 4-a & b & 3&6&9\\
 2a-1 & a & 5&15&15\\
 2a-1 & b & 3&9&9
\end{array}
$$
Take all Cartesian products of real isolating intervals and discard
a pair only if the divided determinant excludes zero there. At every
remaining pair the terminal determinant $F(T)$ is nonzero at $1,x$.
The last label must therefore be fresh. The preceding penultimate
argument applies with $L_4$ the hull of $y,z,1,x$, removing $1$
or $x$ when that label is penultimate. In all three cases the
Sylvester determinant is nonzero.

**Exceptional case.** Here $y=a=3+2(b-1)/\Delta$ by (9). Use the
columns $\mathbf v_j$ from the separated chronology calculation,
with $k=S_{21}$, and let $N_{ijl}$ denote the numerator of their
minor on columns $i,j,l$. First suppose $a=0$. Then $N_{012}$ loses
its $k$ term, and after removing $b^4 z(z-b)$ and a nonzero constant
it is $z^2-(b+4)z+2b$. Take the resultant in $k$ of $N_{013}$ and
$N_{014}$, then the resultant in $z$ with this quadratic. The result
is coprime to $3b^2-10b+4$, the numerator of $a$, excluding this case.

For $a\ne0$, the coefficient of $k$ in $N_{012}$ is proportional to
$b^2(b-2)^4(b^2-5b+2)^4(3b^2-10b+4)^2$, nonzero by (9), the
frame and $a\ne b$. For $l=3,4$ form the two resultants
$$
 \operatorname{Res}_k(N_{012},N_{01l}),\qquad
 \operatorname{Res}_k(N_{012},N_{02l}).
$$
Each pair divided by its gcd consists of coprime polynomials **in
$b$ alone**, so its gcd must vanish. Using both minors avoids a
spurious quintic. The two gcds share, up to a constant, just
$$
 b^2(z-b)(b-2)^3(b^2-5b+2)^3\Delta^2\big((z-a)\Delta\big),
$$
which is nonzero. After removing it the equations are cubic and
quadratic in $z$. Their resultant in $z$ is the product of
$b^2(b-2)^4(b^2-5b+2)^4\Delta^3(3b^2-10b+4)^4$ and a degree-36
polynomial with twelve real roots. The linear subresultant has
leading coefficient coprime to that polynomial, so every remaining
$b$ determines a single candidate $z$.

Use the same exceptional construction as before with
$H=(X-y)(X-b)$ in place of $(X-1)(X-b)$, so that
$K(y)=K(b)=(JK)(b)=0$. Now
$u_y=-\mu_y((X-b)(X-r))$ and $3d_3=-b^3+9b^2-18b+6$.
Both are nonzero on the twelve intervals. Equation (14) becomes
$w_b=0$, $w_y(z-b)u_z=w_z(y-b)u_y$. For $T\ne b$ the two
determinants using respectively the new row and $R(b)=0$ again
have nonzero Sylvester determinant. For $T=b$ the same interpolated
combination of $\mathbf v_0$ (the old-null preimage) and
$\mathbf d$ gives the row
$$
 d_3(z-b)\big(w_yR(z)-w_zR(y)\big)+w_z u_y(z-y)R(b)=0 .
$$
Its determinant with (12) is nonzero as well.

Run `python3 -B sdirk16-old-first.py` with SymPy. The exact
terminal determinants have absolute lower bounds $2^{-27}$ in
the regular case and $2^{-75}$ in the exceptional case. This is
a written argument with exact arithmetic, not Lean. All chronologies
starting with a fresh label remain outside this exclusion; the
unrestricted strict SDIRK10 bounds are unchanged.

### The second live clock must also be fresh

In the same grouped sixteen-stage architecture, **the first two
live labels must both be outside $\{1,a,b\}$**. We now exclude $y$
fresh and $z$ old. The only cases left after this argument have both
$y,z$ fresh; this is not an unrestricted stage bound.

**Regular case.** By the rank-two argument we may test old
correctability against $\mathbf g,L\mathbf g$, whose first two rows
have determinant $(a-1)/4$. This avoids dividing by $g_2$. When $g_2=0$ the rank-two equations
give $g_3=0$. For $b=2a-1$ this equation alone determines $t$
since $a\ne1$; the stated formula for $t$ satisfies it, with
denominator coprime to $a^2-4a+2$. For
$K_j=(X-y)X^j$ put
$$
 c_j\coloneqq\det[\mathbf g,L\mathbf g,K_j(\mathbf x)]_{\rm old},
 \qquad j=0,1,2 .
$$
Use the two equations $\mu_y Q=0$ and
$\det[(\mu_yK_j,\mu_zK_j,c_j)^{\mathsf T}]_{j=0}^2=0$.
Here $y\ne0$ since both choices of $Q$ have nonzero constant.
Remove $y^2(y-z)$ from the second numerator and eliminate $y$.
Discard only factors of the excluded frame and clock denominators
and, for $b=2a-1$, the cubic $4a^3-24a^2+39a-17$ already excluded
in the regular case. The square-free degrees in $a$ and the numbers
of retained real pairs $(a,y)$ are
$$
 \begin{array}{c|ccc|ccc}
 &\multicolumn{3}{c|}{\text{degree}}&
 \multicolumn{3}{c}{\text{pairs}}\\
 b\backslash z & 1&a&b&1&a&b\\\hline
 4-a&0&6&6&0&9&9\\
 2a-1&11&20&20&7&14&14
 \end{array}
$$
In the first row intersect the Cartesian root boxes with the divided
minor. In the second, the linear subresultant determines $y$ with
leading coefficient coprime to the retained polynomial. The polynomial
$K=c_1K_0-c_0K_1$ is correctable, and $w_y=-\mu_yK\ne0$ in every
retained box. Thus the terminal row is $w_yR(z)-w_zR(y)=0$ as before.

**Exceptional case: first two rows.** Use the minors $N_{ijl}$ from
the previous calculation, now keeping $y$ free. First take $y=0$.
For $z=1,a$, the preceding resultant in $b$ obtained from
$N_{013},N_{014}$ and $z^2-(b+4)z+2b$ is coprime to the numerator
of that quadratic after substituting the prescribed $z$.
For $z=b$ the unscaled minor $013$ is $b^4k(b^3-6b^2+12b-4)/6$.
The case $k=0$ duplicates the old row at $b$; otherwise $r=0$.
Then $\mathbf u=M\mathbf d$ has $u_y=br=0$ and $u_b=d_3\ne0$
by (10) and coprimality. But $K=(X-b)(X-b/3)$ has
$K(b)=(JK)(b)=0$, so its primitive defect gives a vector in $Z$
with first entry $b^2/3\ne0$. As $(X-b)\mathbf u\in Z$ has first
entry zero, it vanishes. This leaves $\mathbf u$ supported at $b$
alone, impossible by (1) and nonzero pooled mass times $P$ there.

Now $y\ne0$, and $z=b$ is excluded by $N_{012}$ and the duplicate
row argument. For $l=3,4$ the two resultants in $k$ of $N_{012}$
against $N_{01l}$ and $N_{02l}$ factor, up to constants, as
$$
 b^2(y-b)^3(z-b)(y-z)F_l(b,y,z)
 \begin{cases}
 y^2-(b+3)y+b,\\
 -2b^2y+2b^2-by^2+3y^3-12y^2.
 \end{cases}
$$
The two final factors have resultant $-18b^2$ in $y$, so both
$F_3,F_4$ must vanish. Substitute $z=1$ or $z=a$ from (9),
clear denominators and eliminate $b$. Remove $y=0,1$ from the
square-free resultant. The linear subresultant then determines $b$
at every root, since its leading coefficient is coprime to this
polynomial. Removing only roots forcing $b=y$ or $\Delta=0$ leaves
degrees $18,33$ in $y$ with respectively $10,19$ real roots.

**Exceptional terminal row without division by $d_3$.** For any
cubic or lower $K$ with $K(b)=0$, clear the first two old entries
of $K(\mathbf x)$ with $\mathbf g,L\mathbf g$, apply $L$ and
subtract $(JK)(\mathbf x)$. The resulting zero-model vector has
third old entry $-(JK)(b)$ and means $SEK-EJK$. Use this construction
on $H=(X-b)(X-y)$ and $XH$. Their third old entries and means at
$y$ form a matrix of determinant $-b^2y^2(y-b)^3/24\ne0$.
Choose a nonzero combination for which the interpolant satisfies
$R(b)=v_3$. This is one homogeneous equation. The interpolant cannot
vanish, by the displayed determinant. Thus (12) holds with the
additional row
$$
 \det\begin{pmatrix}
 -\mu_bH&-\mu_b(XH)&R(b)\\
 -\mu_yH&-\mu_y(XH)&R(y)\\
 -\mu_zH&-\mu_z(XH)&R(z)
 \end{pmatrix}=0.
$$
Here the first row concerns old coordinate three, not a mean at $b$.
The possible strict tap at $z$ multiplies zero.

**Checking the last two sites.** Write $p,q$ for the other two old
labels, taking $q=b$ in the exceptional case. In both cases the
determinant of (12) and the respective additional row is a quadratic
in $T$, nonzero at $p,q$. Enclose all its real roots. For each root
take $L_4$ the hull of $y,z,p,q$ and recover the other fresh label
$u=V(T)/U(T)$ as before; $U(T)$ excludes zero. For $B$ the hull
of the first four labels, the necessary equation $D_T(B)=0$ fails
for each possible penultimate label, except that when $b$ is
penultimate in the exceptional case we have not earned this equation.

For that case let $x$ be the third live site ($p$ or $u$). Take
$K=(X-b)(X-y)(X-z)$ in the primitive-defect construction above,
and $R$ interpolating its means on the first five sites. The first
three values are $R(t)=-\mu_tK$ for $t=y,z,x$ by triangularity.
We still have the two clock equations in (12), but need not have
$R(b)=v_3$. Instead correct $R(\mathbf x)-\mathbf v$ to the
constant $R(b)-v_3$ on the old block and $B(\mathbf x)$ to the
constant $B(b)$, using $\mathbf g,L\mathbf g$. For either corrected
vector $\mathbf f$ with old constant $c$, (3) gives
$$
 ML\mathbf f-M\mathbf f=(S-I)M\mathbf f+c(EJ-SE)1 .
$$
The first term is supported at most on the last site. Multiply by
$X-T$ and pool using (1). The two equations have the same coefficient
of $c$, hence
$$
 B(b)D_T(R)=(R(b)-v_3)D_T(B),\qquad v_3=-(JK)(b).
$$
The three prescribed values, two clock equations and this last
equation are six affine equations in the five coefficients of $R$.
The augmented determinant is nonzero for either choice of $x$,
excluding this final case.

Run `python3 -B sdirk16-old-second.py` with SymPy for the
eliminations and directed dyadic interval checks, including both
quadratic roots whenever real. The two augmented determinants have
absolute lower bounds $2^{-15}$ and $2^{-13}$. This is written
mathematics with exact arithmetic, not a Lean theorem.

### The regular branch with $b=4-a$ cannot occur

The three old labels must now be among the last four sites.
In the regular case $b=4-a$ the correctability row
$(c_0,c_1,c_2)$ from the previous calculation is
$$
 -\tfrac12(a-1)(a-2)(a-3)\big(y-1,y-2,2(y-3)\big).
$$
Thus the first-row condition $y^3-9y^2+18y-6=0$, the divided
minor and the terminal polynomial $F(T)$ all become independent
of $a$, using $K=(X-y)((y-2)-(y-1)X)$. Eliminating $y$ gives six
possible $z$ values. Nine pairs of root boxes survive the divided
minor; $F(1)$ is nonzero in all nine.

If $T=a$ or $b$, the other is $4-T$. With $L_4$ the hull of
$y,z,1,4-T$, the same equation $u=V(T)/U(T)$ fixes the
remaining fresh label. The denominators are nonzero and
$D_T(B)\ne0$ for all three possible penultimate sites.

If $T$ is fresh, put $L$ equal to the hull of $y,z,1,T$.
Equation (1) applied with mark $X^2-4X+ab$ gives
$$
 \mathcal M\big((X^2-4X+ab)L\big)=0.
$$
Here $\mathcal M(L)\ne0$, so $ab$ is fixed. When $1$ is
penultimate use $B=(X-y)(X-z)(X^2-4X+ab)$. Otherwise, writing
$Y=(X-y)(X-z)(X-1)$, $d=D_T(XY)$ and $e=D_T(Y)$, the product of
the two possible $D_T(B)$ values is $d^2-4de+ab\,e^2$.
Both checks exclude zero, finishing the branch.

The same `python3 -B sdirk16-old-second.py` replay checks these
nine pairs. This leaves only the regular $b=2a-1$ and exceptional
branches, both with two fresh initial live clocks.

### The first live label is nonzero

It remains to exclude $y=0$ in the exceptional case when both
$y,z$ are fresh. Reuse $Z_0=z^2-(b+4)z+2b$ and the minors at
$y=0$ above. Distinctness and $N_{012}=0$ give $Z_0=0$. Put
$r_0=b^3-6b^2+12b-4$. The coefficient of $k$ in $N_{014}$ is
proportional to $b^3r_0$. When $r_0=0$, the constant term of
$N_{014}$ would have to vanish, but its resultant with $Z_0$ in
$z$ is coprime to $r_0$.

The resultant of $N_{013},N_{014}$ in $k$, followed by the
resultant with $Z_0$ in $z$, equals $b^{11}r_0^2$ times a degree-nine
polynomial in $b$ with five real roots. The remainder of the first
resultant modulo $Z_0$ is linear in $z$ with leading coefficient
coprime to the degree-nine factor. Thus $z$ and then $k$ are fixed
at each candidate $b$.

Use the two primitive defects for $X-b$ and $X(X-b)$ in the
exceptional terminal argument. Their old third entries and means
at zero have determinant $b^4/6$; at $z$ the first mean now includes
the strict contribution $-kb$. The resulting terminal determinant
$F(T)$ is nonzero at $1,a,b$. With $B$ the hull of $0,z,1,a,b$,
the last label must therefore satisfy $\mathcal M((X-T)B)=0$.
This is (1) on a quartic with a quadratic mark. Its Sylvester
determinant with $F$ is nonzero on all five boxes.

Run `python3 -B sdirk16-fresh-zero.py` for the exact replay. The
regular case already excluded $y=0$ by $\mu_yQ=0$.

### Only finitely many clock configurations remain

For the fixed head and grouped sixteen-stage architecture above,
there are only finitely many choices of the three normalized old
clocks and the ordered six live clocks. This does **not** assert
finiteness of taps, existence of a surviving method, or an
unrestricted stage bound.

**The four terminal equations.** We have reduced to two fresh
initial labels $y,z$ with $y\ne0$. For a given triple of old labels
$1,a,b$ and pair $y,z$, let $B_5$ be the monic hull of these five.
Write
$$
 U\coloneqq\mathcal M(B_5),\qquad V\coloneqq\mathcal M(XB_5).
$$
The only remaining label $u$ satisfies $uU=V$ by (1), splitting the
degree-six polynomial into a quartic and a quadratic mark. Likewise
$U$ is the pooled weight times $P$ at $u$ multiplied by $B_5(u)$,
so $U\ne0$. Thus $u$ is fixed. The last clock $T$ must be one of
$1,a,b,u$. With $F$ the terminal determinant from (12) and the
respective additional row in the second-clock proof, at least one of
$$
 F(1),\qquad F(a),\qquad F(b),\qquad U^2F(V/U)
 \tag{15}
$$
vanishes. The last expression is evaluated homogeneously, as $F$
has degree at most two. In the regular case use $K=c_1K_0-c_0K_1$.
If either known mean $w_y,w_z$ is nonzero, the interpolant of
the corresponding old-null defect is nonzero and gives the row.
If both are zero, the determinant already vanishes identically.
In the exceptional case use the two defects for $H=(X-b)(X-y)$
and $XH$ as before; their pivot is nonzero since $by(y-b)\ne0$.

**Eliminants.** Use the following two polynomials $C,R$ with old
parameter $t$. Every surviving triple satisfies $C(t,y)=R(t,y,z)=0$.

* Regular: $t=a$, $b=2a-1$. Take $C$ the numerator of $\mu_yQ$
  and $R$ the numerator of the three-row determinant on
  $K_j=(X-y)X^j$ divided by $y^2(y-z)(a-1)^3$. These have degrees
  three in $y$ and $z$ respectively.
* Exceptional: $t=b$, $a=3+2(b-1)/\Delta$. Use the two polynomials
  $F_3,F_4$ from the paired minor calculation **before** substituting
  any value of $z$. Take
  $C=\operatorname{Res}_z(F_3,F_4)/(y^4(y-b)^4)$ and $R$ their
  linear subresultant in $z$. Here $C$ has degree ten in $y$.
  The subresultant vanishes at every common root by its polynomial
  determinant identity; we do not divide by its leading coefficient.

Multiply each expression (15) by $a^3-7a^2+10a-2$ in the regular
case or $\Delta^2$ in the exceptional case to obtain polynomials
$\Psi_i$; these factors only clear the old denominators and are
nonzero. For the actual last-site choice $i$, the necessary
univariate equation is
$$
 \operatorname{Res}_y\!\left(C,\operatorname{Res}_z(R,\Psi_i)\right)(t)=0 .
 \tag{16}
$$
Use Sylvester determinants at the generic degrees, without dividing
out any parameter factors. Degree loss on specialization cannot
invalidate necessity: a common finite root annihilates the determinant
even if leading coefficients vanish.

To prove that (16) is not identically zero for any of the four
choices, one specialization per branch suffices. In each, $C$ keeps
its full degree and the leading $z$ coefficient of $R$ is coprime
to $C$. The product formula for resultants then only requires
checking all finite roots over $\mathbb C$, even if $\Psi_i$ drops
degree: the padded determinant just uses the corresponding power
of the nonzero leading coefficient of $R$.

* At $a=4$, all three $y$ roots are real and all nine roots of
  $\operatorname{Res}_y(C,R)$ in $z$ are real. None of (15)
  vanishes on the $3\times9$ Cartesian product.
* At $b=-1$, eight of the ten $y$ roots are real. Subtract their
  first two power sums from the totals given by Viète's formulas.
  If the remaining sums are $s_1,s_2$, the other roots are
  $s_1/2\pm i\sqrt{s_1^2/4-s_2/2}$, with strictly positive radicand.
  Evaluate the linear equation for $z$ at each root. The four checks
  pass on all real boxes and a complex rectangle for one member of
  the pair; conjugation gives the other.

**Specializations with a vanishing equation.** Finitely many $t$
therefore remain. The regular $C$ stays cubic by the old frame,
and the exceptional $C$ has constant content in $y$ over
$\mathbb Q[b]$, so each gives finitely many $y$. We must still rule
out a continuum of $z$ at a fixed $(t,y)$.

In the regular case the ideal generated by $C$ and the coefficients
of $R$ in $z$ contains $(a-1)^2(4a^3-24a^2+39a-17)$, nonzero on
this branch. In the exceptional case revert to $F_3,F_4$. If both
vanish identically in $z$, their coefficient ideal contains
$$
 b^2(b^3-9b^2+18b-6)(b^3-6b^2+12b-4)^2 .
$$
Adding the last cubic to the ideal gives $y$ as an element, excluded.
Adding the other cubic gives $y^2-(b+3)y+b$. On the resulting six
real pairs $(b,y)$, direct interval evaluation at $z=-1$ shows that
none of the four polynomials (15) is identically zero in $z$.
This last substitution checks a polynomial, not a proposed tableau.
Hence these pairs, too, allow only finitely many $z$. The remaining
site and its possible chronological placements are finite as claimed.

Run `python3 -B sdirk16-finite.py` for the exact ideal
membership and dyadic interval checks. This proof certifies
finiteness without enumerating the roots of (16).

### Excluding the remaining regular clocks

Under the same grouped hypotheses **the regular case is impossible**.
Only the exceptional case $g_3=(L\mathbf g)_3=0$ remains. This is
not an exclusion of arbitrary sixteen-stage methods.

The proof compares two necessary polynomials in $a$ for each
choice of the last two live sites. The terminal polynomial comes
from the interpolation argument. The other comes from the first
four sites: if $B$ is their monic hull, the regular case permits
correction on all three old rows and hence requires $D_T(B)=0$.
It suffices to separate the real zeros of the two polynomials;
we do not have to isolate individual roots.

**Equations.** Now $b=2a-1$, and $y,z$ are fresh. Use the regular
$C,R$ of (16) and $U,V$ of the five-site hull. For clarity, in this
section $C$ and $R$ denote polynomials, not the diagonal matrix and
interpolant. Normalize by
$$
 C\coloneqq 3(a-3)(a-2)^2\mu_y Q,\qquad
 \widehat c_j\coloneqq
 \frac{2(a^3-7a^2+10a-2)}{(a-1)^3}c_j .
$$
Use the three-row determinant with row $\widehat c$ divided by
$y^2(y-z)$ for $R$, up to a rational constant. For the terminal
equation use $K=\widehat c_1 K_0-\widehat c_0 K_1$ and divide the
last row by $y-z$, again up to a rational constant. All these
rescalings are nonzero. The degrees of $C,R$ in each of $a,y,z$
are at most three. The terminal row has respective degrees at most
$3,5,3$ after division. Use $F(T)$ for an old last label $T$
and $U^2F(V/U)$ for a fresh last label.

Here are all the penultimate equations, with $u=V/U$ the one
remaining fresh label.

* Last $T$ old and penultimate $u$: take $D_T(B)$ with $B$
  the hull of $y,z$ and the other two old labels.
* Last $T$ old and penultimate old: let $L$ be the hull of
  $y,z$ and the remaining old label. Take
  $U D_T(XL)-V D_T(L)$.
* Last $u$ and penultimate old: take $U D_{V/U}(B)$ for the hull
  of $y,z$ and the two old labels other than the penultimate one.

For each polynomial $H$ just specified put
$$
 G_H(a)\coloneqq\operatorname{Res}_y\big(C,\operatorname{Res}_z(R,H)\big).
$$
Use the indicated upper degrees, padding with zero coefficients,
also when specializing. For bounds $(h_a,h_y,d)$ on $H$, the
inner determinant has degrees at most $3(h_a+d),3(h_y+d)$ in
$a,y$ by homogeneity, and the outer has degree at most
$9(h_a+h_y+2d)$ in $a$. The replay uses
$$
\begin{array}{l|c|r}
 H & (h_a,h_y,d)& \deg G_H\ \text{at most}\\ \hline
 \text{terminal }1 &(3,5,3)&126\\
 \text{terminal }a,b &(5,5,3)&144\\
 \text{terminal }u &(7,7,5)&216\\
 \text{penultimate }u &(2,1,1)&45\\
 \text{penultimate old, last }1 &(3,2,2)&81\\
 \text{penultimate old, other last} &(4,2,2)&90
\end{array}
$$

**Removing forced common zeros.** For each penultimate equation,
$h_y=d$. Its eliminant is divisible by
$$
 \big((a-3)(a-1)^2(4a^3-24a^2+39a-17)\big)^d.
$$
These factors have already been excluded in the regular case.
To see the divisibility, consider the cubic $C$ in homogeneous
coordinates for $y$. Evaluate the inner determinant, homogenized
to degree $6d$, on its three roots. Their product gives $G_H$
up to a locally nonvanishing factor if we normalize each root in
a chart containing its limit. This is the homogeneous resultant
product formula: factor the cubic into three linear forms with
bounded normalized coefficients, up to a nonvanishing scalar.
The inner determinant is homogeneous of degree $d$ in the four
coefficients of $R$ as a cubic in $z$, homogenized to degree three
in $y$. Its other entries are bounded on each such chart.

* At $a=1$, $C=-2y^2(y-3)$. The constant coefficient vanishes
  to order at least two and the linear coefficient to order at
  least one in $a-1$. Thus the two small roots are $O(|a-1|)$,
  by absorbing the cubic term into the quadratic term. All four
  coefficients of $R$ vanish at $(1,0)$. The two evaluations
  contribute order at least $2d$ together.
* At $a=3$, $C=24(y-1)$ and its ordinary cubic coefficient is
  $(a-3)(a-2)^2$. In the reciprocal chart the two small roots
  are $O(|a-3|^{1/2})$ by the same quadratic estimate. The
  $y^3$ coefficients of $R$ vanish at $a=3$. The two evaluations
  contribute order at least $d$ together.
* At each root of the final cubic in $a$, $y=2a-1$ is a simple
  root of $C$ and all four coefficients of $R$ vanish there.
  This root varies analytically, so its evaluation contributes
  order at least $d$. The cubic in $a$ is square-free.

**Exact arithmetic.** Run `python3 -B sdirk16-regular-close.py`. The
replay tightens the sealed head enclosure using the same contracting
map. It evaluates each univariate eliminant at one more than its
degree bound in rational samples $a=t/16$, avoiding $1,2,3$,
then encloses its coefficients by Lagrange interpolation. Fixed
nonzero overall scales are immaterial. To evaluate the outer
resultant with an inner polynomial of padded degree $n$, first
pseudo-reduce it modulo $C$, multiplying by the leading coefficient
$c$ of $C$ at every step. The quadratic remainder is $c^{n-2}$
times the ordinary remainder. By the cubic product formula divide
its resultant by $c^{2(n-2)}$ to restore the padded resultant.
Only at sampling points is this division used.

After the proved divisions on the penultimate side, map the two
real half-lines by $a=\pm t/(1-t)$, clearing $(1-t)$ denominators.
For a power coefficient $p_j$ at degree bound $n$, the new
Bernstein control is $(\pm1)^jp_j/\binom nj$. On each subdivided
interval one of the two polynomials has all controls strictly of
one sign. The integer interval checks terminate for all twelve
ordered choices within seventeen bisections in depth. This proves
the exclusion without treating the sampled values as exact or
assuming that the leading terms stay nonzero away from the samples.

### The exceptional vertical fibers cannot occur

Still in the grouped sixteen-stage design, suppose
$g_3=(L\mathbf g)_3=0$. We show that $d_3\ne0$, eliminating the
six exceptional pairs left by the vertical-fiber check.

By (9), $3d_3=-(b^3-9b^2+18b-6)$. If $d_3=0$, both $M\mathbf d$
and $XM\mathbf d$ are in $Z$: use $\mathbf g,L\mathbf g$ to clear
the first two old entries. Hence $M\mathbf d=0$. Now $r=b/3$ in
$Q=(X-b)(X-r)$, so the first mean gives
$$
 0=3\mu_y Q=(y-b)\bigl(y^2-(b+3)y+b\bigr).
$$
Thus we need only the three cubic roots $b$ and two quadratic
roots $y$ for each. We derive two incompatible equations in $z$.

Write the live sites in order as $y,z,x,w,\ldots,T$, so the last
four are a permutation of $1,a,b,u$, with $u=V/U$ as in (15).
Take the terminal equation $F(T)=0$ from (15), using the
exceptional row built from $H=(X-b)(X-y)$ and $XH$. Its entries
have degree at most four in $z$ and vanish at $z=b,y$ by equal rows.
Divide by $(z-b)(z-y)$, nonzero by distinctness.

For the second equation let $B$ be the monic hull of $y,z,x,w$.
If $b=x$ or $b=w$, we need $D_T(B)=0$: $B(b)=0$, so the same
correction as in (12) clears the old rows. The remaining means are
supported on the final two sites and $S-I$ maps them to the last.

**If $b$ is last or penultimate**, put
$$
 K\coloneqq(X-b)(X-y)(X-z),\qquad q\coloneqq K-JK,\qquad
 L_3\coloneqq(X-y)(X-z)(X-x).
$$
Use the primitive defect $\mathbf v$ for $K$ from the previous
penultimate-site argument. It has third old entry $q(b)$ and first
three means $q(y),q(z),q(x)$; the strict taps multiply zeros.
Interpolate its first five means by a quartic $R$. Then
$R=q+\alpha L_3+\beta B$ since $B=(X-w)L_3$. The same correction
to constant old values works for either last-site choice:
$$
 B(b)D_T(R)=(R(b)-q(b))D_T(B).
$$
Indeed, the means of $R(\mathbf x)-\mathbf v$ and $B(\mathbf x)$
are supported on the last one and last two sites, respectively;
pooling (3) against $X-T$ removes both strict contributions.
Dividing by $L_3(b)\ne0$ eliminates $\beta$. With
$A_j(f)\coloneqq\mathcal M(X^j(X-T)f)$, the two clock equations
and this relation give
$$
 \det\begin{pmatrix}
 A_0(q)&A_0(L_3)&A_0(B)\\
 A_1(q)&A_1(L_3)&A_1(B)\\
 (b-w)D_T(q)& bD_T(L_3)-D_T(XL_3)&0
 \end{pmatrix}=0 .
$$

**Degree and replay.** Let $e=[T=u]$, $f=[u\in\{x,w\}]$.
The affine polynomials $U,V$ in $z$ give these denominator
multipliers and degree bounds:
$$
 \begin{array}{c|cc}
 &\text{multiplier}&\deg_z\text{ at most}\\\hline
 F(T)/((z-b)(z-y))&U^{2e}&2+2e\\
 D_T(B)&U^{e+f}&1+e+f\\
 3\times3\text{ determinant}&U^{3e+2f}&3+3e+2f
 \end{array}
$$
In the determinant each column has degree at most one in $z$
before substitution, and each term uses $T$ at most three times
and either $x$ or $w$ at most twice. The replay interpolates at
consecutive integers starting at zero, checking all divisions
there, and takes the Sylvester determinant at these padded degrees.
A common finite root forces zero even after degree loss. All 108
determinants have absolute value at least $2^{-127}$, covering six
pairs, twelve ordered choices of the last two labels per pair, and
both orders of $x,w$ whenever $b$ is last or penultimate.

Run `python3 -B sdirk16-vertical.py` for the directed interval
checks. This closes only the exceptional $d_3=0$ fibers.

### The first three live clocks are fresh and the last is b

Only two orders of the six live labels survive these tests:
$$
 (y,z,u,1,a,b)\qquad\text{or}\qquad(y,z,u,a,1,b),
$$
where $y,z,u$ are precisely the three labels outside the old set.
The result is necessary, not sufficient. We continue to assume the
same grouped design, now with $g_3=(L\mathbf g)_3=0$ and
$d=d_3\ne0$.

**Using the third live site.** Every zero-model vector $\mathbf v$
through length four satisfies, at each live label $s$,
$$
 (M\mathbf v)_s=\lambda_s v_3+\rho_s(M\mathbf v)_y .
$$
Indeed $\mathbf g,L\mathbf g$ annihilate both coordinates and all
means, and the primitive defects for $H=(X-b)(X-y)$ and $XH$ have
independent pairs of coordinates by the pivot in the second-clock
proof. The zero-model space has dimension four.

Put $U_s\coloneqq(M\mathbf d)_s$. Applying this relation to
$\mathbf d,X\mathbf d$ gives
$$
 U_s=\lambda_s d+\rho_s U_y,\qquad
 (s-b)\lambda_s d+(s-y)\rho_s U_y=0.
$$
If $U_y=0$, the means $U_s$ vanish off $b$, hence everywhere by (1).
Then $\mathbf g,L\mathbf g,\mathbf d$ span the old coordinates
with zero means through length three, impossible by the arbitrary
first-two-live-row rank-three argument. Thus $U_y\ne0$. It follows
that $\rho_b=0$. Also $\lambda_b\ne1$, since otherwise the mean
at $b$ equals old coordinate three on the zero-model space and
all five polynomial columns, contradicting the nonzero fresh share.

To determine $U_z$, use the same two defects. At $s=b$ (old)
and $s=y,z$ (means) their pairs of values are
$(-\mu_sH,-\mu_s(XH))$, the strict tap at $z$ multiplying zero.
Let $\pi(t)$ be the determinant of the rows at $t,y$. Thus
$$
 \pi(b)=-b^2y^2(y-b)^3/24,\qquad
 U_y=-\mu_yQ,\qquad
 U_z=\frac{(b-y)\pi(z)d}{(z-y)\pi(b)}.
$$
The last formula follows by solving for $\lambda_z$.

Write $x$ for the third live clock, $h,k$ for its strict taps on
$y,z$, and $K=(X-b)(X-y)(X-z)$. If $x=b$, the primitive defect
for $K$ has equal values $-\mu_b K$ at old row three and live $b$.
Since $\rho_b=0$ and $\lambda_b\ne1$, this requires
$$
 b^2-2b(y+z)+6yz=0 .
$$
In particular $3y-b\ne0$ since $b\ne0$. Substitute
$z=b(2y-b)/(2(3y-b))$ into $F_3,F_4$ and eliminate $y$.

For $x=1,a$, the following five rows annihilate
$(h,k,\lambda_x,\rho_x,1)^{\mathsf T}$:
$$
\begin{aligned}
 &\bigl(p(y),p(z),\mu_b p,\mu_y p,-\mu_x p\bigr),
                   &&p=X-b,H,K;\\
 &\bigl(0,0,(x-b)d,(x-y)U_y,0\bigr);\\
 &\bigl(U_y-d,U_z-d,(1-b)d,-(y-1)d,(x-1)d\bigr).
\end{aligned}
$$
The first three rows use the corresponding primitive defects.
The fourth is the marked relation above. For the fifth, correct
$\mathbf d$ to the constant $d$ on the old rows and apply $L$,
as in (11). The old third entry is $bd$, the first mean
$U_y+(y-1)d$, and the third mean
$U_x+hU_y+kU_z+(x-1-h-k)d$.

Multiply this determinant by
$1296b^2/((z-b)(x-b)(x-y))$ to obtain a polynomial with degrees
$(10,6,2,3)$ in $(b,y,z,x)$. Substitute $x=1,a$, clearing the
denominator $\Delta^3$ for $a$. Take the resultant in $z$ with
the linear subresultant from (16), divided first by
$3y^2(y-b)^2$. Equivalently, take the pseudo-remainder by the
linear polynomial. Take the resultant in $y$ with the exceptional
$C$ of (16). This gives two polynomials in $b$ of degrees 602 and
672. These operations do not divide by the leading coefficient of
the linear subresultant: even if both its coefficients vanish, the
pseudo-remainder vanishes there.

The square-free union of the three projected conditions in $b$,
removing only factors of $b\Delta d$, has degree 181 and 59 real
roots. To test them we need only supersets of the possible $y,z$.
For $y$ use $C$, and for $z$ use the square-free part of
$\operatorname{Res}_y(F_3,F_4)$, retaining also its pure $b$
factors. At $b^3-6b^2+12b-4=0$ both inputs acquire a factor $y$:
reduce modulo this cubic, divide by $y\ne0$, and recompute the
resultant there. On each irreducible $b$ factor one may discard
vanishing leading coefficients and roots forcing $y=0,b$ or $z=b$.
On all resulting Cartesian boxes none of the four terminal
equations (15) holds. To treat boxes meeting the diagonals, divide
the terminal row symbolically by $(z-b)(z-y)(y-b)$ before evaluation.
This excludes every old choice at the third site.

**The last clock.** Now $T\in\{1,a,b\}$. If $T\ne b$, take
$\mathbf v=(X-b)\mathbf d$, a zero-model vector of length four.
Its first mean is nonzero while both its old third entry and
its mean at live $b$ vanish. The interpolant at the first five
sites therefore satisfies (12) and $R(b)=0$. Append the row
$(1,b,\ldots,b^4)$ to (12) and set the determinant to zero.
After clearing $\Delta^2$ if $T=a$, this is a polynomial in $b$
of degree at most four or eight respectively. On its real root
boxes repeat the same test for $y,z$ without discarding any
roots or pure factors. The corresponding terminal equation
(15) again excludes zero. This proves $T=b$.

**Replay.** Run `python3 -B sdirk16-three-fresh.py`. For the two
large integer resultants the script interpolates by finite
differences at consecutive integers starting at 20. For inputs
of bidegrees $(i,j),(k,l)$ in $y,b$, the degree bound is $il+jk$
by homogeneity. Both inputs keep full $y$ degree at all samples.
The script isolates the 59 roots over the rationals. For the
last-clock test and the $y,z$ projections it covers the two real
half-lines by signed Bernstein subdivision as before, retaining
every box not separated from zero. This requires no assertion
of root simplicity or even existence inside those boxes.

### Excluding the last two orders of the live sites

**The grouped three-port design cannot attain order ten with
sixteen stages, even with completely independent old and live
chronologies.** We keep all hypotheses of the grouped argument,
including its fixed seven-row head, exact feed and three redirects,
weighted adjoint, six distinct live clocks off the three protected
sites, nonzero pooled masses and fresh shares, and decoder (3)
with invertible old frame. This does not exclude other designs
or improve the unrestricted stage interval.

Both remaining orders start with $y,z,u$ and end in $b$. We will
show that the first two rows and the terminal condition force
the third clock $x=u$ to fail its determinant. Neither middle
old label needs to be assigned a position.

**Projecting the terminal condition.** Let $C$ be the exceptional
polynomial of (16), now of bidegree $(20,10)$ in $b,y$. Let
$L_1z+L_0$ denote the linear subresultant used in the third-site
proof, after removing $3y^2(y-b)^2$. Write $W_j$ for entry $j$
of the exceptional terminal row multiplied by
$24/((z-b)(z-y)(y-b))$, indexing monomials from zero. Define
$$
 A_j\coloneqq\operatorname{Res}_z(L_1z+L_0,W_j),\qquad
 R(b)\coloneqq\operatorname{Res}_y\!\left(
 C,\sum_{j=0}^4\phi_j(b)A_j\right),
$$
where $\phi_j(b)$ is the corresponding cofactor of the four rows
in (12) at $T=b$. Each $W_j$ is quadratic in $z$, so the first
operation is homogeneous substitution at $(-L_0,L_1)$ and is
linear in $W_j$. In particular $R(b)=0$ is necessary even if
$L_1=L_0=0$. The $A_j$ have bidegrees at most $(28,18)$, and
$\phi_j$ have degree at most two. Use the padded degrees
$10,18$ throughout the outer resultant.

**Removing structural factors.** Direct projection gives a degree
bound of 660 and includes large powers at singular parameters.
We can reduce the bound to 77 before doing interval arithmetic.
For $t=1,\ldots,41$ compute the integer polynomials
$$
 R_t(b)\coloneqq\operatorname{Res}_y\!\left(
 C,\sum_{j=0}^4t^j A_j\right).
$$
Each has degree at most 540 and their gcd $D_*$ has degree 483.
These are exact checks by the previous integer interpolation with
the initial bound $10\cdot28+18\cdot20=640$.

Here is why the checks give $D_*\mid R$ and $\deg R\le560$
for the actual cofactors. At any complex $b$ with full $y$ degree
of $C$, write $y_i$ for its ten roots with multiplicity. Put
$q_i(t)=\sum_j A_j(b,y_i)t^j$. There is an absolute constant $K$
such that
$$
 \prod_i\|q_i\|_{\rm coeff,\infty}
 \le K\max_{1\le t\le41}\left|\prod_i q_i(t)\right|.
$$
Indeed, normalize each coefficient maximum to one (a zero factor
is trivial). On the resulting compact set the maximum on the
right is positive: a nonzero product of degree at most 40 cannot
vanish at 41 points. Apply the resultant product formula, with
the same leading coefficient factor for every polynomial. Since
the cofactors are quadratic or lower, for a constant $K'$ we get
$$
 |R(b)|\le K'(1+|b|)^{20}\max_{1\le t\le41}|R_t(b)|.
$$
Continuity extends this to all complex $b$. At each zero of $D_*$
the inequality preserves its full multiplicity; at infinity it
gives the degree bound. Thus $R/D_*$ has degree at most 77.

**The removed zeros.** Apart from the excluded factors
$b\Delta d$, the previous 181-degree union already covers all
but two irreducible factors of $D_*$, of degrees five and nine.
The earlier terminal checks at the 59 roots did not assume
anything about the third clock. Applying the same check at
$T=b$ to the other ten real roots excludes all 566 Cartesian
boxes. Thus $D_*(b)\ne0$ for any remaining solution.

**The final 77-degree test.** Interpolate $R/D_*$ at 78 rational
points $b=\pm j/16$ for $1\le j\le39$, where $D_*$ is nonzero.
As in the regular proof the replay uses the refined sealed head
box. At each sample it clears fixed scales and encloses the
coefficients of the second polynomial in the resultant. Let
$h$ be the vector of lower endpoints, $\delta$ the sum of the
interval widths, and $f$ the exact coefficient vector of the
scaled $C$. The resultant at $h$ is an integer; by expanding the
difference one perturbed row at a time, its absolute error is at
most
$$
 10\delta\,\|f\|_1^{18}(\|h\|_1+\delta)^9 .
$$
This uses Hadamard's inequality with the sum of absolute entries
as a row norm bound. Both integer inputs retain their full degrees.
All sample scalings multiply the interpolated polynomial by the
same nonzero constant.

Signed Bernstein subdivision gives a cover by 25 boxes in $b$.
The two projections in $y,z$ give 1,920 Cartesian boxes; here
the full projections suffice without any fiber divisions. The
original terminal equation at $T=b$ leaves 25 of them. In each,
evaluate the earlier third-site polynomial, cubic in $x$, at
$x=V/U$, multiplied by $U^3$. All these enclosures exclude zero,
finishing both orders.

Run `python3 -B sdirk16-last-pair.py` for the exact computation.
It reuses the third-site and regular certificates. This is a
written proof with exact arithmetic, not a Lean theorem.

### A formulation without prescribing a decoder

Keep the fixed head, exact feed, redirects, weighted adjoint,
protected isolation and six-site hypotheses of the grouped
sixteen-stage design. On the nine unprotected coordinates assume
that the three old rows have distinct clocks among the six live
sites and precede all six fresh rows in the unit lower triangular
primitive $L$. Assume literal clocks $\mathbf x=L\mathbf1$ agree
within each site and every fresh share is nonzero.
We need **no prescribed decoder or invertible old frame** if
$$
 M\mathbf g=ML\mathbf g=0 .
$$
Under these two mean identities the same design is impossible.
If $g_1g_2g_3\ne0$ on the old rows, the first identity alone
suffices. This is still a restricted design, not an unconditional
sixteen-stage exclusion.

Write $M=[M_o,N]$, with $N$ the invertible diagonal matrix of
fresh shares. If $B$ is the fresh diagonal block of $L$, put
$S\coloneqq NBN^{-1}$. Then $S$ is unit lower triangular and
$ML-SM$ uses only the old coordinates. On
$\mathbf1,\mathbf x,\mathbf g$ it agrees respectively with
$(EJ-SE)$ applied to $1,X,0$, by the two mean identities.
An invertible old frame therefore gives (3) and the preceding
exclusion applies. Even without that frame we have the two rules
used for the corrections: $ML-SM$ vanishes on old-null vectors,
and on old constants $c$ it gives $c(EJ-SE)1$.

If $M\mathbf g=0$ and $g_1g_2g_3\ne0$, then
$\mathbf g,X\mathbf g,X^2\mathbf g$ span the old coordinates
with zero means. Correcting $L\mathbf g,XL\mathbf g$ with these
puts $ML\mathbf g,XML\mathbf g$ in $Z$, forcing $ML\mathbf g=0$.

**Singular regular frame.** Singularity says that on the three
old rows $\mathbf g=K(\mathbf x)$ for an affine $K$ with
$K(1)=1/2$. In the regular case the zero-mean spanning argument
after (6) gives $M\mathbf d=0$ using only the two mean identities.
The old zero-model rank through length three is two: rank three
is impossible by the arbitrary first-two-row argument, which
uses only old-null transport. If $g_2=0$, then $g_3\ne0$ by
affineness, and $\mathbf g,X\mathbf g,L\mathbf g$ have old rank
three. Thus $g_2\ne0$, and $L\mathbf g$ lies on the old rows in
the span of $\mathbf g,X\mathbf g$.

On these rows $L\mathbf g=(JK)(\mathbf x)+K'\mathbf g$.
The resulting quadratic identity holds at three distinct points,
so $K$ divides $JK$. If $K$ is nonconstant with root $r$, then
$(JK)(r)=-K'r^2/2$, forcing $r=0$. Hence $K=1/2$ or $K=X/2$.
Matching $g_2$ gives $a=3$ or
$a=2$ respectively. The old rank-two alternatives following
(7) give $b=2a-1$: in either case $b=4-a$ is an old collision.
Since $K(\mathbf x)-\mathbf g$ is old-null, we have $SEK=EJK$.

For $f=XK$ and $f=B_3=(X-1)(X-a)(X-b)$, the vectors
$\mathbf w(f)\coloneqq SEf-EJf$ lie in $Z$. Indeed $XK$
has the correctable old values of $X\mathbf g$ and $B_3$ is
old-null. After taking the primitive defect, the old block can
be cleared by the length-four zero-mean spanning set. Write
$k=S_{21}$. For $K=X/2$, if $y=0$ then $SEK=EJK$ gives $z=2$.
But $\mathbf w(X^2)$ has first two values $0,4/3$, while
$\mathbf w(B_3)$ has nonzero first value. The remaining
possibilities, from $SEK=EJK$ and the determinant of the first
two means of $\mathbf w(XK),\mathbf w(B_3)$, are
$$
\begin{array}{c|c|c|l}
 K&y&k&\text{necessary equation after removing }z-y\\\hline
 1/2&1&z-1&z^3-15z^2+42z-10=0\\
 X/2&2&z(z-2)/4&z^3-12z^2+34z-12=0.
\end{array}
$$
All six roots are fresh. Use $f=X$ or $f=X^2$, respectively, a nonzero scalar
multiple of $XK$, to append the row
$w_y(f)R(z)-w_z(f)R(y)=0$ to (12).
The regular last-two-site check used for the second live clock
excludes all six cases, with the other two old labels fixed.

**Singular exceptional frame.** Now $K(b)=(JK)(b)=0$ by the
two exceptional equalities, since $L\mathbf g=(JK)(\mathbf x)+
K'\mathbf g$ on the old rows. Thus $b=0$, $K=X/2$, $a=2$,
$t=1$ and $d_3=2$. The old restrictions of $\mathbf g,L\mathbf g$
are $X/2,(X^2+X)/4$; they clear any old values vanishing at $0$.
Again $S(EX)=E(JX)$. For $j=2,3$ the primitive defects
$\mathbf w(X^j)$ lie in $Z$: correct the old values before
taking the primitive, whose defect then vanishes at old row
three since $(JX^j)(0)=0$. Clear the first two old rows again.

If $y=0$, then $z=2$. If $y=2$, then $k=z(z-2)/4$, and
$\mathbf w(X^3)-3\mathbf w(X^2)$ vanishes at $y$ and therefore
everywhere, since $w_y(X^2)=4/3$. Its value at $z$ is
$-z(z-2)(z^2-6z+4)/4$.

Put $U=M\mathbf d$. Both $XU$ and
$$
      SU+2(EJ-SE)1
$$
are in $Z$. For the first use $X\mathbf d$, and for the second
correct $\mathbf d$ to the constant $2$ on the old block and
apply $L$. Both have third old entry zero, so correct their
other old entries as before.

If either $y$ or $z$ is zero, that live row has no strict taps.
Every vector in $Z$ vanishes there because $\mathbf w(X^2)$ does
and is nonzero at $2$. Thus $U_0=2$, by the second vector above.
The mean at $0$ now equals old row three on the five polynomial
columns, $\mathbf g,L\mathbf g,\mathbf d$ and an old-null preimage
of $\mathbf w(X^2)$. These form a basis by their models and old
ranks, contradicting the nonzero fresh share.

Otherwise $y=2$, $z=3\pm\sqrt5$, $k=z-1$. Because
$w_z(X^2)/w_y(X^2)=-z/2$, every vector in $Z$ has second
value equal to $-z/2$ times its first.
On the two preceding vectors this gives
$$
 U_z=-U_y,\qquad U_y=-2z/(3z-4).
$$
If $T\ne0$, the interpolant for the corrected $X\mathbf d$
is nonzero and satisfies (12), $R(0)=0$ and
$R(z)+zR(2)/2=0$. The Sylvester determinant of the two
terminal quadratics has absolute value greater than $2^{-38}$.
If $T=0$, choose a nontrivial combination
$\alpha\mathbf d+\beta X\mathbf d$ whose interpolant satisfies
$R(0)=2\alpha$. The two vectors have independent first two
means, so the interpolant is not zero. Append the resulting row
$$
 R(z)+zR(2)/2+(1-z/2)U_yR(0)/2=0
$$
to (12). This determinant has absolute value greater than
$2^{-8}$, completing the exclusion.

Run `python3 -B sdirk16-singular-frame.py` for the cubic and
terminal checks. This argument does not assert that ordinary
order ten alone implies the two mean identities.

### Four clock slots under one mean identity

Keep the causal physical six-site assumptions of the decoder-free
result, but assume only \(M\mathbf g=0\). In the sparse case
\(g_2=g_3=0\) on the old block, suppose \(ML\mathbf g\) and
\(M\mathbf d\) are linearly independent. Write the old labels
as \(1,a,b\), and the last and penultimate live labels as
\(T,\tau\). There are at most **64 ordered tuples \((a,b,T,\tau)\)**.
The other live labels and the taps are not classified. This does
not exclude the weak-mean design or change the unrestricted stage
bound. Equation (6) gives \(a=2\pm\sqrt2\) and
\(t=(b^2-4b+2)/(2(a-1))\).

Let \(W\) be the four-dimensional space of zero-model word vectors
through length four, \(B_6\) the monic hull of the six distinct live
labels \(x_i\), and \(q_i\) their signed pooled weights times the
head hull. Put \(m_i=1/(q_iB_6'(x_i))\). The vectors
\(ML\mathbf g,M\mathbf d\) each annihilate weighted moments of degrees
zero through three: their first clock marks are still in \(W\),
so use the first three rows of (1). By cardinal interpolation
these vectors span \((m_i p(x_i))_i\) for \(p\in P_1\).
Including their clock marks gives \(MW=\{(m_i p(x_i))_i:p\in P_2\}\):
the first three rows of (1) give the upper dimension and the two
marked vectors give the reverse inclusion. Thus
\(\ker(M|_W)=\mathbb R\mathbf g\).

At each of the two old labels \(c=a,b\), the old coordinate is a
functional of the mean numerator \(p\in P_2\), since \(g_c=0\).
Its value on \(Xp\) equals \(c\) times its value on \(p\in P_1\)
by taking the clock mark of the length-three preimage in
\(\operatorname{span}\{L\mathbf g,\mathbf d\}\). The functional
is therefore a nonzero multiple of evaluation at \(c\);
nonvanishing follows from rank three on the old coordinates.
Thus the mean at \(c\) on \(W\) is a fixed multiple \(\rho_c\)
of the old read. If \(\rho_c=1\), the mean and old rows agree
on both \(W\) and the five clock monomials, contradicting the
nonzero fresh share. With \(D_2=(X-a)(X-b)\), the means of the
old-null part of \(W\) are exactly the line of
\((m_iD_2(x_i))_i\); the two roots clear the old second and third
rows and a multiple of \(\mathbf g\) clears the first.

An old-null input of model \(K\) consequently has mean
\((1-\rho_c)K(c)\) at \(c=a,b\), by subtracting the clock
evaluation of \(K\). If \(D_2\) divides \(K\), its whole mean
is \(EK\) plus a multiple of \((m_iD_2(x_i))_i\).

**Last label.** On old-null inputs \(ML=SM\). The physical
old-null input with mean the terminal unit vector exists by the
nonzero fresh shares, and the fifth monomial columns and four
pure columns span the nine physical coordinates. The last column
of \(S\) is the terminal unit vector. By (1) its model divided
by \(q_T\) is the unique polynomial \(R_T\in P_4\) with
\(\mathcal M\)-moments \(1,T,T^2\) at degrees \(0,1,2\) and
two vanishing primitive-defect moments
\(\mathcal M(X^j(JR_T-R_T))\), \(j=0,1\). The five rows are
invertible by (1), hence \(R_T\) is at most quadratic in \(T\).
By the old-coordinate rule, \(R_T(c)=0\) if and only if
\(c\ne T\) for \(c=a,b\). Thus \(T=a\) or \(R_T(a)=0\),
and \(b=T\) or \(R_T(b)=0\). The directed replay brackets
both quadratic \(T\)-roots and counts the real choices of \(b\),
giving ten triples for \(a=2-\sqrt2\) and twelve for
\(a=2+\sqrt2\). Ten triples have a fresh terminal label.

**Penultimate label.** If \(\tau\) is one of \(a,b\), count it
directly. Otherwise the old-null input with penultimate unit mean
has model \(D_2H\) for nonzero \(H\in P_2\). The model is nonzero
because the old-null zero-model line has four nonzero mean sites.
Its \(S\)-image differs from its mean only at \(T\), and (1) gives
\[
 D_T(D_2H)=0,\qquad D_T(K)=\mathcal M((X-T)(JK-K)).
\]
When \(T\in\{a,b\}\), let \(N_\tau(F)=\mathcal M(D_2(X)(X-\tau)F)\).
The remaining three nonmissing sites give a degree-three cardinal
quadrature for \(N_\tau\), since their hull times \(D_2(X)(X-\tau)\)
is \(B_6\) and \(\mathcal M(B_6)=0\). Their cardinal numerators
are \(q_iB_6'(x_i)\). The rule for the means shows that \(H(x_i)\)
there is proportional to \(1/(q_iB_6'(x_i))\), so summing the
leading cardinal coefficients gives \(N_\tau(H)=N_\tau(XH)=0\).
Therefore these two rows and \(D_T(D_2\,\cdot)\) are dependent
on \(P_2\). The determinant is at most quadratic in \(\tau\).
Exact sign brackets give at most two real choices on eleven
triples and a negative discriminant on the twelfth, at most 22
additional choices altogether.

If \(T\notin\{a,b\}\), put \(N(F)=\mathcal M(D_2(X)(X-T)F)\).
When \(\tau\) is also nonmissing, the two remaining nonmissing
sites give a degree-two cardinal quadrature for \(N((X-\tau)\cdot)\),
again by \(\mathcal M(B_6)=0\). The same leading-coefficient
calculation gives \(N((X-\tau)H)=0\). The terminal model
divided by \(D_2\) satisfies this equation too by the two clock
moments at \(T\). The terminal and penultimate models are
independent, since a nontrivial combination of their two unit
means cannot lie in the four-site old-null zero-model line.
Thus the two rows \(N((X-\tau)\cdot)\) and \(D_T(D_2\,\cdot)\)
are proportional on \(P_2\). A separated minor determines at
most one nonmissing \(\tau\) per fresh-terminal triple.

This counts at most \(10(2+1)+12+22=64\) tuples. Run the
[exact directed replay](sdirk16-weak-mean-terminal.py) with the
sealed head provider. This is not a Lean theorem.

### Two terminal configurations in the sparse weak-mean case

Keep the preceding hypotheses \(M\mathbf g=0\), \(g_2=g_3=0\) on the old
block, and \(ML\mathbf g,M\mathbf d\) linearly independent. The terminal
and penultimate live labels are \(T,\tau\). Call \(a,b\) the two missing
labels, referring to the zero entries of \(\mathbf g\) on the old block;
both labels still occur among the six live sites. If both terminal
labels are outside \(\{a,b\}\), no tableau in this chart is possible.
If both belong to \(\{a,b\}\), there are at most **240 ordered live clock
configurations**, and label \(1\) cannot occur in either of the first
two positions. The mixed and both-missing terminal cases are completely excluded
in the final two arguments below; the intermediate finite count is
useful in deriving those exclusions.

Put \(D_2=(X-a)(X-b)\), \(N(F)=\mathcal M(D_2F)\). At any live label
\(x_i\), set \(n_i=q_iB_6'(x_i)\ne0\) and \(m_i=1/n_i\). For \(c=a,b\),
write \(\gamma_c\) for the reciprocal of the proportionality between
the mean numerator's value at \(c\) and its old coordinate, and let
\(\Gamma_K\) be the affine interpolant with values \(\gamma_cK(c)\).
The old-null input of model \(K\) can be chosen with means
\(F(K)=EK-\mathbf m E\Gamma_K\). Indeed, clear its old coordinates
using \(\mathbf g,L\mathbf g,\mathbf d\), whose mean numerators are of
degree at most one and whose old projections span all three rows.
Any other old-null input of model \(K\) has mean differing from \(F(K)\)
by a multiple of \(\mathbf m E D_2\).

**The first two rows.** For \(\deg K\le3\) these corrections cost at
most length three, and the same correction for \(JK\) costs at most
four. Thus \(SF(K)-F(JK)\in Z=\mathbb R\mathbf m E D_2\), by applying
\(L\) to the old-null input of model \(K\) and subtracting the chosen
old-null input of model \(JK\). The first live label cannot be a
missing label \(c\): at such a row the identity would require
\((1-\rho_c)\mu_cK=0\) for every cubic, contradicted by \(K=1,X\).
Here \(\mu_x K=(JK-K)(x)\).

For first two labels \(y,z\) outside \(\{a,b\}\), put
\(D_y=D_2(y)\), \(D_z=D_2(z)\). The two coordinates of the defect
are proportional to \(D_y/n_y,D_z/n_z\). Write \(k=S_{21}\) and let
\(\Gamma_{\mu K}\) interpolate \(\gamma_c\mu_cK\) at \(a,b\). Then
\[
 \begin{aligned}
 \mathcal B_K &\coloneqq
 D_y(n_z\mu_zK-\Gamma_{\mu K}(z))
 -D_z(n_y\mu_yK-\Gamma_{\mu K}(y)),\\
 0&=\mathcal B_K-kD_y(n_z/n_y)
       \bigl(n_yK(y)-\Gamma_K(y)\bigr).
 \end{aligned}
\]
In particular both \(\Gamma_{\mu K}\) terms are retained even if
\(K(a)=K(b)=0\). Taking \(K=D_2\) gives
\(kD_y^2n_z=\mathcal B_{D_2}\), so
\[
 \mathcal G_K\coloneqq D_y n_y\mathcal B_K
     -\mathcal B_{D_2}\bigl(n_yK(y)-\Gamma_K(y)\bigr)=0.
 \tag{17}
\]
For \(K=(X-y)D_2\) we obtain \(\mathcal B_K=0\) directly, without
eliminating the tap.

**Both terminal labels outside \(\{a,b\}\).** On the ten fresh-terminal
triples, the previous replay determines the single nonmissing
penultimate candidate \(\tau\) and separates it from \(0,1,a,b,T\).
Then the full label set is \(1,a,b,T,\tau,w\); with \(B_5\) the hull of
the five listed fixed labels, \(\mathcal M((X-w)B_5)=0\) fixes \(w\).
The replay separates that coefficient and all collisions.

The first label \(y\) is \(1\) or \(w\). If the second label is a
missing label \(c\), take \(K=(X-y)D_2\). Its mean input vanishes at
the first two positions, so \(F(JK)\) has zero value at \(c\) by the
defect relation. There \(F_c(JK)=(1-\rho_c)(JK)(c)\), hence
\[
   0=-12(JK)(c)/c^2=c^2-2c(c'+y)+6c'y,
\]
where \(c'\) is the other missing label. The replay separates this
quantity by \(1/8\) on all forty cases. Otherwise \((y,z)\) is \(1,w\)
or \(w,1\). In \(\mathcal B_{(X-y)D_2}=0\) the coefficient of
\(\gamma_a\) separates from zero on all twenty orders. Eliminate it
and use (17) with \(K=1,X\). The resulting two polynomials of degree
at most two in the remaining scale have padded Sylvester determinant
of absolute value at least \(1/4\) in the replay normalization.
Thus neither order works.

**Both missing labels last: recovering the scales.** Let \(A_4\) be
the hull of the first four labels. All of these are nonmissing;
\(A_4=(X-y)(X-z)V\) with a monic quadratic \(V\). The four sites give a
cardinal quadrature for \(N\), exact through degree four since
\(N(A_4)=\mathcal M(B_6)=0\); at them \(n_x=N(A_4/(X-x))\).
Put \(U=R_T/(X-\tau)\), with arbitrary nonzero normalization. The
penultimate unit-mean model has the form \((X-T)H\), of degree at most
four. Its first-four values give \(H(x)n_x\) affine in \(x\):
the interpolation correction divided by \(X-T\) is constant, and
the old-null zero-model correction divided by \(X-T\) is linear.
Therefore \(N(H)=N(XH)=0\) by the four-site cardinal leading-coefficient
sums. Also \(D_T((X-T)H)=0\) from the penultimate column of \(S\).
The replay separates at \(\tau\) the signed-cofactor kernel of these
three rows on \(\mathcal P_3\), so \(H\) is determined up to scale
and \(H(\tau)\ne0\). Likewise \(N(U)=N(XU)=0\) by the terminal moments
and \(U(T)\ne0\).

For \(W=H,U\) let
\[
 \Lambda_{A_4}(W)(X)=
 N_Y\!\left(\frac{W(X)A_4(Y)-A_4(X)W(Y)}{Y-X}\right).
\]
The divided polynomial is evaluated literally, with \(N_Y\) acting
on \(Y\). It is linear in \(A_4\), and at a root \(x\) of \(A_4\) it
equals \(W(x)n_x\). Its coefficients at \(X^3,X^2\) vanish on
\(N(A_4)=0\), by \(N(W)=N(XW)=0\). The terminal unit-mean model is
\(q_TR_T=q_T(X-\tau)U\) if \(R_T\) has the moment normalization of the
preceding proof. On the first four sites its zero means give
\(q_TU(x)n_x=q_T\gamma_T U(T)-\beta_T(x-T)\) for some scalar
\(\beta_T\). The penultimate model similarly gives
\(H(x)n_x=\gamma_\tau H(\tau)-\beta_\tau(x-\tau)\).
Hence
\[
 \gamma_T=\frac{\Lambda_{A_4}(U)(T)}{U(T)},\qquad
 \gamma_\tau=\frac{\Lambda_{A_4}(H)(\tau)}{H(\tau)}.
\]
Both formulas are unchanged by scaling \(U,H\). Off the scalar
hyperplane use the full polynomial evaluation in these definitions.
In particular if \(c\in\{a,b\}\) is formally a root \(y\) or \(z\) of
\(A_4\), its scale still equals \(N(A_4/(X-c))\). This gives the exact
collision factors without taking numerical limits.

**Both missing labels last: finite reduction.** For \(K=(X-y)D_2\),
\(\mathcal B_K\) has coefficients of bidegree at most \((4,4)\) in
\(y,z\) for fixed \(V\). It vanishes at \(z=y\), and at either old
collision by the preceding evaluation of \(\gamma_c\). Thus
\[
 \mathcal Q(V)=\frac{\mathcal B_{(X-y)D_2}}{(z-y)D_yD_z}
\]
is a linear row in \(V\) of bidegree at most \((1,1)\).
The scalar row \(N(A_4)=N(X(X-y)V)-z n_z\) has top \(z\)
coefficient \(-n_z\), while the top \(z\) coefficient of \(\mathcal Q\)
is \(n_z/4\), from the top term of \(J((X-y)D_2)\). The cross
product \(\widehat V\) of the two coefficient rows on \(1,X,X^2\)
therefore has bidegree at most \((2,1)\). In rank two an admissible
\(V\) is proportional to \(\widehat V\); at rank drop the cross
product is zero and still satisfies all required homogeneous
equations. No division by its leading coefficient is used.

For \(K=1,X\), evaluate (17) on this cross product. It has
bidegree at most \((9,6)\): \(n_y,n_z\) have bidegrees bounded by
\((2,2),(3,1)\), \(\Gamma(y),\Gamma(z)\) by \((4,2),(3,3)\), and
\(\mathcal B_{D_2}\) by \((5,4)\). Its structural divisor is
\((z-y)D_y^2D_z\). At equality the two rows coincide. At \(z=c\)
both \(\mathcal B\) terms vanish because \(\gamma_c=n_z\).
At \(y=c\), both \(\mathcal B\) terms and
\(n_yK(y)-\Gamma_K(y)\) vanish because \(\gamma_c=n_y\); the
first product already contains \(D_y\). None of the removed factors
vanishes on actual first-two labels in this subcase.

If \(y=1\), the cross product is affine in \(z\). The scalar
equation gives \(n_z\) constant in \(z\), so the degrees of
\(\Gamma(y),\Gamma(z),\mathcal B_{D_2}\) are at most \(2,3,4\);
equation (17) has degree at most six. If \(z=1\) the cross product
has degree at most two in \(y\), and the scalar equation gives
\(\deg_y n_y\le1\). The corrected linear equation also gives
\(\mathcal B_{XD_2}=y\mathcal B_{D_2}\). Its left side has degree
at most five, so \(\mathcal B_{D_2}\) has degree at most four, and
(17) has degree at most eight. In these twenty-four cases, a
separated Sylvester determinant between two coefficients of the
cross product rules out rank loss. In the two cases, remove the
factors \((z-1)D_z\) or \((y-1)D_y^2\), respectively. The two gates
have degree at most three; the replay's Sylvester determinants
have absolute value at least \(2^{-148}\) in its normalization.
Thus \(1\) is not in either of the first two slots.

Now \(y,z\) are both fresh and \(V=(X-1)(X-w)\).
The necessary equation \(\widehat V(1)=0\) is
\(C_0(y)+zC_1(y)=0\) with \(\deg C_i\le2\).
All twelve Sylvester determinants of \(C_0,C_1\) separate, so
\(C_1(y)=0\) gives no placement, and otherwise \(z=-C_0(y)/C_1(y)\).
After removing the structural divisor from \(\mathcal G_1\) its
bidegree is at most \((4,3)\); substituting that rational value
of \(z\) and clearing the denominator yields degree at most ten
in \(y\). The replay separates the unreduced \(\mathcal G_1\) at
\(y=-2,z=-C_0(-2)/C_1(-2)\) on each fiber, with all factors
nonzero, proving nonidentity. This sample does not require a
monic or nonzero-top-coefficient guard on \(\widehat V\).

For each \(y,z\), the scalar equation is affine in \(w\).
If both coefficients vanish, the equations
\(N(X^j(X-1)(X-y)(X-z))=0\), \(j=0,1\), determine \(y+z,yz\)
by a separated \(2\times2\) determinant. The replay checks both
orders of the resulting distinct roots and separates
\(\mathcal Q(X-1)\), so even there the corrected row fixes \(w\).
There are twelve old-terminal triples, at most ten choices of
\(y\) on each, and at most two orders for \(1,w\) in positions
three and four. This gives the stated bound of 240.

The [both-missing replay](sdirk16-weak-mean-both-last.py) and
[both-nonmissing replay](sdirk16-weak-mean-both-fresh.py) use the
sealed-head provider of the preceding
clock theorem; the extra higher moments in the both-last replay
are integrals used in the Bezout polynomial, not additional
quadrature assumptions. Both results are written mathematics with
directed exact arithmetic, not Lean theorems, tableau constructions,
or changes to the unrestricted strict SDIRK10 stage bounds.

### One terminal label missing under one mean identity

Keep the hypotheses of the sparse weak-mean result: \(M\mathbf g=0\),
\(g_2=g_3=0\) on the old block, and \(ML\mathbf g,M\mathbf d\)
linearly independent. If precisely one of the last two live labels
belongs to \(\{a,b\}\), **the tableau is impossible in this chart**. The mixed case has at most 42 terminal tuples:
twenty with a fresh last label and a missing penultimate label,
and twenty-two with a missing last label and a fresh penultimate
label. In this subcase the second live label is not missing either.

Write \(C\) for the missing label in the terminal pair, \(c\) for
the other missing label, and \(\xi\) for the nonmissing label in
the terminal pair. The other live labels are \(1,u,v\). Keep
\(D_2=(X-a)(X-b)\), \(N(F)=\mathcal M(D_2F)\), and the same scales
\(\gamma_C,\gamma_c\) and two-row expressions in (17).

**One correction scale is fixed.** The old-null input with mean the
unit vector at \(C\) has a model of the form \((X-c)H\). All four
nonmissing means are zero, so after dividing out \(X-c\) the
values \(H(x)n_x\) are affine in \(x\), and that affine function
takes the value \(\gamma_CH(C)\) at \(C\). The quadrature for
\(N\) on the four nonmissing sites is exact through degree four
because their hull \(A=(X-1)(X-\xi)(X-u)(X-v)\) satisfies
\(N(A)=\mathcal M(B_6)=0\). It follows that \(N(H)=N(XH)=0\).
If \(C=T\), take \(H=R_T/(X-c)\) up to scale. If \(C=\tau\),
the penultimate primitive equation \(D_T((X-c)H)=0\) determines
\(H\) up to scale together with the two \(N\)-moment equations:
the replay separates the signed-cofactor kernel at \(C\).
In either case \(H(C)\ne0\) and
\[
  \gamma_C=\Lambda_A(H)(C)/H(C)
\]
by the same Bezout evaluation as in the both-missing terminal case.
In particular \(\gamma_C\) is linear in the coefficients of \(A\).

Put \(r_j=\mathcal M(D_2(X)(X-\xi)(X-1)X^j)\) for \(j=0,1,2\).
Scalar quadrature gives
\[
 r_2-r_1(u+v)+r_0uv=0,\qquad
 v=\frac{r_1u-r_2}{r_0u-r_1}.
\]
The replay separates \(r_0r_2-r_1^2\), so a zero denominator
cannot have a simultaneous zero numerator and gives no placement.

**The second label cannot be missing.** The first label \(y\)
is nonmissing, as in the preceding proof. If the second label
is missing, it is \(c\). The paid cubic \(K=(X-y)D_2\) gives
\((JK)(c)=0\) by its zero input means at the first two rows and
the zero of \(Z\) at \(c\). Thus
\(c^2-2c(C+y)+6Cy=0\). This excludes \(y=1\) on all 42 terminal
tuples. Otherwise \(y=y_c=c(2C-c)/(6C-2c)\) is one of the two
unspecified fresh labels; the denominator separates and the
scalar equation determines the other fresh label. On the second
row, for any \(K\) the condition of zero defect at \(c\) is
\[
 (1-\rho_c)\mu_cK=kF_y(K).
\]
Apply this first to \(K=D_2\), which has \(F_y(K)=D_y\), and then
to \(K=X-c\), which has \(\mu_cK=-c^2/2\) and
\(F_y(K)=(y-c)(1-\gamma_C/n_y)\). The necessary equality is
\[
 -c^2/2=\frac{(JD_2)(c)}{D_y}(y-c)(1-\gamma_C/n_y).
\]
The replay separates the two sides on all 42 tuples with
\(y=y_c\), excluding all missing-second orders.

**The two nonmissing first labels.** Up to assigning the names
\(u,v\) to the remaining fresh labels, the possibilities for
\((y,z)\) are \((1,u),(u,1),(u,v)\). The paid necessity
\(\mathcal B_{(X-y)D_2}=0\) is now affine in the one free scale
\(\gamma_c\). Its coefficient is
\[
  \frac{(z-y)(y-C)(z-C)}{c-C}\,
     (J((X-y)D_2))(c).
\]
All prefactors are nonzero on the chart. If this coefficient
vanishes, then \(y=y_c\) as above; this cannot happen for \(y=1\)
and otherwise fixes \(u\), whether or not the scales are themselves
determined on that fiber. For all other placements, solve the
affine equation for \(\gamma_c\) and substitute into the gate
\(\mathcal G_1=0\) for the constant polynomial. In each of the
126 combinations of terminal tuple and first-two placement,
the replay separates this rational expression at a guarded
integer sample of \(u\), proving its numerator is not the zero
polynomial.

Let \(\ell_c(X)=(X-C)/(c-C)\) and let \(\ell_C\) be the other affine cardinal polynomial. Write
\(\mathcal B_V^0=\mathcal B_V|_{\gamma_c=0}\), \(K=(X-y)D_2\),
\(\mu=(JK-K)(c)\), and \(d_*=(z-y)(z-C)\). The coefficient of
\(\gamma_c\) in \(\mathcal B_V\) is \(d_*\ell_c(y)(JV-V)(c)\).
For \(\mu\ne0\), solving \(\mathcal B_K=0\) gives
\(d_*\ell_c(y)\gamma_c=-\mathcal B_K^0/\mu\).
Thus, setting \(E_V=\mu\mathcal B_V^0-(JV-V)(c)\mathcal B_K^0\),
equation (17) for the constant polynomial becomes the polynomial equation
\[
  \mu d_*D_y n_yE_1
   -E_{D_2}\bigl[\mu d_*(n_y-\gamma_C\ell_C(y))+\mathcal B_K^0\bigr]=0.
  \tag{18}
\]
The left side is exactly \(\mu^2d_*\mathcal G_1\) after substitution.
All divisors in deriving it are nonzero on the ordinary fibers:
\(c-C\ne0\), \(y-C\ne0\), \(z-C\ne0\), \(z-y\ne0\), and \(\mu\ne0\).
The current \(\mathcal G_1\) sample in each of 126 fibers therefore certifies
nonidentity of (18) on that fiber. The same sample already separates
\(d=r_0u-r_1\) and every collision of the six live labels.

Here is the degree calculation before substituting \(v=(r_1u-r_2)/d\).
An entry \((i,j)\) is an upper bound in the independent variables \(u,v\).

| Quantity | \((y,z)=(1,u)\) | \((y,z)=(u,1)\) | \((y,z)=(u,v)\) |
|---|---:|---:|---:|
| \(n_y\) | (1,1) | (0,1) | (0,1) |
| \(n_z\) | (0,1) | (1,1) | (1,0) |
| \(D_y\) | (0,0) | (2,0) | (2,0) |
| \(\mu\) | (0,0) | (1,0) | (1,0) |
| \(d_*\) | (2,0) | (1,0) | (1,2) |
| \(n_y-\gamma_C\ell_C(y)\) | (1,1) | (2,1) | (2,1) |
| \(\mathcal B_K^0\) | (4,1) | (4,1) | (4,4) |
| \(\mathcal B_1^0,\mathcal B_{D_2}^0\) | (3,1) | (3,1) | (3,3) |
| \(E_1,E_{D_2}\) | (4,1) | (4,1) | (4,4) |
| Left side of (18) | (8,2) | (8,2) | (8,8) |

The cardinal polynomials for \(n_y,n_z\) omit the indicated root from
\(A=(X-1)(X-\xi)(X-u)(X-v)\). The Bezout evaluation defining \(\gamma_C\)
is linear in \(A\), hence of bidegree at most \((1,1)\).
For the \(\mathcal B\) rows, use
\[
 \mathcal B_V^0
 =D_y n_z(JV-V)(z)-D_z n_y(JV-V)(y)
 +\gamma_C\frac{(z-y)(y-c)(z-c)}{C-c}(JV-V)(C).
\]
For \(V=1,D_2\) the primitive defect has degree at most three in
its evaluation point; for \(V=K\) it is affine in \(y\) and degree
at most four in the evaluation point. These bounds give the displayed rows.

**Remove the forced collision factors.**

The polynomial in (18) has the additional divisor
\[
 (z-y)^2(z-C)^2(y-C)^2(y-c)^2(z-c).
\]
These are nonzero constants or distinct irreducible linear factors
in the three independent \((u,v)\) cases. To see the orders of vanishing,
write \(L=\mu d_*(n_y-\gamma_C\ell_C(y))+\mathcal B_K^0\). At \(z=y\),
the factor-deleted hulls for \(n_y,n_z\) agree, so all \(\mathcal B_V^0\)
vanish; therefore \(E_V,L,d_*\) vanish. At \(z=C\) use the off-scalar-shell
Bezout identity \(\gamma_C=n_z\), then all \(\mathcal B_V^0\), \(E_V,L,d_*\)
vanish. At \(y=C\), the same identity gives \(\gamma_C=n_y\), so
\(\mathcal B_V^0,E_V,L,D_y\) vanish. At \(y=c\) use
\(\mathcal B_V^0=-D_z n_y(JV-V)(c)\) and \(d_*=D_z\). Thus
\(E_V,L,D_y\) vanish. At \(z=c\) use
\(\mathcal B_V^0=D_y n_z(JV-V)(c)\), so \(E_V\) vanishes.
Each product in (18) therefore has at least the stated multiplicities.

Every removed factor is nonzero on an actual placement; the resulting
bidegrees are at most ((3,2),(2,2),(2,3)).

#### Exclusion by the two remaining primitive equations

For \(V=1,X\) the elimination used in (18) gives
\[
 \mathcal F_V=\mu d_*D_y n_y E_V-E_{D_2}
 [\mu d_*(n_yV(y)-\gamma_C\ell_C(y)V(C))+V(c)\mathcal B_K^0]=0 .
\]
Indeed this is \(\mu^2d_*\mathcal G_V\) after eliminating \(\gamma_c\).
The same factor
\[
 D_*=(z-y)^2(z-C)^2(y-C)^2(y-c)^2(z-c)
\]
divides \(\mathcal F_V\), term for term. For \(V=X\) the earlier
collision proof is unchanged: at \(y=C\) the two \(V(C)\) values
coincide, and at \(y=c\) the bracket is
\(V(c)(\mu D_z n_y+\mathcal B_K^0)=0\).
Thus \(Q_V=\mathcal F_V/D_*\) is a polynomial with bidegrees at most
\((3,2),(2,2),(2,3)\) for \((y,z)=(1,u),(u,1),(u,v)\), respectively.
The matrix of \(\mathcal B_V^0\) degrees is unchanged because
\((JX-X)(x)=x^2/2-x\) has degree two, and
\(n_y y-\gamma_C\ell_C(y)C\) has the same bounds as the constant-\(V\)
counterpart. All removed factors are nonzero on actual first-two
labels.

**Degrees after the scalar relation.** Write
\(d=r_0u-r_1\), \(v=(r_1u-r_2)/d\). In addition to the earlier
\(r_0r_2-r_1^2\ne0\), the replay separates \(r_0\) and \(r_1-r_0 C\),
\(r_1-r_0c\). Thus at infinity \(v\) tends to
\(u_0=r_1/r_0\notin\{C,c\}\); at \(u_0\), \(v\) has a simple pole.
The factor-deleted cardinal polynomials give, identically on this
scalar relation,
\[
 n_u=r_1-r_0v=(r_0r_2-r_1^2)/d,\qquad n_v=-d.
\]
When one of \(u,v\) grows and the other stays bounded, both \(n_1\)
and \(\gamma_C\) grow at most linearly in the growing label, by
their cardinal and Bezout formulas. All of these are formal bounds
on rational functions, so no existence of a tableau at a pole or at
infinity is assumed.

If \(z\) grows, \(y\) stays bounded away from \(C,c\), and
\(n_z=O(1/z)\), \(n_y,\gamma_C=O(z)\). Then
\(\mathcal B_K^0,\mathcal B_V^0,\mathcal B_{D_2}^0=O(z^3)\) and
\(E_V,E_{D_2}=O(z^3)\). Since \(d_*=O(z^2)\), the two terms of
\(\mathcal F_V\) are \(O(z^6)\), while \(D_*\) grows as a nonzero
constant times \(z^5\). Therefore \(Q_V=O(z)\). This applies to
\(z=u\) at infinity for \((1,u)\), and to \(z=v\) at the pole for
\((u,v)\).

If \(y=u\) grows, \(z\) stays bounded away from \(C,c\), and
\(n_y=O(1/y)\), \(n_z,\gamma_C=O(y)\). The bounds
\(\mathcal B_K^0=O(y^4)\), \(\mathcal B_V^0=O(y^3)\) give
\(E_V=O(y^4)\). The leading \(y\) cancels in the special row
\[
 E_{D_2}=\mathcal B^0_{\, (J(XD_2)-XD_2)(c)D_2
                                    -(JD_2-D_2)(c)XD_2}.
\]
This is the \(\mathcal B^0\) row of a fixed cubic, so
\(E_{D_2}=O(y^3)\): the only quartic primitive term is at \(y\)
and is multiplied by \(n_y\); the terms at bounded \(z,C\) give
at most cubic growth. The bracket in \(\mathcal F_V\) is
\(O(y^4)\), and \(\mu,d_*=O(y)\), \(D_y=O(y^2)\), hence
\(\mathcal F_V=O(y^7)\). The structural divisor grows as a
nonzero constant times \(y^6\). Again \(Q_V=O(y)\). This applies
at infinity for both \((u,1)\) and \((u,v)\).

For \((1,u)\) and \((u,1)\), the bidegree already shows
\(d^2Q_V(u,v(u))\) is a polynomial, and the growth at infinity
bounds its degree by three. For \((u,v)\), the bidegree first
gives \(d^3Q_V(u,v(u))\) polynomial. The simple-pole bound
\(Q_V=O(v)=O(1/d)\) shows its numerator is divisible by \(d^2\).
Thus \(d Q_V(u,v(u))\) is a polynomial of degree at most two by
its growth at infinity. The three degree bounds are \(3,3,2\).

**Exact checks.** For each of the 126 ordinary fibers, interpolate
these two known degree-bounded polynomials at four, four, or
three guarded integer values of \(u\), respectively. Every
evaluation encloses the same polynomial by the degree proof and
the true isolated clock intervals. One additional sample on each
fiber is checked against the reconstructed polynomial. The
corresponding padded Sylvester determinants all have absolute
value at least \(2^{-143}\) in the stated normalization. A
common finite root would force the padded determinant to vanish;
no claim about actual leading-degree equality is needed.

For \(\mu=0\), \(y=1\) is already excluded by the earlier
evaluation. Otherwise \(y=u=y_c\) and the Moebius relation fixes
\(v\). The coefficient of \(\gamma_c\) vanishes, so the necessary
condition is directly \(\mathcal B_K^0=0\). The replay separates
this value in each of the 84 choices of terminal tuple and
placement \((u,1),(u,v)\). It also retains the existing 42
missing-second exclusions. Together they exclude every mixed
terminal arrangement. With the both-nonmissing exclusion and
the prior both-missing reduction, only the final both-missing case
is left in the sparse \(g_2=g_3=0\),
\(ML\mathbf g,M\mathbf d\) independent weak-mean subcase.

This is not a claim about the dependent or unrestricted
sixteen-stage class, exact taps or tableaux, stage bounds, or
Lean certification. The [exact replay](sdirk16-weak-mean-mixed.py) only refines existing isolated
terminal boxes by sign brackets and uses directed dyadic arithmetic.

### Exclusion of the final both-missing placements

In the sparse weak-mean independent chart, retain a missing last \(T\)
and missing penultimate \(P\), and the existing exclusion of label \(1\)
in the first two positions. Thus the first two labels \(y,z\) are
fresh, besides the labels \(1,w\) in positions three and four.
Retain \(C_0(y)+z C_1(y)=0\) from \(\widehat V(1)=0\) and the exact
checks that \(C_0,C_1\) are coprime; \(z=-C_0(y)/C_1(y)\).
The guards \(C_1(y)\ne0\) and \(D_yD_z(z-y)\ne0\) hold at actual
placements.

**Keep the scalar row rather than the cross product.** Put
\[
 r_j=N(X^j(X-1)),\qquad
 S_j=r_{j+2}-(y+z)r_{j+1}+yzr_j,\quad j=0,1.
\]
The scalar equation for the monic candidate
\(V=(X-1)(X-w)\) is \(S_1-wS_0=0\).
If \(S_0=0\) but \(S_1\ne0\), no candidate exists.
If \(S_0\ne0\), use the unnormalized representative
\(\widetilde V=(X-1)(S_0 X-S_1)=S_0V\).
The row \(\mathcal Q\) from the corrected primitive on \((X-y)D_2\)
satisfies
\(\mathcal Q(\widetilde V)=S_0\mathcal Q(X(X-1))-S_1\mathcal Q(X-1)
=\widehat V(1)\).
This is the same cross determinant restricted to the basis \(X-1,X(X-1)\),
whose coefficient-vector cross product is \((1,1,1)\). In particular
both equations \(N((X-y)(X-z)\widetilde V)=0\) and
\(\mathcal Q(\widetilde V)=0\) hold as identities on the rational
curve \(z=-C_0/C_1\), independently of actual solutions.
There is no need to divide by any component of \(\widehat V\).

If \(S_0=S_1=0\), the two equations in \(s=y+z,p=yz\) have the
already separated determinant \(r_0r_2-r_1^2\).
Their only possible \(y,z\) are the two ordered distinct roots of
\(e(X)=X^2-sX+p\). In both orders the previous replay already
separates \(\mathcal Q(X-1)\). Solve
\(w=\mathcal Q(X(X-1))/\mathcal Q(X-1)\) and evaluate (17) directly
with \(V=(X-1)(X-w)\). One of the two gates \(K=1,X\) separates in
each of the 24 exceptional placements.

**Regular degrees.** In the first two independent variables \(y,z\),
the coefficients of \(\widetilde V\) have bidegree at most \((1,1)\).
For its factor-deleted \(n_y,n_z\) the bounds are \((1,2),(2,1)\).
The two scales, linear in \(A_4=(X-y)(X-z)\widetilde V\), have
bounds \((2,2)\); the affine corrections at \(y,z\) have bounds
\((3,2),(2,3)\). Thus \(\mathcal B_K\), for \(K=1,X,D_2\),
has bidegree at most \((4,4)\), and \(\mathcal G_1,\mathcal G_X\)
at most \((7,6)\). The prior exact structural factor
\(D_*=(z-y)D_y^2D_z\), of bidegree \((5,3)\), applies to any \(V\)
and hence to \(\widetilde V\). For \(K=1,X\),
\(C_1(y)^3(\mathcal G_K/D_*)(y,-C_0(y)/C_1(y))\) is a polynomial
of degree at most eight.

Both roots of \(e\) give \(\widetilde V=0\) on this curve:
the exceptional \(z\) satisfies \(C_0+zC_1=0\), and \(C_1\)
does not vanish there by coprimality. At these two roots \(D_*\ne0\)
by the exact clock guards. Since \(\mathcal G_K\) is homogeneous
quadratic in the coefficients of \(V\), the polynomial just
displayed is divisible by \(e(y)^2\).

Finally, the replay separates the quadratic coefficient of \(C_1\)
and the two leading combinations \(C_{0,2}+aC_{1,2}\),
\(C_{0,2}+bC_{1,2}\). At infinity \(z=-C_0/C_1\) therefore stays
bounded away from \(a,b\). Now \(\widetilde V=O(y)\) coefficientwise,
\(n_z=O(y^2)\), and \(n_y=O(1)\), by the exact scalar identity
\(y n_y=N(X(X-z)\widetilde V)\). The correction scales are
\(O(y^2)\), and their affine evaluations at \(y,z\) are
\(O(y^3),O(y^2)\). It follows from its explicit row formula that
\(\mathcal B_K=O(y^4)\) for \(K=1,X,XD_2\): the largest primitive
at \(y\) is quartic and is multiplied by bounded \(n_y\).
Also \(\mathcal B_{XD_2}=y\mathcal B_{D_2}\) on the curve by
\(\mathcal Q(\widetilde V)=0\), so \(\mathcal B_{D_2}=O(y^3)\).
Both terms of \(\mathcal G_1,\mathcal G_X\) are therefore
\(O(y^6)\), while \(D_*\) grows as a nonzero constant times \(y^5\).
It follows that the two normalized polynomials
\[
  \frac{C_1(y)^3}{e(y)^2}(\mathcal G_K/D_*)
          (y,-C_0(y)/C_1(y)),\qquad K=1,X,
\]
have degree at most three, not four.

In each of the 12 ordinary fibers, exact directed interpolation
at four guarded integers gives both cubics; one additional guarded
sample checks the reconstructed enclosure. All padded \(6\times 6\)
Sylvester determinants separate by at least \(2^{-235}\) in replay
normalization, so the two polynomials have no common finite root.
Every divisor in constructing them is nonzero on an actual
ordinary placement, including \(e(y)\) by the exceptional split.
The existing 24 first-two exclusions, the 24 extraordinary
values of \((y,z)\) checked directly above, and the 12 cubic
Sylvesters prove the complete both-missing exit.

Together with the both-nonmissing and mixed exits, this excludes
the sparse \(Mg=0,\ g_2=g_3=0,\ MLg,Md\) independent six-live-site
weak-mean chart. The exclusion retains all its ingress assumptions,
including the sealed head and physical old-before-fresh chronology.
It is not an unrestricted SDIRK10 stage bound or a Lean theorem.
The [exact replay](sdirk16-weak-mean-both-last.py) uses the same terminal provider.

The [dependent-defect companion](SDIRK16-WEAK-MEAN-DEPENDENT.md)
excludes the sparse actual-proportional branch by the
[early-placement proof](SDIRK16-WEAK-MEAN-DEPENDENT.md#no-missing-label-among-the-first-three-live-rows),
the [fourth-live proof](SDIRK16-WEAK-MEAN-DEPENDENT.md#no-missing-label-can-be-fourth-live),
and the both-missing-last proof. This retains the fixed head,
causal chronology and nondegenerate pooled chart; it is not an
unrestricted bound.

The [nonproportional companion](SDIRK16-WEAK-MEAN-NONPROPORTIONAL.md)
excludes the distinct sparse dependent-mean branch in which the actual
defect is not proportional modulo the forward quadratic defect vector.
It covers every live and terminal placement in that fixed-head
singleton chart. The proportional companion remains separate.
