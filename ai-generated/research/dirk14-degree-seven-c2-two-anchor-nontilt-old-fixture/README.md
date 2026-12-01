# Non-tilted two-correction twelve-old bank for a proper-overlap DIRK14 fold

This is a positive **old-side** fixture for a distinct 12-old/8-new
real degree-seven fold. It is not a 20-stage tableau, an order
claim, or an upper bound. Only the original twelve lower-triangular
old rows are constructed; the prospective new weights and eight
new rows are not asserted.

Take the exact first eight physical rows of the
[rank-loss bank](../dirk14-degree-seven-c2-two-anchor-twelve-old-rank-loss/README.md).
They contain the nonzero cubic anchors at $-1,2$ and the actual
dirty/pure pair at clock $1$, with distinct stage profiles.
Replace rows 9 through 12 as described below. The new ninth is
genuinely dirty; the last three are pure through rooted size
seven. The five literal pure sites are still rows $1,8,10,11,12$.
All twelve rows are distinct physically; the only numerical
clock repeat is the inherited pair. The square $P_7+F_6$
decoder has rank twelve.

Write $h=Ac^2-c^3/3$ and $q$ for the marked normalization
of $Ah$ with the two anchor components removed. The spaces
remain $F_6=hP_1+qP_1$ and $F_7=hP_1+qP_2$ of ranks four
and five. On all physical rows the old high rate satisfies

$$
A(c^2q)-\mu\rho_6\in hP_1+qP_3,\qquad
\rho_6=Ac^6-c^7/7 .
$$

The genuine two-copy corrections on every actual pure row are
now **non-tilted**:

$$
\rho_{6,i}=\lambda\Lambda(X_i),\qquad
\rho_{7,i}=\eta L_7(X_i)+\sigma\Lambda(X_i),\qquad X_i=1-c_i .
$$

Here $\rho_7=Ac^7-c^8/8$,
$\Lambda=X(X-1)P_6^{(1,1)}(2X-1)$, and
$L_7=(1-X)P_6^{(1,0)}(2X-1)$.
The coefficients $\lambda,\eta,\sigma$ come from the actual old
rows, with $\lambda\ne0$. This meets the necessary non-tilted
old-contact form from a
[single proper overlap](../dirk14-degree-seven-c2-two-anchor-proper-overlap-cap/README.md).
It is not the previously excluded $X\rho_6=\lambda\Lambda$ shape.

## A genuine rational control in the old marked chronology

Retain the original low action of the first eight rows, with

$$
P=t(t^3-\tfrac{12}7t^2+\tfrac67t-\tfrac4{35}),\qquad
C=\frac{t(t-1)(7t-4)(11t^2-12t+2)}{77}.
$$

$C$ is the scalar off-anchor hull and $q=P(c)$ on its
four dirty proper nodes. The two actual scalar mark
multipliers give $JP-PD=(11/5)C$ with $D=-2(t-1)$
and $J(tP)-PU$ divisible by $C$, where
$U=-(t-1)(31t-4)/12$. The fifth hull multiplier is
$M=5(t-1)(55t-52)/132$.

The ninth clock $d$ and its genuine mark $m=q_d$ obey the
centered marked quadratic of the predecessor.
One rational branch is

$$
d=\frac{4+u+3/u}{8},\qquad
m=\frac{(u-3)^2(u+1)(u+3)^3(u^2+7)}{17920u^4(11u-15)} .
$$

The symbolic replay directly substitutes into the
undivided physical centered equation

$$
C(d)\big(J(tP)(d)-JP(d)-m(U(d)-D(d))\big)
 +(d-1)(m-P(d))(JC(d)+mM(d))=0 .
$$

For the seven literal low equations of row 9, its two
anchor taps are already fixed by $Ah,A(ch)$.
Solve the six scalar equations through degree five and the
true uncentered $Aq$ on the seven actual off-anchor sources
(including the separate endpoint copies and self).
Since $C$ kills the previous numerical sites, its probe
gives the true self. The displayed quadratic then proves
the remaining original $A(cq)$; it is not an additional
approximate fit.

Let $\chi$ be the cofactor functional on the five live
marked numerical nodes, killing $qP_3$ as in the
rank-loss bank. The replay gives

$$
\chi(\rho_6)=\frac{5u(11u-35)}{6(u^2+7)},\qquad
\chi(A(c^2q))=\frac{28u}{3(u^2+7)},\qquad
\mu=\frac{56}{5(11u-35)} .
$$

To get the first formula without applying any surrogate
old row, use the true $tC$ probe for $\rho_6$. The lower
scalar and anchor terms give a $qP_2$ contribution, killed
by $\chi$. The only off-hull tap is the ninth self with
coefficient $(JC(d)+mM(d))/C(d)$. For the second formula,
use the genuine centered $c(c-1)q$ read and the true
$A(cq)$ action. The lower terms again give $qP_2$.
Over the first four proper sites use the exact remainders
of $J(tC)/P$ and $J(t(t-1)P)/P$ modulo $C/t$; the
four-site cofactor eliminates their evaluations by
the elementary partial fraction identity at $d$.
This is verified symbolically in the replay.

At a first post-ninth pure clock $p$, the original
scalar $C$ and centered $(c-1)q$ equations fix the
two taps at $d,p$ (all other scalar sources kill $C$,
and the old split at $1$ is killed by centering).
The exact expression for $A(c^2q)-\mu\rho_6$ has
squared numerator factor
$(14p^2-2pu-14p+u+3)^2$ and no other admissible root.
Use the regular rational control

$$
u=\frac{-14p^2+14p-3}{1-2p}.
$$

All singular factors and the actual physical hard solve
are guarded on the chosen box, so this genuinely pays
the rate at its first pure row.

## Two actual old contacts and a final physical row

The sixth and seventh correction values at $p$ determine
$\lambda,\sigma$ exactly (with $\Lambda(1-p)\ne0$).
The old endpoint coefficient is the original
$\eta=\rho_7|_{c=1}=-J(t^2C)(1)$, because the
endpoint quiet's degree-six primitive is exact.
The other endpoint has both corrections zero.
At a prospective second pure clock $y$, its new $p$
donor provides one genuine additional tap.
Solve the three original equations (scalar $C$,
centered $(c-1)q$, and the true high rate) for actual
taps at $d,p,y$. On a donor $z$ use the coefficient
column

$$
\begin{pmatrix}
C(z)\\ (z-1)\delta_z\\ z((1-\mu)C(z)+(z-1)\delta_z)
\end{pmatrix},
\qquad
\delta_d=m-P(d),\quad \delta_p=-P(p),\quad \delta_y=-P(y).
$$

The right sides are $JC(y)$, $JP(y)-J(tP)(y)$,
and $(1-\mu)J(tC)(y)-J(t(t-1)P)(y)$.
The original $tC,t^2C$ probes give the two separate
correction values. Subtract their required non-tilted
forms to obtain two rational equations in $p,y$.
The exact outward preconditioned fixed-point map
contracts their common rectangle in both dimensions
and sends it strictly into itself. The centre values
begin $p=0.78802013458\ldots$, $y=0.61809052372\ldots$;
they are not used as exact zeros. The actual dirty
clock satisfies $0.969<d<0.972$, and both original
matrices and all needed ratios have strict guards.

At the last pure row there are now four special
taps at $d,p,y$ and self. Add the sixth correction
target using the original $tC$ probe. Border that
four-equation system by the seventh correction
target using $t^2C$. With the actual pivot live,
its determinant is zero exactly at the required
seventh correction. The replay proves an outward
opposite-sign bracket for $c_{12}$ in $(19/50,39/100)$
and refines it through 58 steps, checking the actual
pivot throughout the final root enclosure. The
full ten-equation physical solve is live; it uses
the actual preceding pure donor as a nonzero tap.
The first two pure solves and final feature inverse
are checked on the original physical coordinates.

The inherited eight rows have their original exact
85-profile census. The new rows are certified through
size seven by the literal action equations: pure rows
kill $F_6$ and integrate the six scalar primitive
monomials. The ninth is paid by the original scalar and
both marked actions, including its independent anchor
taps. A rooted induction gives $F_4=\mathbb Rh$,
$F_5=hP_1+\mathbb Rq$, $F_6=hP_1+qP_1$ and
$F_7=hP_1+qP_2$: the only product of two marked child
defects through rooted size seven is $h^2\in hP_1$.
Clock and unary pads and the live marks give equality
of the spans. The five-site cofactor and the three
literal pure high-rate checks then prove the full
vector rank-loss relation. None of these equalities
is tested by floating tolerance.

## Replay

Use Python 3, SymPy and python-flint, and the exact
parent rank-loss fixture at `0dd33627`. The construction
script pins its original replay digest. The arithmetic
uses exact symbolic identities and rigorous outward
bounds for all root and matrix guards.

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
