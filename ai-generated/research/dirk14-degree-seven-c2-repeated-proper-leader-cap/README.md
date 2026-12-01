# A repeated proper f-leader cannot give a square two-anchor old decoder

Consider a real lower-triangular C(2) old bank with first row the
physical origin, followed by two nonzero cubic anchors at unequal
nonzero clocks $a,b$. In the prefix considered here the actual
$h=Ac^2-c^3/3$ is supported on these anchors. The next four physical
rows all have nonzero $f=Ah-hS(c)$, where $S$ removes the two anchor
values; then the first proper quiet row is pure through rooted size
seven. Assume the actual graded spaces
$F_6=hP_1+fP_1$ and $F_7=hP_1+fP_2$, where $F_j$ spans
ordinary stage discrepancies through size $j$. In the rank 4/5
case these identities follow whenever the bank has three live
numerically distinct off-anchor $f$ sites. At least one numerical **nonzero** clock
is repeated among the four $f$-leaders. The quiet clock may itself
repeat a leader. An origin split by itself (without a nonzero
$f$-repeat) is a separate case.

Then these rows cannot be part of a square twelve-row old decoder
whose feature rows for $P_7+F_6$ are independent. This is an old-bank
restriction, not an unrestricted width-twenty DIRK bound.

## Original action and force of a changed height

Here $P_d$ denotes coefficient polynomials through degree $d$.
The inclusions of the displayed powers in the true spaces follow by
adding actual leaf roots; no artificial tolerance is used.

Subtract the anchor columns from each input probe $p(c)$. The
true $Ah$ and $A(ch)$ fix their contribution on an $h=0$ row as
$f_y$ times a fixed functional affine in $y$, inverting only the
two live anchor heights and their clock difference. The remaining
scalar action for $\deg p\le5$ is
$Jp(y)+f_y\mathcal K(p)(y)$, with $Jp(y)=\int_0^y p(t)\,dt$.
This follows from $Ac^d-c^{d+1}/(d+1)\in F_{d+2}$ and the
two displayed spaces. Equal clock and equal $f$ for two
off-anchor rows give literally the same $P_7+F_6$ feature
row, so a repeated proper label $y$ must have differing heights.

At its later copy, let $\mathcal U$ be the distinct nonzero
leader labels so far available, including $y$. Every off-anchor
donor of either copy is in $\{0\}\cup\mathcal U$, including
any dirty origin copy. Put
$C=t\prod_{\xi\in\mathcal U}(t-\xi)$. On any polynomial of
degree at most five divisible by $C$ both copies have zero
off-anchor read. Subtracting the two genuine equations at the
same $y$ gives $\mathcal K(p)(y)=0$ and hence $Jp(y)=0$.
If $\mathcal U$ has at most two labels, take
$p=t(t-y)\prod_{\xi\in\mathcal U\setminus\{y\}}(t-\xi)^2$.
Its degree is at most four and it is divisible by $C$.
After writing $t=yv$, its primitive at $y$ is a nonzero
power factor times an integral of $v(v-1)$ times a nonzero
real square. That integral is strictly negative. This contradicts
the actual primitive condition, including when $y<0$.

Thus the later copy is the fourth leader, after three distinct
proper leaders. Now $C=C_4$ has degree four. The two probes
$C_4,tC_4$ give $JC_4(y)=J(tC_4)(y)=0$. Normalize $t=yv$;
the monic quadratic of the other two nonzero labels is
orthogonal to $1,v$ for positive weight $v(1-v)$ and therefore
is $v^2-v+1/5$. Consequently

$$
C_4(t)=t(t-y)(t^2-yt+y^2/5).
$$

## The quiet clock itself loses the feature rank

Let $x\ne0$ be the first proper quiet clock. Its actual $Ah,A(ch)$
are zero, so the two anchor taps vanish. Its unweighted physical
row must integrate through degree five on the available off-anchor
nodes. Test $(t-x)C_4(t)$; it vanishes on every one of those nodes
and also on the actual self. Its exact primitive is

$$
\int_0^x(t-x)C_4(t)\,dt=-\frac{x^3(x-y)^3}{30}.
$$

This proves $x=y$ without requiring a separated quiet site or
dividing by its diagonal. The two dirty copies and the quiet
copy now have the same numerical clock and zero $h$, but
their $f$ heights give all of their remaining feature variation.
Each $P_7+F_6$ row here is a fixed scalar row plus a scalar
multiple of a single feature direction. These **three physical
rows** have rank at most two, contradicting the required
feature independence. This obstruction does not identify their
actual rows or replace them by pooled stages.

## Replay

Independent exact Python/SymPy moment identities:
```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
