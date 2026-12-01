# Real seven-row C(2) bank with two cubic anchors and a distinct quiet clock

This is a partial old bank, not a weighted Runge–Kutta method or a stage
bound. The seven rows are literal and lower triangular, without stage
merging or diagonal conjugation. Their clocks, in physical order, are

$$
0,\quad a=-1,\quad b=2,\quad r=1/4,\quad
z=4/5-\sqrt{2}/10,\quad v=4/5+\sqrt{2}/10,\quad 1 .
$$

All seven clocks are distinct. The first proper row pure through rooted
size seven is the last row; it has zero diagonal. It is not pure through
size eight.

Let $\Phi_T$ be the usual stage derivative vector of an unlabelled rooted
tree $T$, with leaf vector $\mathbf{1}$. Its discrepancy is
$\Phi_T-c^{|T|-1}|T|/\gamma(T)$, where the density is
$\gamma(T)=|T|\prod_{\tau\text{ child}}\gamma(\tau)$. Let $F_j$ span these
discrepancies through size $j$. Here $A\mathbf{1}=c$ and $Ac=c^2/2$, and

$$
\begin{array}{c|ccccc}
j&3&4&5&6&7\\
\hline
F_j&0&\mathbb R h&hP_1+\mathbb R f&hP_1+fP_1&hP_1+fP_2\\
\dim F_j&0&1&3&4&5
\end{array}
$$

where $P_d$ denotes coefficient polynomials of degree at most $d$
evaluated on physical clocks. The cubic discrepancy $h=Ac^2-c^3/3$
is live precisely on the two anchors, and $f$ is $Ah$ with its two
anchor components removed. It is live precisely on $r,z,v$. The replay
computes all 85 ordinary stage profiles through size seven and checks
the displayed spaces by exact rank on the original rows.

## Coefficients

Write $Jp(u)=\int_0^u p(t)\,dt$ and put
$C_3=t(t-r)(t-z)$, $C_4=C_3(t-v)$ and $C_5=C_4(t-1)$.
Here $\int_0^1 C_4=\int_0^1 tC_4=0$. The degree-four cardinal
quadrature $w$ on $(0,r,z,v,1)$ is therefore degree-five exact and
its weight $w_1$ at clock $1$ is zero. Its weights at $r,z,v$ are
nonzero. Set $q_r=1$, $q_0=q_1=0$ and take
$w_u q_u(C_4/t)'(u)$ constant at $r,z,v$. This gives
$\sum_u w_u q_u=\sum_u w_u u q_u=0$.

Put $P_2=t(t-r)$. Let $\mathcal L_u$ be a functional on the two
anchor evaluations, affine in $u$. Its coefficient on $p(a)$ at $r$
is $-r^3/(6P_2(a))$ and its coefficient on $p(b)$ at $r$ is zero.
Choose slope one for its first coefficient and set its second slope
to enforce

$$
\mathcal L'(C_3)=\frac{JC_3(z)/q_z-JC_3(r)}{z-r}.
$$

This slope on $C_3$ is genuinely nonzero. Set $h_a=a^3/6$ and
let $h_b$ be $-h_a$ divided by the second coefficient's slope,
so that $\mathcal L_u(h)=f_r$ is constant. The first anchor row is
$(a/2,a/2)$; the second uses the cardinal rule on $(0,a,b)$ for
$Jp(b)+h_b[t^2]p$ through degree two.

The three marked rows have actual taps $q_u\mathcal L_u$ into
the anchors. Their other taps are the values of
$Jp(u)-q_u\mathcal L_u(p)$ on the corresponding off-anchor cardinal
basis. At $v$, add $q_vB[t^3]p$, where
$B=\mathcal L_r(C_3)-JC_3(r)$. The row at clock $1$ has coefficients
$w$ on the off-anchor clocks and zero on both anchors. The replay checks
the scalar primitives and the marked actions as well as the whole
rooted census. The strict next-size witness, at the row of clock $1$, is

$$
(Ac^6)_1-\frac17=\frac{19}{84000}\ne0 .
$$

It corresponds to the size-eight tree whose only child is the corolla
with six leaves.

## Replay

The replay uses Python 3 and SymPy, with no repository imports and no
floating arithmetic. From this directory:

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
