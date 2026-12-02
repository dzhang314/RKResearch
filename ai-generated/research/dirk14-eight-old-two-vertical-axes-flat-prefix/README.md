# Two true vertical quadratic axes on six literal reverse rows

This is an exact rational **local reverse prefix**, not a complete
scalar rule or an ordinary order-fourteen tableau.
It tests the three physically different timings in which both
proper pairs have returned before the first exterior proper
clock. The actual numerical groups are $q=1$ and $r=2$;
the first exterior is $u=3$. Every physical weight is live.
Both weight pools at the two pairs cancel, and each group
carries genuinely nonzero opposite entries of the raw
quadratic defect $H=D_2$. Heights within either group are
flat in the normalized variables, but the original rows
use different physical coefficients.

For the flat first proper row at 1 use $(1/2,1/2)$
on origin and its own clock; its normalized height is
$h_q=1/6$. At 2 use $(1/4,3/2,1/4)$
on $0,1,2$; its actual height is $h_r=-1/6$.
Each returning row uses the same *pooled scalar* law at
its own label, splitting each available repeated donor tap
over its actual chronological copies. In particular its
self coefficient is not simply set to zero. Insert the
rows in each of these physical orders:
\[
\begin{gathered}
 0,q_a,q_b,r_a,r_b,u,\quad
 0,q_a,r_a,q_b,r_b,u,\quad
 0,q_a,r_a,r_b,q_b,u .
\end{gathered}
\]
At $u=3$ use the true precision-three cardinal row with
coefficients $(3,9,9,3)/8$ on the four numerical labels.
Here the two proper earlier weighted height contributions
cancel, so the actual $h$ read is zero.
The true new $g=\widehat A(Xh)$ is $-3/16$ and the
quartic defect at $u$ is $9/10$, giving their ratio
$\lambda=-24/5$.

The direct arithmetic starts with the actual signed
physical reverse $M=\operatorname{diag}(w)\widehat A
\operatorname{diag}(w)^{-1}$ and derives $D_j$ from it.
It checks $D_0=D_1=0$, both nonzero vertical components
of $H=D_2$, $D_3,MH\in HP_1$ with their true different
group values, $G=M(XH)$, and $D_4\in HP_1+\mathbb RG$
with the above $\lambda$. It also checks the local
$D_5,MG\in HP_1+GP_1$ form. Those statements concern
these actual available rows only; they do not assert
the later moment rank, weighted scalar quadrature,
or the original rooted order conditions beyond this
prefix. Both pair copies remain physically present.

## Replay

Python/SymPy:

```sh
sha256sum -c SHA256SUMS
python3 -B replay.py | diff -u expected.txt -
```
