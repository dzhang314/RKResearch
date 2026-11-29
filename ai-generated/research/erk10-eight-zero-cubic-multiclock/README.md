# Eight zero weights, cubic rank three: the leading row must use one clock

Work in a characteristic-zero field at strict width fourteen and rooted order ten. If **eight** output weights vanish and $f_3=3$, the genuine old leading covector $h=2bYA-bY^2$ is supported on just one numerical clock. The [sparse census](../erk10-sparse-cubic-rank/README.md) supplies six actual live stages, individually point exact through grade five, one at each root of $(X-1)H(X)$, $H=XL_4$, with physical 14 at 1. All of $F_3,F_4,F_5$ are supported on the eight ghosts and
$$
                F_4=F_3+CF_3,\qquad F_5=F_3+CF_3+C^2F_3,\qquad f_5=5 .
$$
No position or numerical-clock distinctness of the eight ghosts is assumed.

Suppose $h$ is multiclock, so the [actual spectral theorem](../erk10-full-row-clock-rigidity/README.md#a-unique-possible-clock-eigenline) gives $V_3=h\mathcal P_2(c)$ with **no clock eigenvector**. Every purely live row in $V_3$ is zero since six distinct live clock nodes separate $\mathcal P_5$. Thus its restriction to the eight ghost coordinates has rank three. If $q$ counts numerical labels with at least one nonzero $h$ ghost reading, $q\ge3$. The restricted $F_5$ is exactly the annihilator of $h_G\mathcal P_2(c_G)$: this kernel has dimension $8-3=5$ and contains the entirely hidden $F_5$ by the actual full-row duality.

As $F_5$ contains clock powers through two of $F_3$, the ghost vectors in $F_3$ annihilate $h_G\mathcal P_4$. If $q\le5$, this annihilation forces every individual $h$-weighted clock pool to vanish. The same is then true of $F_5=F_3\mathcal P_2$, so $5\le8-q$. With $q\ge3$ this would give $q=3$, in which case $F_5$ is the entire local-pool-zero space, clock-invariant in the full physical space. Its actual old outgoing nodal gain contradicts $f_6=7$. Consequently $q\ge6$, and dimension now gives exactly
$$
                          F_3|_G=\operatorname{Ann}(h_G\mathcal P_4).
$$

No two nonzero ghost entries of $h$ can have the same clock. If $i,j$ did, the preceding $F_3$ contains the literal ghost vector $s$ with those two entries $1/h_i,-1/h_j$ and all others zero. The paid $h(s^2)=0$ gives $h_i+h_j=0$. For every actual $x\in F_3$, $h(sx)=0$ consequently forces $x_i=x_j$ (already from the displayed $s$). Clock equality and $F_5=F_3\mathcal P_2$ extend this equality to $E_5$. The opposition on $i,j$ is a clock eigenvector in $V_3$, forbidden. Hence the number of active ghost sites is exactly $t=q\in\{6,7,8\}$. Each of the other $8-t$ individual ghost indicators belongs to $F_3$ by the same annihilator, and can be subtracted separately even if its clock coincides with an active one.

Let $D$ be the monic product of the $t$ distinct active ghost factors. By Lagrange moments, on these active sites $F_3$ consists of $P(c_i)/(h_iD'(c_i))$, $\deg P\le t-6$, freely combined with the zero-$h$ ghost axes elsewhere. The products of two members of $F_3$ belong to $E_6$ and their single clock multiples to $E_7$, annihilated by $h$. Varying the two independently shows that $1/(h_iD'(c_i)^2)$ has zero moments through degree $2(t-6)+1$, **only** on these active ghosts since the other coordinates can be cleared. The same Lagrange numerator bound gives a polynomial $U$ of degree $\le9-t$ with
$$
                 U(c_i)=1/[h_iD'(c_i)]\ne0
                 \qquad (i\text{ active ghost}).
$$
Thus on the active ghosts the old $F_3$ is $U\mathcal P_{t-6}$, and the old $F_4$ is $U\mathcal P_{t-5}$ (both zero on the genuine live set).

Now use the original row $h\in\operatorname{Ann}(E_7)$ on $H,XH,X^2H$. These clock polynomials vanish at every nonterminal live stage, while $h_{14}=0$ by the genuine terminal flag. Thus $h_iH(c_i)$ on the active ghosts has its first **three** moments zero. Equivalently $H(c_i)/U(c_i)$ is interpolated by a polynomial $V$ of degree $\le t-4$. Because $t\ge6$ and $\deg UV\le5$,
$$
                              H=UV
$$
as an identity, not merely a pointwise table. In particular $\deg V=t-4\ge2$, and its complementary simple roots in $H$ include a nonzero root $a$ of $L_4$. The roots are true numerical live clocks by the six-point Lobatto support.

The quartic $H/(X-a)=U[V/(X-a)]$ is matched on all active ghosts by an actual old $F_4$ vector, since $\deg[V/(X-a)]=t-5$. Clear the other ghost values with their individual $F_3$ axes. The resulting grade-four input, with model $H/(X-a)$, is numerically supported just at the live stage of clock $a$ and physical 14. Its advance is zero at the former by strictness, while that physical row is point exact through degree five. This contradicts the [nonzero cardinal primitive $J[H/(X-a)](a)$, integer Bézout constant 137](../erk10-three-zero-two-clock-cubic-rank/README.md#multiclock-leading-row). The argument never divides by a difference between a live and a ghost clock, or assumes a nonzero leading-row value at any particular unscored site. This is a mathematical transfer to the previously four-version-checked scalar receipt. The singleton leading row is not excluded in this packet.
