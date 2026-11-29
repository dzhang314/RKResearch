# No invariant two-dimensional first linear reverse room with five clocks

Over a characteristic-zero field let $M$ be strictly lower triangular in the processing chronology, $y=M1$, $u=My-y^2/2$. The first row is the origin, and the second has clock $a\ne0$, so $u_*=-a^2/2\ne0$ there. Suppose
$$
 W_2=\langle u,yu,Mu\rangle,\quad \dim W_2=2,\quad
 yW_2\subset W_2,\quad W_3=W_2+MW_2,\quad \dim W_3\le3,
$$
and $My^2-y^3/3\in W_2$, $My^3-y^4/4\in W_3$. If $W_2$ is supported on a **single** clock, the entire physical clock set is contained in $\{0,a,3a/2\}$. If it is supported at two different clocks the [two-mark theorem](../erk10-invariant-two-clock-linear-cap/README.md) gives at most four clocks. These exhaust clock-invariant $W_2$: spectral projections for the diagonal $y$ split the room into nonzero local subspaces on its supported labels, of total dimension two. Thus five clock values forbid the purported invariance, without any reverse nonlinear square. This applies beyond a two-zero-weight topology.

## Two independent input states at the same mark

In the one-mark case $v=Mu$ is independent of $u$ and $W_2=\langle u,v\rangle$, both zero off the label $a$. $v_*=0$ at the first marked site. Before the first nonzero $v$ site, every $a$-row has $u=u_*$, every other row has $y=u=0$. Inductively $v_i=0$ forces the sum of incoming coefficients from previously marked rows to be zero; all other previous $y$-reads vanish, so $u_i=-y_i^2/2$. This enforces the asserted dichotomy, including any row at a repeated zero clock. At the first $v_i\ne0$, necessarily $y_i=a$. If $s$ is its aggregate incoming coefficient from the previous $a$-rows, then
$$
                  v_i=u_*s,\qquad u_i=u_*+as\ne u_*.
$$
Choose $S_1,S_2$ as the two linear combinations of $u,v$ with readings $(1,0)$ and $(0,1)$ at the first $a$ and first nonzero $v$ positions respectively (rows of the evaluation matrix in this order). At *later* $a$-sites neither normalized reading is assumed to be zero or one.

Since $W_3=W_2+K Mv$, choose $\gamma$ with
$M(y^3-\gamma v)-y^4/4\in W_2$. For each actual site take the four input coordinates $K=(y,y^2,u,y^3-\gamma v)$ and output coordinates $J=MK$, with $K_i,J_i$ denoting row readings. At a zero-amplitude site of clock $x$ the corresponding synthetic states are
$$
 K(x,0)=(x,x^2,0,x^3),\qquad J(x,0)=(x^2/2,x^3/3,0,x^4/4).
$$
At $a$, each of the two input/output states is an affine function of the two amplitudes $(S_1,S_2)$. This follows from exactly the displayed linear inputs and output errors (including $Mu=v$). In particular, writing $K_1,K_2$ for the first two distinguished states, rather than physical stage numbers, every marked reading satisfies
$$
 K_i=(S_1)_iK_1+(S_2)_iK_2+(1-S_1-S_2)_iK(a,0),
$$
and identically for $J$ and its two distinguished rows. Both distinguished outputs belong to the span of the first two distinguished inputs by strictness and the initial scan.

Beyond those two states consider the earliest new nonzero unmarked clock $c$, or any $a$-row with $(S_1+S_2)_i\ne1$, whichever comes first. If neither occurs the clock bound is immediate. In the second case subtract its indicated linear combination of the two earlier distinguished readings and divide only by $1-S_1-S_2\ne0$, with synthetic $c=a$. In either case strictness and the earlier input span give $J(c,0)\in\langle K_1,K_2\rangle$. Those two vectors have the **same** first two entries $(a,a^2)$, hence $c^3/3=ac^2/2$. Because $c\ne0$, necessarily $c=3a/2\ne a$. This also rules out an unnormalized amplitude sum as the first such event. In their first three coordinates $K_1,K_2,K(c,0)$ now have rank three: their determinant is $-(u_i-u_*)ac(c-a)\ne0$ by the preceding actual nonzero read. No $a-b$ divided difference or independence of two different marked clocks is being invoked.

## Global locking, including later nonnormalized amplitudes

The unique linear functional with fourth coefficient 1 which kills those three input states gives on every row
$$
 f=D(y)-D(a)(S_1+S_2),\qquad
 Mf=(JD)(y)-(JD)(a)(S_1+S_2)
$$
for a monic cubic $D$ with $D(0)=0$. Indeed the functional applied to the inputs has polynomial part $D$ and its remaining part lies in $W_2$, whose two coefficients are fixed by its two zero pivot readings. Its output has formal part $JD$ and remaining part again in $W_2$, fixed by the zero actual outputs at these same sites. Their vanishing follows from strictness and the previous initial scan. At the third input/output states it gives $D(c)=(JD)(c)=0$, the output vanishing by its preceding-input span. Thus $D=X(X-c)(X-c/2)$, $JD=X^2(X-c)^2/4$. If $f$ had an earliest nonzero entry, $Mf$ there would be zero. Off $a$ this forces $y=0$ or $c$, so $D(y)=0$. At $a$, $JD(a)\ne0$ forces $S_1+S_2=1$. In both cases $f=0$ at that site, contradiction. The output identity now restricts every unmarked actual clock to $0,c$. This is a linear state theorem, not a conjugacy of a full tableau. The [portable scalar receipt](../../lean/RKCert/ReviewedNative/ERK10ConfluentLinearCap.lean) checks the new cleared pivot minors; the two cubic identities have their [prior ring receipt](../../lean/RKCert/ReviewedNative/ERK10InvariantTwoClockLinearCap.lean).

## Unconditional rank cuts for two or more zero weights

For an actual fourteen-stage order-ten candidate let $z$ be its number of zero weights, $B=\operatorname{diag}(b)$, $I$ its live set. If all $V_3=\operatorname{Ann}(E_5)$ rows vanish on the ghosts, every ghost indicator belongs to $E_5$. Each internal one is pure by the true origin anchor and its five vanishing clock moments. A ghost origin's numerical indicator instead yields a pure $e_1-\Lambda(c)$ with terminal value 1 by the [Legendre argument](../ERK10-ZERO-WEIGHT-INJECTIVE-F4.md#2-exactly-one-zero-weight-the-terminal-marker-argument). Any independently projected terminal-zero old $F_5$ vectors are independent of these $z$ directions: evaluate at 14 first to remove the origin coefficient, if present, then on the live set. Thus the dimension of the terminal-zero part of $F_5|_I$ is at most $5-z$. In particular it contains $F_4|_I$ and $C(F_4|_I)$, the latter by old terminal point exactness through four.

We claim **unconditionally** for $z\ge2$
$$
             \operatorname{rank}(BF_4)\le2,\qquad
             \operatorname{rank}(BF_3)\le1 .
$$
If the first rank were three then $BF_4=V_3$ by order and equality rank, so $V_3$ would be entirely live. At $z\ge3$ the preceding dimension already contradicts rank three. At $z=2$ the terminal-zero dimension is exactly three, forcing $F_4|_I$ clock-invariant. But this equals $W_3=B_I^{-1}(V_3|_I)$, which cannot be invariant by the [true live linear Hermite gate](../ERK10-SINGLE-INVISIBLE-GHOST.md#2-the-true-linear-reverse-rooms-with-the-square-exposed). Its hypotheses in this application follow because $V_3$ is fully live and the reverse powers and unary contexts are paid as below. This argument includes the two-ghost origin placement and does not require $Bd=0$.

If the second rank were two then $BF_3=V_2$ (order and equality rank), so $V_2$, but **not necessarily $V_3$**, would be entirely live. On the genuine live reverse $M=B_I^{-1}A_{II}^{\mathsf T}B_I$, put $W_j=B_I^{-1}(V_j|_I)$. Now $W_2=F_3|_I$ is two-dimensional. $C(F_3|_I)\subset F_4|_I$, which is already spanned by that same plane by the first bound. Thus $W_2$ is invariant. There is no lost ghost-coordinate term in $W_2=W_1+yW_1+MW_1$ and **$W_3=W_2+yW_2+MW_2$**, since the *source rows* of $V_1,V_2$ have zero ghost entries. The restricted $W_3$ may have dimension smaller than three, which is allowed by both clock caps. The primitive identities also hold: on the live coordinates the old $bY^jA-bY^{j+1}/(j+1)$ is literally $B_I[My^j-y^{j+1}/(j+1)]$, because the inputs $bY^j$ vanish on the ghost coordinates; this row belongs to $V_j$ for $j=1,2,3$. Its membership and projection require **no** zero ghost output components at $j=3$. We have $y=M1$, and the first two live reverse stages are 14,13 with $y_{13}\ne0$. Ordinary scalar moments through degree nine require at least five live clocks by the nonsingular rational five-by-five Gram matrix. The confluent or distinct clock cap contradicts this. These necessary rank conditions cover both visible and invisible original defects.

## Further spectral restriction in the fully live dual case

Suppose additionally $V_3$ itself has no ghost entries, so $\dim W_j=j$ and the actual $W_3$ is not clock-invariant. In this case **$W_3$ contains at most one clock eigenline** (a line supported at one numerical clock), and if such a line exists it is precisely $Ku=W_1$.

Indeed if $u$ uses at least two labels then $W_2=u\mathcal P_1$. With two it would be invariant, excluded above; with exactly three, $W_3=u\mathcal P_2$ would be invariant. Hence there are at least four, $W_3=u\mathcal P_2$, and no nonzero quadratic multiplier can give just one supported label. If $u$ is on one label, write $v=Mu$. The plane $W_2=\langle u,v\rangle$ is non-invariant, so $W_3=\langle u,v,yv\rangle$. Modulo the eigenline $Ku$, the image of $v$ has at least three distinct nonzero spectral components: if it had at most two then $\langle u,v,yv\rangle$ would be clock-invariant. Therefore any nonzero affine multiplier of that image has at least two supported components, precluding any further clock eigenline. The same argument, with constant multiplier on $v$ or affine multiplier on a multiclock $u$, shows **every member of $W_2$ supported on at most two labels** is either zero or proportional to $u$ on its sole label. A two-dimensional clock-invariant subspace of $W_3$ is consequently impossible.

In particular if $z\ge3$ and $V_3$ is fully live then $\operatorname{rank}(BF_4)\le1$: if the rank were two, the terminal-zero $F_5|_I$ bound $5-z\le2$ above would make $F_4|_I$ a clock-invariant plane in $W_3$. If $BF_3\ne0$ as well, its restriction is one of these grade-four projected directions. Since $C(F_3|_I)\subset F_4|_I$, the same line is an eigenline, necessarily $Ku$ with a **single** leading reverse clock, and $F_3|_I=F_4|_I=Ku$. This is a genuine condition on individual live stage profiles, not a statement that all possible three-ghost tableaux have been excluded.
