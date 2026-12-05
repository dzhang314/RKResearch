# Sharp unrestricted linear near-order-six rate at six stages

For a real six-stage explicit Runge–Kutta tableau define
$$
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le6}
    |t!\,\mathbf b^{\mathsf T}\!\boldsymbol\Phi_t(A)-1|.
 \tag{1}
$$

**Theorem.** There is an absolute constant $K>0$ such that every such tableau satisfies
$$
                            \boxed{\delta M\ge K.}          \tag{2}
$$
No lower-order conditions need be exact, and no simplifying assumptions, abscissa hypotheses, or sign constraints are imposed.

Consequently the optimal unrestricted residual-decay exponent is exactly one. The [existing rational family](../erk-near-order-six-exact-five) has all seventeen lower-order conditions exact and $\delta=t$, $M=5/t+O(1)$. Thus the minimum residual under a coefficient cap $M\le R$ is $\Theta(R^{-1})$ as $R\to\infty$, both for the unrestricted class and for the class requiring exact order five.

This strengthens the previous [three-halves obstruction](../erk-near-order-six-three-halves) and the [exact-order-five result](../erk-near-order-six-exact-five-linear). Two observations make the stronger bound possible:

1. In the large second-clock regime, two products of elementary-weight evaluations give the same quantity by triangularity. Their target values force the last clock to equal one within $O(\delta)$, not merely the earlier $O(\delta/|c_2|)$ estimate.
2. In the small second-clock regime, masks applied to the original weight row and an effective weight row give a smooth ratio between their coefficients at the three intermediate clocks. This ratio controls cancellations even if those clocks approach one another arbitrarily closely.

## 1. Leading-five identities and two previous conditional lemmas

Use the [general leading-five reduction](../erk-near-order-general-p-minus-three) and [six-stage quadratic proof](../erk-near-order-six-quadratic), with notation
$$
\begin{gathered}
 \mathbf c\coloneqq A\mathbf1,\quad C\coloneqq\operatorname{diag}(\mathbf c),\quad
 \mathbf d\coloneqq A\mathbf c,\quad \mathbf e\coloneqq A\mathbf d,\quad
 (u,v,k,w,x)\coloneqq(c_2,c_3,c_4,c_5,c_6),\\
 \boldsymbol\beta^{\mathsf T}\coloneqq720\,\mathbf b^{\mathsf T}\!A,\quad
 B\coloneqq\beta_5a_{54},\quad z\coloneqq a_{43},\quad
 D\coloneqq d_3=a_{32}u,\quad E\coloneqq d_4=a_{42}u+zv,\\
 \chi\coloneqq\boldsymbol\beta^{\mathsf T}\!A^2\mathbf d=BzD,\quad
 \mu\coloneqq\boldsymbol\beta^{\mathsf T}\!A\mathbf d,\quad
 T\coloneqq\boldsymbol\beta^{\mathsf T}\!CA\mathbf d .
\end{gathered}
\tag{3}
$$
The effective row $\boldsymbol\beta$ vanishes at stage six. Along any sequence with $\delta\to0$, we have $\chi\to1,\ \mu\to6,\ T\to4$ with errors $O(\delta)$. The nonzero chain forces $u,B,z,D,\beta_5$ to be nonzero eventually.

Define
$$
 a\coloneqq\frac{\boldsymbol\beta^{\mathsf T}\!A^2\mathbf c^{\odot2}-u\mu}{\chi},
 \quad \mathbf P\coloneqq\mathbf c^{\odot2}-u\mathbf c-a\mathbf d,
 \quad U\coloneqq\boldsymbol\beta^{\mathsf T}\!A\mathbf P/6.
 \tag{4}
$$
Powers of vectors are entrywise. We have $a=2-6u+O(\delta(1+|u|))$, $U=u+O(\delta(1+|u|))$, and the first three coordinates of $\mathbf P$ are zero. The support identities are
$$
\begin{gathered}
 v(v-u)=aD,\qquad B[k(k-u)-aE]=6U,\\
 Bk(k-u)(k-v)=6-12(u+v)+30uv+O(\delta(1+|u|)(1+|v|)),\\
 BE(k-v)=3-6v+O(\delta(1+|v|)),\\
 T=\mu w+(k-w)\beta_4\chi/B.
\end{gathered}
\tag{5}
$$
The last three lines are the evaluations of $\boldsymbol\beta^{\mathsf T}\!A$ on the polynomial $\mathbf c^{\odot3}-(u+v)\mathbf c^{\odot2}+uv\mathbf c$ and on $(C-vI)\mathbf d$, and the evaluation of $\boldsymbol\beta^{\mathsf T}$ on $CA\mathbf d$.

The earlier conditional lemmas state:
* If $\delta\to0$, $\delta/|u|\to0$, and $\tau\coloneqq\delta(1+|u|)/|u|$, then $k,w,x=1+O(\tau)$ and $B=O(M\tau^2)$.
* No sequence satisfying these hypotheses can also have $M|uB|/(1+|u|)\to0$.

Suppose toward contradiction that $\delta M\to0$. We can assume $M\to\infty$: otherwise bounded coefficients and continuity would produce a forbidden exact order-six tableau with six stages. All constants below refer to this hypothetical sequence; we allow arbitrary signed and unbounded abscissae until the estimates establish their limits.

## 2. Exclude the large-second-clock regime

We first prove $u=O(\delta)$. Suppose instead that there is a subsequence with $\delta/|u|\to0$. By the preceding conditional lemmas,
$$
 k,w,x=1+O(\tau),\qquad B=O(M\tau^2).
$$
We must have $u\to0$, since otherwise along a subsequence bounded away from zero,
$$
 \frac{M|uB|}{1+|u|}=O\!\left((M\delta)^2\frac{1+|u|}{|u|}\right)\to0,
$$
contradicting the second lemma. In particular $\tau\sim\delta/|u|$.

### 2.1. Force the final clock to be within $O(\delta)$ of one

Let
$$
 \boldsymbol\ell^{\mathsf T}\coloneqq\mathbf b^{\mathsf T}\!A,qquad
 \boldsymbol m^{\mathsf T}\coloneqq\mathbf b^{\mathsf T}\!CA,
 \qquad f(t)\coloneqq t(t-u)(t-v),
 \qquad\mathbf h\coloneqq A(\mathbf c^{\odot2}-u\mathbf c).
 \tag{6}
$$
The vector $f(\mathbf c)$ vanishes on stages one to three, and so does $\mathbf h$, by triangularity. Also $\ell_6=m_6=0$ and $m_5=x\ell_5$. Define the four observed moments
$$
 \begin{aligned}
 P_o&\coloneqq\mathbf b^{\mathsf T}\!A^2 f(\mathbf c),&
 Q_5&\coloneqq\mathbf b^{\mathsf T}\!(C-kI)(C-xI)f(\mathbf c),\\
 J_5&\coloneqq\boldsymbol\ell^{\mathsf T}(C-kI)f(\mathbf c),&
 L_o&\coloneqq(\boldsymbol m^{\mathsf T}-x\boldsymbol\ell^{\mathsf T})f(\mathbf c).
 \end{aligned}
 \tag{7}
$$
These are scalar evaluations on actual weight vectors and their linear combinations, using only conditions of order at most six.

The two products $P_oQ_5$ and $J_5L_o$ coincide exactly:
$$
 \begin{gathered}
 P_o=\ell_5 a_{54}f(k),\quad Q_5=b_5 f(w)(w-k)(w-x),\quad
 J_5=\ell_5 f(w)(w-k),\quad L_o=b_5a_{54}(w-x)f(k),\\
                         P_o Q_5=J_5L_o .
 \end{gathered}
 \tag{8}
$$
These equalities are valid even for repeated clocks.

To understand (8), replace each observed moment by its target:
$$
 \begin{aligned}
 P&\coloneqq(1-2u-2v+5uv)/120,\\
 Q&\coloneqq\int_0^1 f(t)(t-k)(t-x)\,dt,\\
 J&\coloneqq\int_0^1 f(t)(t-k)(1-t)\,dt,\\
 L&\coloneqq\frac1{24}-\frac{u+v}{15}+\frac{uv}{8}
             -x\left(\frac1{20}-\frac{u+v}{12}+\frac{uv}{6}\right).
 \end{aligned}
 \tag{9}
$$
Each difference between an observed moment and its target is $O(\delta(1+|v|))$, because $u\to0,\ k,x\to1$ and the relevant polynomials are affine in $v$. The polynomial $JL-PQ$ is divisible by $x-1$: at $x=1$, $Q=-J$ and $L=-P$. Its coefficient after division is continuous, and at $u=0$ it equals
$$
                  \frac{10kv^2-10kv+3k-v}{7200}.
 \tag{10}
$$
In particular on a subsequence with $v\to0$, this coefficient tends to $1/2400$. By (8) and the errors in (9), $x-1=O(\delta)$ on such a subsequence.

To obtain the same estimate when $|v|$ stays bounded away from zero, including unbounded $v$, use a second product identity. Set
$$
 \begin{aligned}
 K_o&\coloneqq\boldsymbol\ell^{\mathsf T}(C-wI)\mathbf h,&
 Q_4&\coloneqq\mathbf b^{\mathsf T}\!(C-wI)(C-xI)f(\mathbf c),\\
 J_4&\coloneqq\boldsymbol\ell^{\mathsf T}(C-wI)f(\mathbf c),&
 H_o&\coloneqq\mathbf b^{\mathsf T}\!(C-wI)(C-xI)\mathbf h.
 \end{aligned}
 \tag{11}
$$
By the same triangular support, these are
$$
 \begin{gathered}
 K_o=(k-w)\ell_4 h_4,\quad Q_4=b_4 f(k)(k-w)(k-x),\quad
 J_4=\ell_4 f(k)(k-w),\quad H_o=b_4 h_4(k-w)(k-x),\\
                         K_o Q_4=J_4 H_o .
 \end{gathered}
 \tag{12}
$$
The corresponding target values are
$$
 \begin{aligned}
 K&\coloneqq\frac1{90}-\frac u{40}-w\left(\frac1{60}-\frac u{24}\right),\\
 Q&\coloneqq\int_0^1 f(t)(t-w)(t-x)\,dt,\quad
 J\coloneqq\int_0^1 f(t)(t-w)(1-t)\,dt,\\
 H&\coloneqq\frac1{18}-\frac u{10}
       -(w+x)\left(\frac1{15}-\frac u8\right)
       +wx\left(\frac1{12}-\frac u6\right).
 \end{aligned}
 \tag{13}
$$
Here the errors in $K,H$ are $O(\delta)$ and those in $J,Q$ are $O(\delta(1+|v|))$. The exact target polynomial difference is
$$
 JH-KQ=\frac{x-1}{21600}
 \left[
   v\left(150u^2w^2-180u^2w+45u^2-120uw^2+150uw-40u
                         +30w^2-40w+12\right)
       -u(15w^2-20w+6)
 \right].
 \tag{14}
$$
As $u\to0,\ w\to1$, the coefficient of $v$ inside the brackets tends to two, and the remaining term tends to zero. Thus if $|v|\ge\epsilon>0$, the bracket has magnitude at least $c|v|$ eventually. From (12) and the target errors, $|(x-1)v|=O(\delta(1+|v|))$, again yielding $x-1=O(\delta)$.

Every subsequence has a further subsequence where either $v\to0$ or $|v|$ stays bounded away from zero. Hence the estimate holds on the whole sequence:
$$
                           \boxed{x-1=O(\delta).}           \tag{15}
$$

### 2.2. Control the fifth clock and reach the leading-five contradiction

The third product uses $\mathbf e=A\mathbf d$ supported on stages four to six. Put $\theta=\chi/720$, so $\theta=(B/720)e_4$. By (8) and (11),
$$
 \left(\mathbf b^{\mathsf T}\!(C-wI)(C-xI)\mathbf e\right)P_o
                            =\theta Q_4.
 \tag{16}
$$
The target of the parenthesized moment is $S\coloneqq1/36-(w+x)/30+wx/24$. Its error is $O(\delta)$, while $P_o=P+O(\delta(1+|v|))$. Direct polynomial integration gives
$$
 \begin{aligned}
 &\int_0^1 f(t)(t-w)(t-x)\,dt-720PS\\
 &\quad=(w-1+x-1)\frac{-5uv+u+v}{60}
        +(w-1)(x-1)\frac{-45uv+10u+10v}{60}.
 \end{aligned}
$$
Inserting the target errors in (16) and using (15) therefore gives
$$
                 |(w-1)(5uv-u-v)|=O(\delta(1+|v|)).
 \tag{17}
$$
We now distinguish two final cases.

**If $|v|\ge\epsilon>0$**, (17) forces $w-1=O(\delta)$, even when $v$ is unbounded. Thus by (8),
$$
 Q_5=b_5 f(w)(w-k)(w-x)=o(\tau(1+|v|)).
$$
But its target divided by $1+|v|$ differs from $(1-2v)/(60(1+|v|))$ by $o(1)$: this follows by evaluating the integral at $u=0,k=x=1$ and using its linear dependence on $v$. Therefore $v\to1/2$. In particular $v$ is bounded now, and
$$
 Q_4-Q_5=(k-w)\mathbf b^{\mathsf T}\!(C-xI)f(\mathbf c)=O(\tau),
$$
since the final scalar moment is bounded by the order conditions. Thus $Q_4=O(\tau)$. In (16) the parenthesized scalar tends to $1/360\ne0$, and $f(k)\to1/2$. As $P_o=(B/720)f(k)$, we obtain $B=O(\tau)$. This contradicts the conditional exclusion $M|uB|/(1+|u|)\not\to0$, because $M|u|\tau\sim M\delta\to0$.

**If $v\to0$**, then $Q_5\to1/60$ by its target. Hence the isolated expression in (8) implies $|w-x|\ge c/(M\tau)$ for some $c>0$, since $w-k=O(\tau)$. By (15) and $M\delta\tau\to0$, we also have $|w-1|\ge c'/(M\tau)$. Now (17) yields
$$
             |5uv-u-v|=O(M\delta\tau)=o(\tau),
             \qquad v-u=O(|u|)+o(\tau).
$$
The cubic identity in (5) gives $B\to6$. From $B=O(M\tau^2)$ we obtain a positive lower bound on $M\tau^2$, so
$$
 M u^2=\frac{(M|u|\tau)^2}{M\tau^2}\to0,
 \qquad M|u(v-u)|\to0 .
$$
But (5) gives $E\to1/2$, while the chain and $v(v-u)=aD$ give
$$
 a_{42}u(v-u)=E(v-u)-\frac{\chi a}{B}\longrightarrow-1/3.
$$
The left side tends to zero in magnitude by the coefficient cap, a contradiction.

Both cases contradict the large-second-clock hypothesis. Consequently every sequence violating (2) has $|u|=O(\delta)$.

## 3. Small second clock: collapse and polynomial masks

We are left with $u=O(\delta)$ and $M\delta\to0$. Thus $M|u|\to0$, $a\to2$, $U=O(\delta)$, $D=a_{32}u\to0$, and $v\to0$ by (5). Also $k\to0$, by the head-collapse argument in the [three-halves proof](../erk-near-order-six-three-halves): if $|k|/\max(|u|,|v|)\to\infty$ on a subsequence, then (5) implies $Bk^3\to6$, $E/k^2\to1/2$, $zv(v-u)/k^3\to1/3$, so $E/(zv)\to0$ and $|zv|\le2M|u|\to0$; hence $k\to0$. If the ratio stays bounded, $k\to0$ immediately. The cubic identity now gives $|B|\to\infty$.

For clarity we recall the rest of the small-clock collapse from that proof. Let
$$
                       X\coloneqq(\boldsymbol\beta^{\mathsf T}\!A)_3.
$$
Then $X=\beta_4 z+\beta_5a_{53}$ and $XD+BE=\mu$. These give the fifth-stage identity
$$
 (v-u)\beta_5(d_5-a_{52}u)
       =a\mu+6U-Bk(k-v)-a\chi\beta_4/B.
 \tag{18}
$$
By evaluating effective masks on $\mathbf c^{\odot2}(C-vI)(C-kI)$ and $(C-vI)(C-kI)\mathbf d$, we have
$$
       \beta_5w^2(w-v)(w-k)\to24,\qquad
       \beta_5d_5(w-v)(w-k)\to12 .
 \tag{19}
$$
The second-coordinate term of the first mask is negligible: $|\beta_2u^2|=O(M^2u^2)\to0$. If $w$ stayed bounded away from zero, (19) would bound $\beta_5,\beta_5d_5$, and the last identity in (5) would bound $\chi\beta_4/B$. The left side of (18) would tend to zero while $Bk(k-v)=(6+o(1))/(k-u)$ diverges. Thus $w\to0$.

Finally, the three original moments obtained from the polynomial $t(t-v)(t-k)$ and its first and second multiples by $t$ give
$$
 b_5w(w-v)(w-k)w^j+b_6x(x-v)(x-k)x^j\to1/(4+j),
                   \qquad j=0,1,2.
$$
The only other contributor (stage two) tends to zero since $M|u|\to0$. By the positive-definite two-by-two moment matrix argument in the three-halves proof, the two shifted weights are positive and bounded (the matrix determinant tends to $1/600$). Since $w\to0$, the two last moments then give $x\to5/6$ and
$$
                          b_6\to1296/3125 .
 \tag{20}
$$
These conclusions use neither the three-halves product assumption nor exact order five, only $M\delta\to0$ and $u=O(\delta)$.

## 4. A smooth relation between the original and effective weights

The next step controls ill-conditioned cancellations in the original physical coefficient $\beta_2$. Write
$$
                           R_0\coloneqq\max(|u|,|v|,|k|,|w|)\to0 .
$$
For each $i\in\{3,4,5\}$ let $c_j,c_l$ denote the other two clocks in this set. Effective masks and original masks now imply
$$
 \begin{aligned}
 L_i&\coloneqq\beta_i c_i^2(c_i-c_j)(c_i-c_l)\to24,\\
 N_i&\coloneqq b_i c_i(c_i-c_j)(c_i-c_l)\to1/100 .
 \end{aligned}
 \tag{21}
$$
For the first evaluate $\boldsymbol\beta^{\mathsf T}$ on $C^2(C-c_jI)(C-c_lI)\mathbf1$ and subtract the second-stage contribution, which vanishes since $|\beta_2u^2|\to0$. For the second evaluate $\mathbf b^{\mathsf T}$ on $C(C-c_jI)(C-c_lI)(C-xI)\mathbf1$, subtract its negligible second-stage term and divide by $c_i-x\to-5/6$. The target limit before division is $1/5-(5/6)/4=-1/120$.

In particular $v,k,w$ are nonzero and mutually distinct eventually and their corresponding weights are nonzero. We also have
$$
                    |u/v|,\ |u/k|,\ |u/w|\to0 .
 \tag{22}
$$
Indeed $|\beta_i|=O(M^2)$, so on a subsequence with $|c_i|=O(|u|)$ the first expression in (21) would be $O(M^2u^2 R_0^2)\to0$, a contradiction.

We require more than the separate ratios $b_i/\beta_i=c_i N_i/L_i$. In fact they are values of a single uniformly smooth rational function of the clock. Set
$$
 s_1\coloneqq v+k+w,\quad s_2\coloneqq vk+vw+kw,\qquad
 g_y(t)\coloneqq t^2-(s_1-y)t+s_2-s_1y+y^2.
$$
When $y$ is one of $v,k,w$, $g_y(t)$ is the product of $t$ minus the other two clocks. Define polynomials in $y$ by
$$
 \begin{aligned}
 G_\beta(y)&\coloneqq
     \boldsymbol\beta^{\mathsf T}\!C^2g_y(C)\mathbf1-\beta_2u^2g_y(u),\\
 G_b(y)&\coloneqq
     \mathbf b^{\mathsf T}\!C(C-xI)g_y(C)\mathbf1
                                      -b_2u(u-x)g_y(u).
 \end{aligned}
 \tag{23}
$$
Then $G_\beta(c_i)=L_i$ and $G_b(c_i)=(c_i-x)N_i$. The polynomial coefficients remain bounded uniformly along the sequence: this follows from the bounded order moments, $s_1,s_2\to0$, $\beta_2u^2\to0$, and $b_2u\to0$. Moreover $G_\beta(0)\to24$ and $G_b(0)\to-1/120$. Consequently the rational function
$$
                      r(y)\coloneqq
        \frac{yG_b(y)}{(y-x)G_\beta(y)}
 \tag{24}
$$
has denominator bounded away from zero throughout $[-R_0,R_0]$ for sufficiently late terms. Its first and second derivatives are bounded there uniformly, by differentiating polynomials of bounded degree and coefficients. By construction,
$$
 r(c_i)=b_i/\beta_i\quad(i=3,4,5),\qquad
 |r(y)|\le C|y|\quad(|y|\le R_0).
 \tag{25}
$$
In particular divided differences of $r$ are uniformly bounded even if some clock differences are much smaller than the clocks themselves.

## 5. The effective second coefficient cannot grow faster than the physical cap

A last effective polynomial mask, now isolating only stage two, is
$$
 \boldsymbol\beta^{\mathsf T}\!C(C-vI)(C-kI)(C-wI)\mathbf1
        =\beta_2u(u-v)(u-k)(u-w)\longrightarrow24.
 \tag{26}
$$
Its limit follows from the effective fourth moment and the collapse of $v,k,w$. By (22),
$$
                      |u\beta_2|\,|vkw|\longrightarrow24 .
 \tag{27}
$$
We will show that the early physical terms making up $\beta_2$ are negligible relative to $\beta_2$ itself; hence it is controlled by the last physical term $720 b_6a_{62}=O(M)$.

Put $\Gamma\coloneqq(\boldsymbol\beta^{\mathsf T}\!A)_2$. From triangularity,
$$
 \Gamma=\beta_3a_{32}+\beta_4a_{42}+\beta_5a_{52},\qquad
 \Gamma u+Xv+Bk=\boldsymbol\beta^{\mathsf T}\!\mathbf d.
$$
Using $XD+BE=\mu$, (5), and the chain, we obtain the exact identity
$$
                  (v-u)(Xv+Bk)=a\mu+6U-Bk(k-v).
$$
Since $Bk(k-v)=(6+o(1))/(k-u)$ and by (22), this bounds $Xv+Bk$ by $O(1/|vk|)$. The scalar moment $\boldsymbol\beta^{\mathsf T}\!\mathbf d$ is bounded, so $\Gamma u=O(1/|vk|)$. Equation (27) then gives
$$
                             \Gamma/\beta_2=O(|w|).
 \tag{28}
$$

Use the smooth ratios (25) to combine the three early physical contributions to $\beta_2$:
$$
 \begin{aligned}
 b_3a_{32}+b_4a_{42}+b_5a_{52}
  =r(w)\Gamma+(r(v)-r(w))\beta_3a_{32}
                        +(r(k)-r(w))\beta_4a_{42}.
 \end{aligned}
 \tag{29}
$$
The first summand is $o(\beta_2)$ by (25) and (28). To study the remaining two, multiply them by $u$. Use
$$
 a_{32}u=D=\frac{v(v-u)}a,qquad
 a_{42}u=E-zv=\frac{k(k-u)-6U/B}{a}-zv.
$$
There are two correction terms, $-6U(r(k)-r(w))\beta_4/(aB)$ and $-(r(k)-r(w))\beta_4zv$. The first is $O(\delta)$ because $U=O(\delta)$, $|r(k)-r(w)|=O(|k-w|)$, and $\beta_4/B=O(1/|k-w|)$ by (5). The second is $O(1/|v|)$: by (21), (22), (5), and $z=\chi/(BD)$,
$$
                    |\beta_4zv|\le\frac{C}{|v|\,|k-w|}.
$$
Both correction terms divided by $|u\beta_2|$ vanish, using (27) and the collapse of the clocks.

It remains to control the main two terms
$$
 \frac1a\left((r(v)-r(w))\beta_3 v(v-u)
                    +(r(k)-r(w))\beta_4 k(k-u)\right).
$$
Define
$$
 Q(y)\coloneqq\frac{r(y)-r(w)}{y-w}\,G_\beta(y),
$$
with its continuous value at $y=w$. This function and its derivative are uniformly bounded on $[-R_0,R_0]$: the divided difference of $r$ has bounded derivative because $r''$ is uniformly bounded, and $G_\beta$ is a polynomial of uniformly bounded coefficients. The exact mask formula (21)–(23) gives for the main terms
$$
             \frac{Q(v)(1-u/v)-Q(k)(1-u/k)}{a(v-k)}.
 \tag{30}
$$
There is no loss when $v-k$ is small. Indeed separate the difference of $Q$ from the difference of $1-u/y$:
$$
 \frac{Q(v)-Q(k)}{v-k}(1-u/v)
                        +Q(k)\frac{u}{vk}.
$$
The first part is bounded by the uniform derivative and (22). Therefore (30) is $O(1+|u/(vk)|)$. Dividing by $|u\beta_2|$ using (27), its contribution is $O(|vkw|+|uw|)\to0$.

All the terms in (29) are thus $o(\beta_2)$ after the indicated combination. It follows from the physical definition of $\boldsymbol\beta$ that
$$
 \beta_2=720(b_3a_{32}+b_4a_{42}+b_5a_{52}+b_6a_{62})
                =o(\beta_2)+O(M),
$$
and hence $\beta_2=O(M)$. This contradicts (26): its isolated expression has magnitude at most $O(M|u|R_0^3)\to0$.

The contradiction excludes the remaining small-second-clock regime, completing the proof of (2). $\square$

## Verification and scope

The companion `verify.py` checks the triangular products (8), (12), and (16) for arbitrary symbolic tableaux, their exact target polynomial identities, the fourth-degree masks and coefficient-ratio formula, and the algebraic cancellation in (30). The two previous conditional leading-five lemmas and the small-clock preliminary collapse are source-hashed proven inputs. The proof uses signed weights throughout and establishes positivity only for the two shifted last-node weights when needed in (20). No division by a clock difference is made before proving it nonzero.

This is a written real-coefficient theorem with exact algebraic replay and independent peer review. It is not yet Lean-native. The existence of a positive lower constant in (2) and the sharp exponent are proved; the optimal leading constant remains undetermined. No ordinary exact-order stage bound or claim of practical roundoff quality follows from this coefficient-cap result.
