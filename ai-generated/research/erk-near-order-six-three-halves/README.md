# The universal six-stage near-order-six exponent is at most three halves

For any real six-stage explicit Runge–Kutta tableau define
$$
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le6}
       |t!\,\mathbf b^{\mathsf T}\!\boldsymbol\Phi_t(A)-1|.
$$

**Theorem.** There is an absolute constant $K>0$ such that every such tableau satisfies
$$
                           \boxed{\delta M^{3/2}\ge K.}       \tag{1}
$$
No lower-order condition need hold exactly. This strengthens the earlier [five-thirds exponent obstruction](../erk-near-order-six-five-thirds). Together with the known [exact-order-five construction](../erk-near-order-six-exact-five), the optimal unrestricted six-stage residual-decay exponent lies in $[1,3/2]$. The exponent is exactly one if order five is required exactly, by the separate [exact-five theorem](../erk-near-order-six-exact-five-linear).

The new ingredient in (1) is an identity on the fifth physical stage, which relates two different weighted moments and the single entry $a_{52}$. In the only potentially superlinear regime left by the leading-five argument, the first four clocks are small; two polynomial masks of the original and effective weights then show that this fifth-stage identity cannot hold at a faster-than-three-halves rate.

## 1. Recall the leading-five reduction and force the small-second-clock regime

We use the following previously proved [leading-five](../erk-near-order-general-p-minus-three) and [quadratic](../erk-near-order-six-quadratic) identities and conditional lemmas, restated here for six stages.

Put
$$
\begin{gathered}
 \mathbf c\coloneqq A\mathbf1,\quad C\coloneqq\operatorname{diag}(\mathbf c),\quad
 \mathbf d\coloneqq A\mathbf c,\quad
 (u,v,k,w,x)\coloneqq(c_2,c_3,c_4,c_5,c_6),\\
 \boldsymbol\beta^{\mathsf T}\coloneqq720\,\mathbf b^{\mathsf T}\!A,\qquad
 B\coloneqq\beta_5a_{54},\quad z\coloneqq a_{43},\quad
 D\coloneqq d_3=a_{32}u,\quad E\coloneqq d_4=a_{42}u+zv,\\
 \chi\coloneqq\boldsymbol\beta^{\mathsf T}\!A^2\mathbf d=BzD,\qquad
 \mu\coloneqq\boldsymbol\beta^{\mathsf T}\!A\mathbf d,\qquad
 T\coloneqq\boldsymbol\beta^{\mathsf T}\!CA\mathbf d .
\end{gathered}
$$
Here $\chi=1+O(\delta),\ \mu=6+O(\delta),\ T=4+O(\delta)$. The effective row $\boldsymbol\beta$ vanishes at stage six. All factors of the tall chain, including $B,z,D,u,\beta_5$, are eventually nonzero when $\delta\to0$. Define
$$
 a\coloneqq\frac{\boldsymbol\beta^{\mathsf T}\!A^2\mathbf c^{\odot2}-u\mu}{\chi},
 \qquad
 \mathbf P\coloneqq\mathbf c^{\odot2}-u\mathbf c-a\mathbf d,
 \qquad U\coloneqq\boldsymbol\beta^{\mathsf T}\!A\mathbf P/6 .
$$
Then $a=2-6u+O(\delta(1+|u|))$, $U=u+O(\delta(1+|u|))$, and the first three coordinates of $\mathbf P$ vanish. The exact support identities imply
$$
\begin{gathered}
 v(v-u)=aD,\qquad B[k(k-u)-aE]=6U,\tag{2}\\
 Bk(k-u)(k-v)=6-12(u+v)+30uv+O(\delta(1+|u|)(1+|v|)),\tag{3}\\
 BE(k-v)=3-6v+O(\delta(1+|v|)),\tag{4}\\
 T=\mu w+(k-w)\beta_4\chi/B.\tag{5}
\end{gathered}
$$
The last three identities come from the effective moments on $\mathbf c^{\odot3}-(u+v)\mathbf c^{\odot2}+uv\mathbf c$, $(C-vI)\mathbf d$, and $CA\mathbf d$.

The earlier conditional lemmas are:
* If $\delta\to0$, $\delta/|u|\to0$, and $\tau\coloneqq\delta(1+|u|)/|u|$, then $k,w,x=1+O(\tau)$ and $B=O(M\tau^2)$.
* No sequence satisfying those hypotheses can also have $M|uB|/(1+|u|)\to0$.

Suppose toward contradiction $\delta M^{3/2}\to0$. Then $\delta\to0$, and we may suppose $M\to\infty$, since otherwise compactness would give an impossible exact six-stage order-six tableau.

First $|u|=O(\delta)$. Indeed if there were a subsequence with $\delta/|u|\to0$, the first conditional lemma would give
$$
 \frac{M|uB|}{1+|u|}=O\!\left(M^2\delta^2\frac{1+|u|}{|u|}\right).
$$
The second lemma excludes any further subsequence on which the right side tends to zero. Hence $|u|/(1+|u|)=O(M^2\delta^2)=o(M^{-1})$, so $M|u|\to0$. Equations (2) give $D\to0$ and $v\to0$. The first conditional lemma requires $k\to1$. Equations (3)–(4) give $B\to6$, $E\to1/2$. On the other hand,
$$
 zv=\frac{\chi a}{B(v-u)}
$$
diverges in magnitude as $v-u\to0$. This contradicts $E-zv=a_{42}u\to0$, proving the small-second-clock claim. Notice that this argument is valid at exponent $3/2$, not just strictly above it.

As a result,
$$
 M|u|=o(M^{-1/2}),\quad D=o(M^{-1/2}),\quad v=o(M^{-1/4}).
$$
The last estimate follows from $v(v-u)=aD$. We also have $k=o(M^{-1/4})$. To see this, in subsequences with $|k|=O(\max(|u|,|v|))$ there is nothing more to prove. Otherwise pass to a subsequence where $|k|/\max(|u|,|v|)\to\infty$. Then (2)–(3) and the chain give
$$
 Bk^3\to6,\qquad
 \frac{E}{k^2}\to\frac12,\qquad
 \frac{zv(v-u)}{k^3}\to\frac13.
$$
The second limit uses $Uk\to0$, since $U=O(\delta)$ and $|k|\le3M$. Thus $E/(zv)\to0$; the equation $E-zv=a_{42}u$ gives $|zv|\le2M|u|$ eventually, and
$$
                          |k|^3\le12M|u(v-u)|=o(M^{-3/4}).
$$
Consequently
$$
             R\coloneqq\max(|u|,|v|,|k|)=o(M^{-1/4}).
 \tag{6}
$$

## 2. Fifth-stage support and two exact effective masks

Write $X=(\boldsymbol\beta^{\mathsf T}\!A)_3=\beta_4 z+\beta_5a_{53}$. Strict triangularity gives
$$
 XD+BE=\mu,\qquad
 \beta_5(d_5-a_{52}u)=Xv+Bk-\beta_4zv .
$$
Multiply the second equality by $v-u$ and use (2), $v(v-u)=aD$, and $zv(v-u)=\chi a/B$. This yields the new exact identity
$$
 (v-u)\beta_5(d_5-a_{52}u)
    = a\mu+6U-Bk(k-v)-a\chi\beta_4/B .
 \tag{7}
$$
No division by a difference involving the fifth or sixth clocks occurs here.

To estimate its terms, apply the effective row to the vectors
$\mathbf c^{\odot2}(\mathbf c-v\mathbf1)(\mathbf c-k\mathbf1)$ and $(C-vI)(C-kI)\mathbf d$.
Their second-through-fourth coordinates vanish except for the second coordinate of the first vector. The second-coordinate contribution in the first expression has magnitude
$$
    |\beta_2u^2(u-v)(u-k)|=O(M^2u^2 R^2)\to0,
$$
using $M|u|\to0$ and (6). The moment targets of $\boldsymbol\beta^{\mathsf T}\!\mathbf c^{\odot4}$ and $\boldsymbol\beta^{\mathsf T}\!C^2\mathbf d$ are $24$ and $12$; all intervening lower degree moments are bounded. Since $v,k\to0$, these two masks therefore give
$$
 \begin{gathered}
        \beta_5 w^2(w-v)(w-k)\to24,\\
        \beta_5 d_5(w-v)(w-k)\to12 .
 \end{gathered}
 \tag{8}
$$

It follows that $w\to0$. Otherwise on a subsequence with $|w|\ge\epsilon>0$, equations (8) bound both $\beta_5$ and $\beta_5d_5$. By (5), $\beta_4\chi/B=(T-\mu w)/(k-w)$ is also bounded there, allowing even unbounded $w$. The left side of (7) tends to zero because $v-u\to0$ and $M|u|\to0$. But its right side diverges in magnitude: $Bk(k-v)=(6+o(1))/(k-u)$ by (3), while the other terms are bounded. This contradicts (7).

## 3. Recover the last output weight without any sign assumptions

We need a bound on $\beta_5$, which is an effective weight and could a priori grow quadratically in $M$. To recover a bound from its physical factorization, consider the polynomial
$$
                          f(t)\coloneqq t(t-v)(t-k).
$$
Evaluating $\mathbf b^{\mathsf T}\!f(C)\mathbf c^{\odot j}$ for $j=0,1,2$ gives limits $1/(4+j)$ by the order conditions and the coefficientwise limit $f(t)\to t^3$. Among stages one to four only the second may contribute; its magnitude tends to zero since $M|u|\to0$. Therefore
$$
 m_j\coloneqq b_5 f(w)w^j+b_6 f(x)x^j\longrightarrow1/(4+j),\qquad j=0,1,2.
$$
The matrix
$$
 \begin{pmatrix}m_0&m_1\\m_1&m_2\end{pmatrix}
 =\gamma_5\begin{pmatrix}1\\w\end{pmatrix}(1,w)
  +\gamma_6\begin{pmatrix}1\\x\end{pmatrix}(1,x),\qquad
 \gamma_5=b_5f(w),\quad\gamma_6=b_6f(x)
$$
is eventually positive definite because its limiting determinant is $1/600>0$. There are exactly two contributing columns, so they are independent; congruencing the matrix by their inverse shows that the two shifted weights $\gamma_5,\gamma_6$ are positive. They are bounded above by $m_0$. This does not assume the original weights are positive.

We already know $w\to0$. Thus $\gamma_6 x\to1/5$, $\gamma_6 x^2\to1/6$, giving
$$
                   x\to5/6,\quad\gamma_6\to6/25,\quad
                   b_6\to1296/3125 .
$$
In particular $\beta_5=720 b_6a_{65}=O(M)$. The first equation of (8) and (6) now imply $|w|\ge c M^{-1/4}$ eventually for some $c>0$: if $M^{1/4}|w|\to0$ on a subsequence, the four clock factors there would all be $o(M^{-1/4})$, impossible with $\beta_5=O(M)$. Hence $R/|w|\to0$.

## 4. The final fifth-stage contradiction

From (8) and $R/|w|\to0$ we obtain
$$
 \beta_5 w^4\to24,\qquad \beta_5d_5 w^2\to12 .
$$
Also $\beta_4\chi/B=(T-\mu w)/(k-w)=O(1/|w|)$. Multiply (7) by $k-u$:
$$
 (k-u)(v-u)\beta_5(d_5-a_{52}u)
   =(k-u)(a\mu+6U)-Bk(k-u)(k-v)
                         -(k-u)a\chi\beta_4/B.
$$
The right side tends to $-6$: its first and third terms vanish because $k-u\to0$, $R/|w|\to0$, and the middle term tends to $-6$ by (3).

But the two terms on the left have respective absolute bounds
$$
 O(R^2/w^2)\longrightarrow0,qquad
 O(M|u|R^2/w^4)\longrightarrow0 .
$$
For the second bound use $M|u|=o(M^{-1/2})$, $R^2=o(M^{-1/2})$, and $|w|^4\ge c^4 M^{-1}$. This contradicts the nonzero limit on the right. The contradiction completes the proof of (1). $\square$

## 5. Stronger conditional exponent in the small-second-clock regime

For every fixed $L>0$, there is a constant $K_L>0$ such that
$$
          |c_2|\le L\delta\quad\Longrightarrow\quad
                     \boxed{\delta M^{7/5}\ge K_L.}           \tag{9}
$$
This is a conditional strengthening only; the preceding unconditional result is (1).

Indeed suppose a sequence violated (9). Then $\delta M\to0$, $u=O(\delta)$, and with $S\coloneqq\sqrt{M\delta}$, the head-collapse argument of Section 1 gives $R=O(S)$ by the same estimates with big-O in place of little-o. The effective masks (8) and the fifth-stage identity (7) still imply $w\to0$, as in Section 2. In fact $w=O(S)$: otherwise pass to a subsequence with $|w|/S\to\infty$. Then $R/|w|\to0$, $\beta_5w^4\to24$, $\beta_5d_5w^2\to12$, and the right side of (7) multiplied by $k-u$ tends to $-6$. The two terms on its left are bounded in magnitude by
$$
              O(S^2/w^2)+O(S^4/w^4)\longrightarrow0,
$$
a contradiction.

Finally pair the effective row with the polynomial in $\mathbf c$ given by $t(t-v)(t-k)(t-w)$. Its only potentially nonzero contribution is at stage two, since $\beta_6=0$, and its target limit is $24$ by the effective fourth moment and the collapse of $v,k,w$. Thus
$$
               \beta_2 u(u-v)(u-k)(u-w)\longrightarrow24.
$$
But $|\beta_2|=O(M^2)$, $u=O(\delta)$, and the other three factors are $O(S)$. The magnitude of this expression is
$$
      O(M^2\delta(M\delta)^{3/2})
        =O\left((\delta M^{7/5})^{5/2}\right)\to0,
$$
contradiction. This proves (9). In particular a near-order-six sequence with $\delta M^{7/5}\to0$, if it exists, must have a large second-clock to residual ratio on every subsequence. We do not yet exclude that regime below exponent $3/2$.

## Reproduction and scope

The companion exact symbolic replay verifies the leading-five support algebra, the new fifth-row identity, the two effective masks, the moment target factors, the positive determinant, and the last-node recovery constants. The conditional large-ratio lemma and polynomial tail-collapse estimate are previously proved inputs, not additional assumptions on the tableau. This is an independently reviewed written real-coefficient theorem with exact algebraic replay, not a Lean-native proof or a claim that the unrestricted exponent has now been determined.
