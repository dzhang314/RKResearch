# The six-stage approximate order-six exponent is at most five thirds

For a real six-stage explicit tableau define
$$
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|\tau|\le6}
       |\tau!\,\mathbf b^\mathsf T\!\boldsymbol\Phi_\tau(A)-1|.
$$

**Theorem.** There is an absolute constant $K>0$ such that every such tableau satisfies
$$
 \boxed{\delta M^{5/3}\ge K.} \tag{1}
$$
No exact lower-order conditions are assumed. This strengthens the earlier [quadratic obstruction](../erk-near-order-six-quadratic). Together with the [exact-order-five construction](../erk-near-order-six-exact-five), which has $\delta=\Theta(M^{-1})$, the optimal decay exponent at six stages lies in $[1,5/3]$. In particular the optimal exponent is strictly smaller than two, both with and without exact lower-order conditions. We do not yet establish the exact exponent or the constant in (1).

The key additional observation is that a particular pair of effective weights on the first five stages arises from the same final two original stages; their ratio is not free. The proof uses this relation after a small positive-definite moment matrix has forced collapse of the fifth clock.

## 1. Recall the leading-five support identities

We argue by contradiction, assuming $\delta M^{5/3}\to0$. We may take $M\to\infty$, because otherwise bounded coefficients and continuity would give an exact six-stage order-six tableau, excluded by the ordinary order barrier.

Put
$$
 \begin{gathered}
 \mathbf c\coloneqq A\mathbf1,\qquad C\coloneqq\operatorname{diag}(\mathbf c),
 \qquad\mathbf d\coloneqq A\mathbf c,\qquad
 (u,v,k,w,x)\coloneqq(c_2,c_3,c_4,c_5,c_6),\\
 \boldsymbol\beta^\mathsf T\coloneqq720\,\mathbf b^\mathsf T\! A,\quad
 B\coloneqq\beta_5a_{54},\quad z\coloneqq a_{43},\quad
 D\coloneqq a_{32}u,\quad E\coloneqq a_{42}u+zv,\\
 \chi\coloneqq\boldsymbol\beta^\mathsf T\! A^2\mathbf d=BzD,\quad
 \mu\coloneqq\boldsymbol\beta^\mathsf T\! A\mathbf d .
 \end{gathered}
 \tag{2}
$$
The scaled order-six moments give $\chi\to1,\ \mu\to6$. The effective row $\boldsymbol\beta^\mathsf T$ is supported on the first five stages. In particular the factors $B,z,D,\beta_5,u$ are eventually nonzero.

The following identities and estimates were established in the [general leading-five proof](../erk-near-order-general-p-minus-three). We restate them to fix conventions. Set
$$
 \begin{aligned}
 a&\coloneqq \frac{\boldsymbol\beta^\mathsf T\! A^2\mathbf c^{\odot2}-u\mu}{\chi},\\
 \mathbf P&\coloneqq\mathbf c^{\odot2}-u\mathbf c-a\mathbf d,\qquad
 U\coloneqq\boldsymbol\beta^\mathsf T\! A\mathbf P/6.
 \end{aligned}\tag{3}
$$
They satisfy
$$
 \begin{gathered}
 a=2-6u+O(\delta(1+|u|)),\qquad U=u+O(\delta(1+|u|)),\\
 v(v-u)=aD,\qquad B[k(k-u)-aE]=6U,\\
 Bk(k-u)(k-v)=\boldsymbol\beta^\mathsf T\! A\mathbf c^{\odot3}
    -(u+v)\boldsymbol\beta^\mathsf T\! A\mathbf c^{\odot2}
    +uv\,\boldsymbol\beta^\mathsf T\mathbf d,\\
 \boldsymbol\beta^\mathsf T\! CA\mathbf d
   =w\mu+(k-w)\beta_4\chi/B .
 \end{gathered}
 \tag{4}
$$
The moment targets on the cubic identity are $6,12,30$, respectively; the target on the last line is $4$. Every observed moment differs from its target by at most a fixed multiple of $\delta$.

Two earlier conditional estimates will be used. They hold without imposing $\delta M^2\to0$:

- If $\delta\to0$ and $\delta/|u|\to0$ then, with $\tau=\delta(1+|u|)/|u|$,
$$
 k,w,x=1+O(\tau),\qquad B=O(M\tau^2).
 \tag{5}
$$
  This is the backwards clock collapse and polynomial-mask estimate from [the six-stage quadratic proof](../erk-near-order-six-quadratic), specialized to $p=6$.
- A sequence with $\delta\to0,\ \delta/|u|\to0$ and $M|uB|/(1+|u|)\to0$ is impossible, by the conditional large-ratio exclusion in that proof and the preceding general leading-five proof.

The second estimate is a conditional contradiction, not a claim that $u=O(\delta)$ automatically whenever the residual decreases faster than $M^{-1}$.

## 2. Force the small-second-clock regime even below the quadratic exponent

Suppose along a subsequence $\delta/|u|\to0$. By (5),
$$
 \frac{M|uB|}{1+|u|}=O\!\left(
       M^2\delta^2\,\frac{1+|u|}{|u|}\right).
$$
The conditional exclusion just recalled implies the factor on the right cannot tend to zero on any further subsequence. In particular
$$
 \frac{|u|}{1+|u|}=O(M^2\delta^2)\to0 .
$$
Hence $u\to0$ and $|u|=O(M^2\delta^2)=o(M^{-4/3})$, using the specific exponent $5/3$. Thus $M|u|\to0$ and $D=a_{32}u\to0$. The first identity for $v$ in (4) then gives $v\to0$.

But (5) required $k,w\to1$. The cubic identity in (4), since $u,v\to0$, now gives $B\to6$. Its preceding identity gives $E\to1/2$. On the other hand the chain and $v(v-u)=aD$ imply
$$
 z v=\frac{\chi a}{B(v-u)}.
 \tag{6}
$$
Here $v-u\ne0$ eventually since $aD\ne0$. The right side diverges in magnitude, because its numerator tends to two and $v-u\to0$. This contradicts $E-zv=a_{42}u\to0$.

Therefore the large-ratio subsequence is impossible, and we have proved, for the current exponent hypothesis,
$$
 |u|=O(\delta)=o(M^{-5/3}).\tag{7}
$$
The same argument proves (7) with $5/3$ replaced by any fixed $\gamma>3/2$ under $\delta M^\gamma\to0$. It is this separate step that permits using the small-$u$ reasoning below the previous quadratic threshold.

## 3. The early clocks and the effective chain

Now $a\to2$, $U=O(\delta)$ and $D=o(M^{-2/3})$. Since $v(v-u)=aD$, the inequality $v^2\le u^2+2|aD|$ yields $v=o(M^{-1/3})$.

We also have $k=o(M^{-1/3})$. If $|k|$ is bounded by a multiple of $\max(|u|,|v|)$ on a subsequence, this is immediate. Otherwise pass to a subsequence on which their ratio tends to infinity. Then the cubic identity gives $Bk^3\to6$. Moreover
$$
 \frac{E}{k^2}=
 \frac{1-u/k-6Uk/(Bk^3)}a\longrightarrow1/2,
 \qquad
 \frac{zv(v-u)}{k^3}\longrightarrow1/3.
$$
The first limit uses $|k|\le3M$ and $U=O(\delta)=o(M^{-5/3})$, so $Uk\to0$ even if $k$ is initially unbounded. The second follows from (6). It follows that $E/(zv)\to0$, since $(v-u)/k\to0$. Using $E-zv=a_{42}u$ again,
$$
 |k|^3\le12M|u(v-u)|=o(M^{-1}).
$$
This yields the asserted rate on both types of subsequences.

Thus the first four clocks satisfy
$$
 R\coloneqq\max(|u|,|v|,|k|)=o(M^{-1/3}),
 \qquad |B|/M\longrightarrow\infty .
 \tag{8}
$$
For the second conclusion use the cubic identity of (4), whose right side tends to six, and whose three clock factors are $o(M^{-1/3})$. In particular
$$
 |\beta_5|\ge |B|/M\to\infty .
$$
Let $\mathbf V\coloneqq A^2\mathbf d$, the Butcher weight vector of the five-vertex chain. By strict triangularity it has zero first four components, and
$$
 V_5=a_{54}zD=\chi/\beta_5\longrightarrow0 .
 \tag{9}
$$

## 4. The positive shifted moment matrix forces the fifth clock to zero

The first four stages contribute $O(MR^j)\to0$ to the bush moment $\mathbf b^\mathsf T\mathbf c^{\odot j}$ for $j=3,4,5$. Hence
$$
 m_j\coloneqq b_5w^j+b_6x^j\longrightarrow1/(j+1),\quad j=3,4,5.
$$
The matrix
$$
 H\coloneqq\begin{pmatrix}m_3&m_4\\m_4&m_5\end{pmatrix}
 =\mu_5\begin{pmatrix}1\\w\end{pmatrix}(1,w)
  +\mu_6\begin{pmatrix}1\\x\end{pmatrix}(1,x),
 \qquad \mu_5=b_5w^3,\quad\mu_6=b_6x^3,
 \tag{10}
$$
converges to a positive-definite matrix: its limiting determinant is $1/600>0$. There are exactly two columns in this rank-one decomposition, so they must be independent. Congruencing $H$ by their inverse shows that $\mu_5,\mu_6>0$ eventually. In particular both clocks are nonzero and distinct. The shifted weights are bounded above by their sum $m_3$.

To isolate stage five without assuming that either clock is bounded, define
$$
 \widehat f(t)\coloneqq(t-x)/\sqrt{1+x^2}.
$$
Its coefficient vector has norm one. The uniform lower eigenvalue bound for $H$ gives
$$
 \mu_5\,\widehat f(w)^2\ge\lambda>0 .
 \tag{11}
$$
The tree moments
$$
 \mathbf b^\mathsf T\!C^q(24\mathbf V-\mathbf c^{\odot4})=O(\delta),
 \qquad q=0,1,
$$
have target zero (the respective chain targets are $1/120$ and $1/144$). Evaluate their linear combination with the coefficients of $\widehat f$. The sixth-stage term vanishes, while the first four vanish in the limit by (8), (9) and bounded polynomial coefficients. This yields
$$
 b_5\widehat f(w)(24V_5-w^4)\longrightarrow0 .
 \tag{12}
$$

If $|w|\ge\epsilon>0$ on a subsequence then, by (9), the last bracket divided by $w^4$ tends to $-1$. But $|\widehat f(w)|\le\sqrt{1+w^2}\le C_\epsilon|w|$, and (11) therefore implies
$$
 |b_5\widehat f(w)w^4|
 =\mu_5|\widehat f(w)||w|
 \ge\lambda|w|/|\widehat f(w)|\ge\lambda/C_\epsilon.
$$
This contradicts (12). Thus $w\to0$. Since $\widehat f(w)$ is now bounded, $\mu_5$ stays bounded away from zero.

For degrees four and five, $\mu_5w$ and $\mu_5w^2$ tend to zero, respectively. It follows that
$$
 b_6 x^4\to1/5,\qquad b_6 x^5\to1/6,\qquad
 x\to5/6,\qquad b_6\to1296/3125 .
$$
Consequently $\widehat f(w)$ stays bounded away from zero. Returning to (12), and using $b_5w^4=\mu_5w\to0$, we conclude
$$
                         b_5 V_5\longrightarrow0 .\tag{13}
$$
This argument allows signed and unbounded original weights. It used positivity of the *shifted weights* only after deriving it from (10).

## 5. Contradiction from the shared last-two-stage contributions

The effective row is $\boldsymbol\beta^\mathsf T=720\,\mathbf b^\mathsf T\! A$. In particular
$$
 \beta_4=720(b_5a_{54}+b_6a_{64}),\qquad
 \beta_5=720b_6a_{65}.
$$
Since $B=\beta_5a_{54}$, this gives the exact relation
$$
 \frac{\beta_4}{B}
     =720\frac{b_5}{\beta_5}
       +720\frac{b_6a_{64}}{B}
     \longrightarrow0 .\tag{14}
$$
The first term tends to zero by $V_5=\chi/\beta_5$, $\chi\to1$, and (13). The second tends to zero because $b_6$ is bounded, $|a_{64}|\le M$, and $|B|/M\to\infty$.

Finally, the last support identity in (4) gives
$$
 \boldsymbol\beta^\mathsf T\! CA\mathbf d
 =w\mu+(k-w)\beta_4\chi/B\longrightarrow0.
$$
Its target value is four, a contradiction. This proves (1). $\square$

## Verification and scope

The companion symbolic replay checks the leading-five support identities, the related full six-stage chain support, the exact formula for the effective weight ratio, the exponent arithmetic, and the positive moment determinant and recovery constants.

    python -B p6_five_thirds.py

It uses Python and SymPy; the argument has been independently reviewed. The earlier conditional large-ratio exclusion and polynomial-tail masking are used as previously proved lemmas, not as assumed small-$u$ hypotheses. No Lean formalization, new ordinary exact-order stage bound, or sharp numerical value of $K$ is claimed.
