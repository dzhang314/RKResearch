# The sharp linear near-order-six rate under exact order five and D(1)

Let $(A,\mathbf b)$ be a real six-stage explicit RK tableau. Write $\mathbf c=A\mathbf1$ and $C=\operatorname{diag}(\mathbf c)$, with entrywise vector powers. Assume that all seventeen order conditions through order five hold exactly and that the usual simplifying assumption D(1) holds:
$$
 \mathbf b^{\mathsf T}\!A=\mathbf b^{\mathsf T}(I-C).
 \tag{1}
$$
Neither a stage-order assumption C(2) nor $b_2=0$ is required. Define
$$
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|=6}|t!\,\mathbf b^{\mathsf T}\!\boldsymbol\Phi_t(A)-1|.
 \tag{2}
$$

**Theorem.** There is an absolute constant $K>0$ such that every such tableau satisfies
$$
                         \boxed{\delta M\ge K.}             \tag{3}
$$
Consequently the optimal decay rate over exact-order-five six-stage tableaux satisfying D(1) is linear in the reciprocal coefficient cap. The [exact-order-five construction](../erk-near-order-six-exact-five) satisfies D(1) and has $\delta=t$, $M=5/t+O(1)$, attaining this exponent. This does not determine the exponent for exact-order-five tableaux without D(1), nor the sharp constant in (3).

## 1. Preliminaries: leading-five support identities

We use two previously established universal lemmas from the [general leading-five proof](../erk-near-order-general-p-minus-three) and the [six-stage quadratic proof](../erk-near-order-six-quadratic). Here are their hypotheses and pertinent conclusions; neither supposes D(1) or exact lower orders.

For the derivation, put
$$
\begin{gathered}
 \mathbf d\coloneqq A\mathbf c,\quad
 \mathbf e\coloneqq A\mathbf d,\quad
 \boldsymbol\beta^{\mathsf T}\coloneqq720\,\mathbf b^{\mathsf T}\!A,\quad
 (u,v,k,w,x)\coloneqq(c_2,c_3,c_4,c_5,c_6),\\
 B\coloneqq\beta_5a_{54},\quad z\coloneqq a_{43},\quad
 D\coloneqq d_3=a_{32}u,\quad E\coloneqq d_4=a_{42}u+zv,\\
 \mu\coloneqq\boldsymbol\beta^{\mathsf T}\!A\mathbf d=6,\quad
 \chi\coloneqq\boldsymbol\beta^{\mathsf T}\!A^2\mathbf d=BzD,\\
 a\coloneqq\frac{\boldsymbol\beta^{\mathsf T}\!A^2\mathbf c^{\odot2}-u\mu}{\chi},\quad
 \mathbf P\coloneqq\mathbf c^{\odot2}-u\mathbf c-a\mathbf d,\quad
 U\coloneqq\boldsymbol\beta^{\mathsf T}\!A\mathbf P/6=2-5u-a .
\end{gathered}
\tag{4}
$$
The equalities $\mu=6$ and $U=2-5u-a$ use exact order five. If $\delta\to0$, then $\chi=1+O(\delta)$ and $a=2-6u+O(\delta(1+|u|))$. In particular all factors in the chain $\chi=BzD$ are eventually nonzero, including $u$. The effective row $\boldsymbol\beta$ vanishes at stage six. The definition of $a$ makes $\boldsymbol\beta^{\mathsf T}\!A^2\mathbf P=0$, whence $P_3=0$ by triangularity and the nonzero chain. Thus
$$
\begin{gathered}
 v(v-u)=aD,\qquad B[k(k-u)-aE]=6U,\\
 Bk(k-u)(k-v)=6-12(u+v)+30uv+O(\delta),\\
 BE(k-v)=3-6v+O(\delta),\\
 \boldsymbol\beta^{\mathsf T}\!CA\mathbf d
   =6w+(k-w)\beta_4\chi/B=4+O(\delta).
\end{gathered}
\tag{5}
$$
The last three identities come from evaluating $\boldsymbol\beta^{\mathsf T}\!A$ on $\mathbf c^{\odot3}-(u+v)\mathbf c^{\odot2}+uv\mathbf c$ and $(C-vI)\mathbf d$, and from the support of $A\mathbf d$.

The two earlier lemmas state, for any sequence of real six-stage explicit tableaux with $\delta\to0$ (where $\delta$ also includes lower-order residuals if those are not exact):

* If $\delta/|u|\to0$ and $\tau\coloneqq\delta(1+|u|)/|u|$, then
$$
             k,w,x=1+O(\tau),\qquad B=O(M\tau^2).
 \tag{6}
$$
* No such sequence can in addition satisfy $M|uB|/(1+|u|)\to0$.
 
These are the backwards tail-clock collapse, the improved polynomial-mask estimate, and the conditional large-ratio exclusion proved in the cited packets. In particular the second statement is conditional; we do not assume a small-second-clock conclusion below the previously proved quadratic rate.

Suppose toward contradiction that $\delta M\to0$. The ordinary order-six stage barrier excludes $\delta=0$ for six stages. The chain condition also gives $b_6a_{65}a_{54}a_{43}a_{32}u\ne0$ eventually. Since $A$ is strictly lower triangular, (1) at its last coordinate implies
$$
                          x=1.                             \tag{7}
$$
We distinguish $|u|=O(\delta)$ from a subsequence on which $\delta/|u|\to0$. Every violating sequence has a subsequence in one of these two regimes.

## 2. Small second clock: the exact square moment excludes head collapse

Assume $|u|=O(\delta)$. Then $M|u|\to0$, $a\to2$, $U=O(\delta)$ and $D=a_{32}u\to0$. The first relation in (5) yields $v\to0$.

Also $k\to0$. Otherwise along a subsequence we have $|k|/\max(|u|,|v|)\to\infty$. The cubic relation in (5) implies $Bk^3\to6$. Hence
$$
 \frac{E}{k^2}=\frac{1-u/k-6Uk/(Bk^3)}a\to\frac12,
 \qquad
 \frac{zv(v-u)}{k^3}=\frac{\chi a}{Bk^3}\to\frac13.
$$
We used $Uk\to0$, since $|k|\le3M$. In particular $E/(zv)\to0$. But $E-zv=a_{42}u\to0$, so $zv\to0$. The second displayed limit and $v-u\to0$ give $k\to0$, the desired contradiction on that subsequence. With $u,v,k\to0$, the cubic relation also gives $|B|\to\infty$.

The first four stages may carry large signed weights, so it is not valid merely to discard them from the ordinary moments. Instead, consider the polynomial
$$
                      f(t)\coloneqq t(t-v)(t-k).
$$
All moments $\mathbf b^{\mathsf T}\!f(C)\mathbf c^{\odot j}$ for $j=0,1,2$ converge to $1/(4+j)$ by the order conditions and the coefficientwise limit $f(t)\to t^3$. The only contribution among stages one to four comes from stage two, and that vanishes since $M|u|\to0$. Therefore
$$
 m_j\coloneqq b_5 f(w)w^j+b_6 f(1)\longrightarrow1/(4+j),\quad j=0,1,2 .
$$
Using the exact identity $m_2-m_1=w(m_1-m_0)$, followed by the first two moments, we obtain
$$
          w\to2/3,\qquad b_5\to81/160,\qquad b_6\to1/10 .
 \tag{8}
$$
In particular both last weights are positive eventually. By (5), $\beta_4/B\to0$, since $k-w\to-2/3$ and $6w\to4$. Now (1) gives $\beta_4=720 b_4(1-k)$, so $b_4/B\to0$.

We exploit the true square constraint on the order-three stage defect, without assuming that it vanishes at any stage except the first. Set
$$
 \mathbf q\coloneqq2\mathbf d-\mathbf c^{\odot2},\qquad
 s\coloneqq2/a-1,\qquad g(t)\coloneqq(t-w)(t-1).
$$
Exact order five gives
$$
 \mathbf b^{\mathsf T}\! C^j\mathbf q=0\quad(0\le j\le2),\qquad
 \mathbf b^{\mathsf T}\!\mathbf q^{\odot2}=0.
 \tag{9}
$$
By (4),
$$
 \mathbf q=s\mathbf c^{\odot2}-(2/a)u\mathbf c-(2/a)\mathbf P,
 \qquad P_4=6U/B,\qquad U=as-5u .
$$
The polynomial $g(C)$ kills stages five and six; the first three components of $\mathbf P$ vanish. Thus $\mathbf b^{\mathsf T}\!g(C)\mathbf q=0$ gives the exact identity
$$
 \left(\mathbf b^{\mathsf T}\!g(C)\mathbf c^{\odot2}
       -12\frac{b_4}{B}g(k)\right)s
 =\left(\frac2a\mathbf b^{\mathsf T}\!g(C)\mathbf c-
          \frac{60}{a}\frac{b_4}{B}g(k)\right)u .
 \tag{10}
$$
The two moments on this line tend to $1/180$ and $1/36$, respectively, by polynomial integration using (8) and exact order five. Because $b_4/B\to0$, we have $s/u\to5$ and consequently $P_4/u=O(1/B)$.

The ordinary moments of the first four stages are now recoverable by subtracting the bounded last-two-stage moments (8):
$$
 \sum_{i=1}^4 b_i c_i^2\to1/120,\qquad
 \sum_{i=1}^4 b_i c_i^j\to0\quad(j=3,4).
$$
Using the formula for $\mathbf q$ on those first four stages yields
$$
 \sum_{i=1}^4 b_i(q_i/u)^2
 =\sum_{i=1}^4 b_i\left((s/u)c_i^2-(2/a)c_i\right)^2+o(1)
 \longrightarrow1/120>0 .
$$
Indeed the correction only occurs at stage four: its cross term has magnitude $O(|b_4/B|(|k|+k^2))$, and its square term is $O(|b_4/B|/|B|)$. Both tend to zero. Since $b_5,b_6$ are positive, adding their nonnegative contributions contradicts the second equality of (9) divided by $u^2$. This rules out the small-second-clock regime.

## 3. Large second clock: a new degree-five mask identity

Assume instead $\delta/|u|\to0$. From (6), $k,w\to1$. Moreover $u\to0$: otherwise on a subsequence bounded away from zero, (6) and $\delta M\to0$ would give
$$
 \frac{M|uB|}{1+|u|}=O\!\left((M\delta)^2\frac{1+|u|}{|u|}\right)\to0,
$$
contrary to the conditional exclusion. Hence $\tau\sim\delta/|u|$.

We will strengthen the control of the tail clocks by combining the sixth-order bush moment with two different sixth-order tall moments. Define
$$
 \begin{gathered}
 Y\coloneqq B/720=(\mathbf b^{\mathsf T}\!A^2)_4,\quad
 \theta\coloneqq\mathbf b^{\mathsf T}\!A^3\mathbf d=\chi/720=Y e_4,\\
 f(t)\coloneqq t(t-u)(t-v),\qquad
 N_4\coloneqq\mathbf b^{\mathsf T}\! f(C)(C-wI)(C-I)\mathbf1,\quad
 N_5\coloneqq\mathbf b^{\mathsf T}\! f(C)(C-kI)(C-I)\mathbf1 .
 \end{gathered}
 \tag{11}
$$
By $x=1$, these polynomial masks isolate stages four and five, even if some clocks are repeated. By triangularity, $\mathbf e$ is supported on stages four to six. Its exact lower-order moments are $\mathbf b^{\mathsf T}\!\mathbf e=1/24$ and $\mathbf b^{\mathsf T}\!C\mathbf e=1/30$. Evaluating $(C-wI)(C-I)\mathbf e$ gives
$$
 \mathbf b^{\mathsf T}\!C^2\mathbf e-(w+1)/30+w/24
       =b_4 e_4(k-w)(k-1).
$$
Multiplying by $Y f(k)$ yields the crucial identity, which uses no division by differences of clocks:
$$
 \left(\mathbf b^{\mathsf T}\!C^2\mathbf e-(w+1)/30+w/24\right)
       Y f(k)=\theta N_4 .
 \tag{12}
$$
By (5) and the sixth-order conditions,
$$
 Y f(k)=P+O(\delta),\quad
 P\coloneqq(1-2u-2v+5uv)/120,\quad
 \mathbf b^{\mathsf T}\!C^2\mathbf e=1/36+O(\delta),\quad
 \theta=1/720+O(\delta).
$$
Furthermore
$$
 N_4=\int_0^1 f(t)(t-w)(t-1)\,dt+O(\delta),
 \qquad N_5=\int_0^1 f(t)(t-k)(t-1)\,dt+O(\delta).
$$
The errors here are independent of the other coefficients: the masks are monic of degree five, and every lower-degree moment is exact. Direct integration gives
$$
 \int_0^1 f(t)(t-w)(t-1)\,dt
       -720P\frac{3w-2}{360}
       =-\frac{(w-1)(5uv-u-v)}{60}.
$$
Substitute these evaluations into (12). Since $u\to0,\ w\to1$, the errors are $O(\delta(1+|v|))$, even if $v$ is initially unbounded. We conclude
$$
                  |(w-1)(5uv-u-v)|=O(\delta(1+|v|)).
 \tag{13}
$$

### 3.1. Third clock bounded away from zero

If $|v|$ stays bounded away from zero along a subsequence, (13) implies $w-1=O(\delta)$. The stage-five mask then gives
$$
 N_5=b_5 w(w-u)(w-v)(w-k)(w-1)=o(\tau(1+|v|)),
$$
because $|w-k|=O(\tau)$ and $M\delta\to0$. On the other hand, its integral has limit $(1-2v)/60$ up to $o(1+|v|)$ since $u\to0$ and $k\to1$. Hence $(1-2v)/(1+|v|)\to0$, i.e. $v\to1/2$.

In particular $v$ is bounded, so the exact polynomial difference
$$
 N_4-N_5=(k-w)\int_0^1 t(t-u)(t-v)(t-1)\,dt
$$
gives $N_4=O(\tau)$. Using (12), whose first factor tends to $1/360$, and $f(k)\to1/2$, we obtain $B=O(\tau)$. Therefore $M|uB|=O(M\delta)\to0$, contradicting the conditional exclusion.

### 3.2. Third clock tends to zero

The only remaining subsequence has $v\to0$. Now $N_5\to1/60$, so its isolated stage-five expression implies $M|w-1||w-k|$ is bounded away from zero, and hence $|w-1|\ge c/(M\tau)$ for some $c>0$. By (13),
$$
                  |5uv-u-v|=O(M\delta\tau)=o(\tau).
$$
It follows that $v-u=O(|u|)+o(\tau)$.

The cubic identity in (5) gives $B\to6$, so (6) implies $M\tau^2$ is bounded away from zero. As $M|u|\tau\to0$, we deduce
$$
 M u^2=\frac{(M|u|\tau)^2}{M\tau^2}\to0,qquad
 M|u(v-u)|\to0 .
$$
But (5) gives $E\to1/2$, and the identity $v(v-u)=aD$ together with the chain yields
$$
 a_{42}u(v-u)=E(v-u)-\frac{\chi a}{B}\longrightarrow-1/3.
$$
The left side is bounded in magnitude by $M|u(v-u)|\to0$. This contradiction completes the large-second-clock case and proves (3). $\square$

## Verification and scope

The companion `verify.py` checks the support algebra (including the new mask identity), polynomial integration, exact moment constants, and the square-constraint identities symbolically. It also independently constructs and evaluates all 37 rooted-tree weights on a collection of exact rational non-C(2) D(1) order-five tableaus, verifying the displayed support identities there. The previously proved universal conditional large-ratio exclusion and tail-collapse estimate are cited lemmas, not extra hypotheses on the tableaus. No numerical conditioning experiment, chart-coverage assumption, distinct-clock assumption, Lean formalization, or unrestricted sharp exponent is claimed.

For provenance, the non-C(2) witness generator uses the regular case-V rational profile described in Kroshko's 2018 dissertation (chapter 3), [institutional repository](https://harvest.usask.ca/items/8b65309d-c955-4e13-b74b-12976fb61e3b). The 17 lower-order equations and D(1) are independently checked with exact rational arithmetic; no completeness claim about that profile is used. The analytic proof was independently reviewed, including the repeated-clock and unbounded-clock cases.
