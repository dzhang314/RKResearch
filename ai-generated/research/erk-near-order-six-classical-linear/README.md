# The sharp linear rate in the classical second-stage-order class

Let $(A,\mathbf b)$ be a real six-stage explicit RK tableau satisfying every order condition through order five exactly. Suppose also
$$
 b_2=0,\qquad
 (A\mathbf c)_i=c_i^2/2\quad(i\ne2),\qquad \mathbf c=A\mathbf1 .
 \tag{1}
$$
Define
$$
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta_6\coloneqq\max_{|\tau|=6}
        |\tau!\,\mathbf b^\mathsf T\!\boldsymbol\Phi_\tau(A)-1|.
$$

**Theorem.** There is a uniform constant $K>0$ on this class such that
$$
 \boxed{\delta_6 M\ge K.} \tag{2}
$$
In particular the exponent one is sharp under (1), as the [explicit exact-five near-six family](../erk-near-order-six-exact-five) obeys (1) and has $\delta_6=t,\ M=5/t+O(1)$. Improving this constructive exponent while preserving exact order five therefore requires abandoning (1). This is a restriction on both the output weights and stage order, **not** a claim about all exact-five tableaux.

The proof does not need $D(1)$, distinct clocks, nonnegative weights, or a priori bounded abscissae. A further consequence is that $c_6=1$ eventually on every sequence in this class with $\delta_6\to0$.

## 1. Consequences of the paid order conditions

Suppose $\delta_6 M\to0$. In particular $\delta_6\to0$, so
$$
 \chi\coloneqq\mathbf b^\mathsf T\! A^5\mathbf1\to1/720.
$$
The tall chain has a unique path through all six stages, hence $u=c_2=a_{21}$, all adjacent subdiagonal coefficients, and $b_6$ are nonzero eventually. Write
$$
 (u,v,w,x,y)\coloneqq(c_2,c_3,c_4,c_5,c_6),\quad
 \mathbf z\coloneqq(v,w,x,y)^\mathsf T,\quad
 \boldsymbol\beta^\mathsf T\coloneqq(b_3,b_4,b_5,b_6).
$$
Let $T$ be the final $4\times4$ block of $A$ on those stages and $Z=\operatorname{diag}(\mathbf z)$. Set
$$
 \mathbf k\coloneqq\mathbf z^{\odot2}/2-T\mathbf z,\qquad
 \mathbf q\coloneqq A\mathbf c-\mathbf c^{\odot2}/2=-u^2\mathbf e_2/2.
 \tag{3}
$$
The tail of $A\mathbf e_2$ is $\mathbf k/u$, and the tail of $A\mathbf c^{\odot j}$ is $u^{j-1}\mathbf k+T\mathbf z^{\odot j}$ for $j\ge1$.

The paid order conditions give $\mathbf b^\mathsf T A\mathbf q=\mathbf b^\mathsf T CA\mathbf q=\mathbf b^\mathsf T A^2\mathbf q=0$, so $\boldsymbol\beta^\mathsf T\mathbf k=\boldsymbol\beta^\mathsf T Z\mathbf k=\boldsymbol\beta^\mathsf T T\mathbf k=0$. Together with the other paid elementary weights and the moments of the pure powers of $\mathbf c$, this implies
$$
\begin{array}{c|ccc}
 &\mathbf z&\mathbf z^{\odot2}&\mathbf z^{\odot3}\\\hline
 \mathbf L^\mathsf T\coloneqq\boldsymbol\beta^\mathsf T T&1/6&1/12&1/20\\
 \boldsymbol\beta^\mathsf T ZT&1/8&1/15&\\
 \boldsymbol\Xi^\mathsf T\coloneqq\boldsymbol\beta^\mathsf T T^2&1/24&1/60&
\end{array} \tag{4}
$$
The last row follows from $\boldsymbol\beta^\mathsf T T\mathbf k=0$ and the moment $\mathbf b^\mathsf T A^2\mathbf c^{\odot2}=1/60$.

By triangularity, $\mathbf L^\mathsf T$ is supported on the first three of these four tail coordinates, and $\boldsymbol\Xi^\mathsf T$ on the first two. The tall-chain identity and (1) give
$$
 a_{32}u=v^2/2,\qquad
 \chi=\Xi_2 a_{43}v^2/2 .
 \tag{5}
$$
Hence $v,\Xi_2,L_3$ are nonzero.

## 2. Two unpaid tree identities bound the first clocks

One normalized sixth-order residual is
$$
 120\mathbf b^\mathsf T\! A^2\mathbf c^{\odot3}-1
    =2(v+w)-5vw-1. \tag{6}
$$
Indeed $\mathbf b^\mathsf T A^2\mathbf c^{\odot3}=\boldsymbol\Xi^\mathsf T\mathbf z^{\odot3}$ because $\boldsymbol\beta^\mathsf T T\mathbf k=0$. The two-node support of $\boldsymbol\Xi^\mathsf T$ then gives $\boldsymbol\Xi^\mathsf T\mathbf z^{\odot3}=(v+w)/60-vw/24$. The absolute value of (6) is at most $\delta_6$.

If $w=0$ or $w=v$, the two moments of $\boldsymbol\Xi^\mathsf T$ in (4) force $v=2/5$, and (6) equals $-1/5$. Such cases cannot occur late in the sequence. We may therefore assume $v,w$ are distinct and nonzero. Solving the two moments gives
$$
 \Xi_2=\frac{2-5v}{120w(w-v)},\qquad v\ne2/5 .
 \tag{7}
$$

A second important relation uses the difference of two sixth-order elementary weights:
$$
 \mathbf b^\mathsf T\! A^3\mathbf q
 =-\frac u2\,\boldsymbol\beta^\mathsf T T^2\mathbf k
 =-\frac u2\left(\frac1{120}-\frac{2\chi}{v}\right).
 \tag{8}
$$
The last equality follows from (4), (5), since $\boldsymbol\beta^\mathsf T T^3\mathbf z=2\chi/v$. The order-six weights of $\mathbf b^\mathsf T A^3\mathbf q=\mathbf b^\mathsf T A^3(A\mathbf c-\mathbf c^{\odot2}/2)$ have targets $1/720$ and $(1/2)(1/360)$, respectively. Therefore (8) has magnitude at most $\delta_6/360$. Equivalently,
$$
 |u|\,|3-720\chi/v|\le2\delta_6 . \tag{9}
$$

Pass to a subsequence on which $v$ has a limit in the extended real line. If $v$ tends to a nonzero value other than $1/3$, including infinity, the second factor in (9) stays bounded away from zero. Thus $u=O(\delta_6)$; the first identity of (5) contradicts $M\delta_6\to0$.

If $v\to0$, (6) gives $w\to1/2$, and (9) gives $|u|\le C\delta_6|v|$. By (5), (7) we have $|a_{43}v|\ge c/|v|$ eventually. The paid stage condition in row four says $a_{42}u+a_{43}v=w^2/2$. This implies $|a_{42}|\ge c'/(\delta_6 v^2)$, again impossible.

The only remaining possibility is
$$
 v\longrightarrow1/3,\qquad w\longrightarrow1, \tag{10}
$$
where the second limit follows from (6).

## 3. The exact clock compatibility does not require distinctness of all nodes

We show that the final clock must be exactly one in (10), and that the next-to-last clock then collides too quickly for the assumed coefficient cap.

Define the polynomials
$$
 \begin{aligned}
 H(a,b)&\coloneqq3-5(a+b)+10ab,\\
 I(a,b,d)&\coloneqq\int_0^1 t(t-a)(t-b)(t-d)\,dt\\
 &=1/5-(a+b+d)/4+(ab+ad+bd)/3-abd/2.
 \end{aligned} \tag{11}
$$
The first row of (4) and the paid degree-four moment give
$$
 L_3 x(x-v)(x-w)=H(v,w)/60,\qquad
 \beta_3(y-x)x(x-v)(x-w)=-I(v,w,y).
 \tag{12}
$$
These are polynomial masks killing all but the indicated coordinate. They use only $b_2=0$ and the stated moments, and so remain valid at repeated clocks.

Put $\mathbf G^\mathsf T=y\mathbf L^\mathsf T-\boldsymbol\beta^\mathsf T ZT$. It is supported on the first two tail coordinates and has moments $y/6-1/8,y/12-1/15$ on $\mathbf z,\mathbf z^{\odot2}$. Therefore
$$
 G_2=\frac{10y-8-20vy+15v}{120w(w-v)}.
$$
For the second donor, the last receiver is masked, giving $G_2=(y-x)\beta_3a_{54}$, while $\Xi_2=L_3a_{54}$. Hence $L_3G_2=(y-x)\beta_3\Xi_2$. Multiply this identity by $x(x-v)(x-w)$ and use (7), (12). The resulting polynomial equation is
$$
 (y-1)[(10v^2-8v+2)w-v]=0 . \tag{13}
$$
There is no division by any difference involving $x$ or $y$.

At the limits (10), the bracket in (13) tends to $1/9$. Thus $y=1$ exactly at every sufficiently late term of the sequence. Now the monic degree-five polynomial $t(t-v)(t-w)(t-x)(t-1)$ vanishes at every contributing clock, and the lower pure-power moments are exact through degree four. Its integral is therefore $O(\delta_6)$. Direct expansion gives
$$
 \begin{aligned}
 60\int_0^1 t(t-v)(t-w)(t-x)(t-1)\,dt
 &=1-2(v+w)+5vw+(x-1)H(v,w).
 \end{aligned}
$$
The first three terms are $O(\delta_6)$ by (6), and $H(v,w)\to-1/3$. This forces
$$
 |x-1|=O(\delta_6),\qquad x\to1. \tag{14}
$$

Finally the degree-four polynomial $t(t-v)(t-w)(t-1)$ vanishes at all contributing stages except the one at $x$. Since its quadrature is exact,
$$
 b_5 x(x-v)(x-w)(x-1)=I(v,w,1)\longrightarrow1/180\ne0.
$$
All factors except $b_5$ are bounded, $x-w\to0$, and $|x-1|\le C\delta_6$; thus $M\delta_6|x-w|$ must stay bounded away from zero. This contradicts $M\delta_6\to0$ and proves (2). $\square$

## 4. In fact a near-six sequence must eventually have $c_6=1$

This extra conclusion does not assume $M\delta_6\to0$, only $\delta_6\to0$ within (1). If $y\ne1$ on a subsequence, (13) forces $w=v/D$, where
$$
 D\coloneqq10v^2-8v+2>0.
$$
Equation (6) implies $v$ is bounded, bounded away from zero, and cannot tend to $2/5$. Indeed substitution makes the residual $(20v^3-31v^2+14v-2)/D$; it grows in magnitude at infinity and has nonzero values at $0,2/5$.

After the same substitution, $H(v,w)=-(5v-2)(10v^2-12v+3)/D$. The numerator of (6) and this numerator have no common root, by exact polynomial gcd. Thus $H(v,w)$ and $10v^2-12v+3$ stay bounded away from zero on the proposed sequence, and (12) ensures that $x$ is nonzero and distinct from $v,w$.

Using the first component of the same row $\mathbf G^\mathsf T$ gives
$$
 L_3G_1=(y-x)\beta_3\Xi_1+
   a_{43}[L_3(y-w)\beta_2-(y-x)\beta_3L_2].
$$
Multiply by $w(w-v)(w-x)x(x-v)(x-w)$ and use (12) and its counterpart exchanging $w,x$. The coefficient of $a_{43}$ and the other side, respectively, factor as
$$
 \frac{(x-w)(y-1)(10v^2-12v+3)}{720},
 \qquad
 -\frac{w(x-w)(y-1)(10vw^2-8vw+2v-w)}{1440v}.
$$
All necessary divisors have already been proved nonzero. Consequently, using (5), (7) and $w=v/D$, the normalized tall-six residual is
$$
 720\chi-1=-\frac{25v^2-14v+2}{10v^2-8v+2}.
$$
Its magnitude is uniformly greater than $1/20$: the numerator minus $D/20$ is a positive quadratic (positive leading coefficient and negative discriminant). This contradicts $\delta_6\to0$ and proves the claimed eventual endpoint condition.

This argument also provides a positive residual obstruction for the non-terminal-endpoint branch of the classical simplifying family, but does not establish the endpoint condition for non-C(2) methods.

## Verification

    python -B c2_gap.py

The symbolic replay checks the support identities, polynomial masks, exactly factored clock constraint, sixth-order residual expressions, exceptional-clock values and quadratic positivity. The proof covers all repeated/zero clock degeneracies by its subsequence analysis rather than by enumeration of generic rational formulas.

This is a written real-field result with exact symbolic replay. No Lean formalization, global optimal exponent, or sharp leading constant is claimed.
