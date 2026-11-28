# A paid eleven-site scalar contraction, but no unchanged reverse fit

The [uniform 18-stage Boole construction](../dirk12-eighteen-factorial-boole/README.md) uses thirteen scalar nodes including 0. Keep 0, 1 and the three integrated copies $1/3,1/2,2/3$. At the same thirteen positions there is a one-dimensional freedom in the weights that preserves scalar degree eleven. If $P$ is the thirteen-site nodal polynomial, the change in weight at $x$ is $\lambda/P'(x)$. The formula follows from the leading coefficient of Lagrange interpolation and full rank of the Vandermonde rows.

For each of the eight movable sites, setting its weight to zero determines $\lambda$ uniquely. Precisely the pair $1/18,17/18$ can be removed while retaining denominators supported on the primes of $12!$; the same $\lambda=-5831/4988459520$ kills both. The result is an exact degree-eleven scalar rule on **eleven** distinct sites, with common denominator $3049200$. All weights on the retained sites are nonzero. Each other deletion introduces the prime 17.

## Why the old reverse ansatz does not extend

Suppose the scalar contraction still admits the same causal lower-triangular reverse readout as the published 18-stage construction. On the ten reverse rows (all sites except 0), put $y_i=1-x_i$ and $\mathbf W_j=\mathbf w\odot\mathbf y^{\odot j}$. The assumed literal identities are

$$
\begin{aligned}
K\mathbf W_0&=\mathbf W_1,& K\mathbf W_1&=\mathbf W_2/2,\\
K\mathbf W_2&=\mathbf W_3/3+\mathbf G,&
K\mathbf W_3&=\mathbf W_4/4+(3/2)\mathbf y\odot\mathbf G,\\
K\mathbf G&=\mathbf y\odot\mathbf G/2,&
\sum_i x_i^jG_i&=0\quad(1\le j\le 8).
\end{aligned}
$$

The terminal stage $x=1$ is first in reverse. Its literal diagonal and its entry of $\mathbf G$ are zero. On the nine other sites $V$, the eight moment rows determine $\mathbf G$ up to one scalar, with cofactor

$$
g(x)=\frac{1}{x\prod_{v\in V,\;v\ne x}(x-v)} .
$$

This use of a field is only to show failure of this exact rational mesh and ansatz, not to prove an arbitrary-ring lower bound. The first nonterminal row $p$ gives $G_p=w_p(1-p)^3/6$, so it fixes that scalar. The complete exact enumeration checks all $9\cdot8$ first-two choices by rational linear elimination on the literal triangular dot products. The only compatible pair is $2/3,1/3$. This would place two copies at the wrong end of the suffix, and **even without any copy-placement constraint none of the seven possible third clocks is compatible**.

A general algebraic check explains one of the early cuts. Write $a,b$ for the first two nonzero reverse ordinates, $d$ for the second diagonal, and $q=G_2/w_2$. Eliminating the first tap from the second row of the $K\mathbf W_1,K\mathbf G$ equations gives either $d=b/2$ or $q=ba^2/6$. In the latter, nontrapezoidal case the $K\mathbf W_2,K\mathbf W_3$ equations give $a-2b+6d=0$ and $(a+b)(b-4d)=0$; only the live factors $b,a-b$ were canceled. Their combination gives $(a+b)(2a-b)=0$. The core Lean module checks this last cleared elimination on all four target versions.

This is a scalar opportunity and a precise obstruction to a particular continuation, not a nonexistence proof for 16 or 17 stages. The uniform upper remains 18.

From repository root:

~~~sh
python3 -B ai-generated/research/dirk12-boole-eleven-scalar-contraction/check.py \
    ai-generated/research/dirk12-eighteen-factorial-boole/paid19-reverse-fit.json
~~~
