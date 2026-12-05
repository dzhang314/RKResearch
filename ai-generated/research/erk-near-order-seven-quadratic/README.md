# Universal quadratic approximate order-seven obstruction

For any real seven-stage explicit Runge–Kutta tableau define
\[
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le7}|t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1|.
 \tag{1}
\]
No exact lower-order conditions are required.

**Theorem.** There exists an absolute constant \(K_7>0\) such that
\[
                        \boxed{\delta M^2\ge K_7.}                  \tag{2}
\]
This proves that the optimal residual-decay exponent in the full seven-stage real class is at most two. The known uniform Euler-head construction gives a lower endpoint \(1/3\). The sharp exponent and the optimal coefficient-cap constant at order seven remain unknown. In particular we do not assert that exact order six can be retained in a near-order-seven construction.

The argument builds on the general scaled-moment obstruction and the universal quadratic obstruction at order six. Their source hashes are in the inputs receipt. It uses positivity of a small moment matrix, but does **not** assume nonnegative tableau coefficients or weights. In the limiting regime required for a violation of (2), positivity is forced for the three surviving weights.

## 1. Consequences of a hypothetical superquadratic approximation

Suppose a sequence of real seven-stage tableaux has \(\delta M^2\to0\). The previous tail-collapse theorem shows that \(\delta/|c_2|\to0\) along any subsequence is impossible. Thus
\[
 |u|=O(\delta),\qquad
 u\coloneqq c_2,\quad v\coloneqq c_3,\quad k\coloneqq c_4,\qquad
 M u^2,M v^2,M k^2\longrightarrow0.
 \tag{3}
\]
Here \(\mathbf c=A\mathbf1,\ C=\operatorname{diag}(\mathbf c)\), and vector powers denote entrywise powers. In the proof of that result, the stronger consequence \(M^2|u|\to0\) was used to obtain \(v,k=o(M^{-1/2})\). Also \(M\to\infty\), since otherwise all tableau entries would be bounded and the order-seven limit impossible.

Recall the leading-five effective row and its chain factors:
\[
\begin{gathered}
 \boldsymbol\beta^T\coloneqq7!\,\mathbf b^T\!A^2,\quad
 \mathbf d\coloneqq A\mathbf c,\quad D\coloneqq d_3=a_{32}u,\quad E\coloneqq d_4,\quad
 B\coloneqq\beta_5a_{54},\quad z\coloneqq a_{43},\\
 \chi\coloneqq\boldsymbol\beta^T\!A^2\mathbf d=BzD\longrightarrow1,\qquad
 a\coloneqq\frac{\boldsymbol\beta^T\!A^2\mathbf c^2-u\,\boldsymbol\beta^T\!A\mathbf d}{\chi},\\
 \mathbf P\coloneqq\mathbf c^2-u\mathbf c-a\mathbf d,\qquad
 U\coloneqq\boldsymbol\beta^T\!A\mathbf P/7 .
\end{gathered}
\tag{4}
\]
The earlier proof gives the following exact identities and limits:
\[
\begin{gathered}
 a\to2,\quad U=O(\delta),\quad D=o(M^{-1}),\quad
 v(v-u)=aD,\quad B\,[k(k-u)-aE]=7U,\\
 Bk(k-u)(k-v)\longrightarrow6,\qquad
 |B|/M^{3/2}\longrightarrow\infty .
\end{gathered}
\tag{5}
\]
All chain factors are nonzero eventually. From (3) and (5), \(E=o(M^{-1})\). We will use
\[
 \mathbf V\coloneqq A^2\mathbf d,\qquad
 V_1=V_2=V_3=V_4=0,\qquad V_5=a_{54}zD=\chi/\beta_5 .
 \tag{6}
\]
Since \(|\beta_5|=|B/a_{54}|\ge |B|/M\to\infty\), we have \(V_5\to0\).

The question is whether the remaining three stages can make all the necessary order moments despite the vanishing leading-stage contributions and the small component \(V_5\). We show that they cannot.

## 2. Positivity is forced on the three surviving weights

Denote the last three abscissae by
\[
                         w\coloneqq c_5,\quad x\coloneqq c_6,\quad y\coloneqq c_7 .
\]
For \(j=2,\ldots,6\), the first four coordinates make vanishing contributions to \(\mathbf b^T\mathbf c^j\), by (3) and the coefficient cap. Hence
\[
 m_j\coloneqq b_5w^j+b_6x^j+b_7y^j\longrightarrow1/(j+1).
 \tag{7}
\]
Introduce the \(3\times3\) Hankel matrix
\[
 H\coloneqq[m_{2+i+j}]_{i,j=0}^2 .
\]
It converges to the constant positive-definite matrix with entries \(1/(3+i+j)\): its quadratic form on a coefficient vector \((a_0,a_1,a_2)\) is \(\int_0^1 t^2(a_0+a_1t+a_2t^2)^2\,dt\), strictly positive for nonzero coefficients.

Therefore some \(\lambda>0\) bounds the smallest eigenvalue of \(H\) below, for all sufficiently late terms. Write \(\mu_i=b_i c_i^2\) for \(i=5,6,7\), and
\[
 H=\sum_{i=5}^7\mu_i
       (1,c_i,c_i^2)^{\mathsf T}(1,c_i,c_i^2).
 \tag{8}
\]
Since \(H\) is positive definite and has exactly three columns in this rank-one decomposition, those columns are linearly independent. The associated square Vandermonde matrix is invertible. Congruence of \(H\) by its inverse gives a positive-definite diagonal matrix with diagonal \(\mu_5,\mu_6,\mu_7\). Thus all these \(\mu_i\) are positive, the three clocks are distinct and nonzero, and \(b_i>0\) for \(i=5,6,7\). Also \(0<\mu_i\le m_2\), so the adjusted weights are bounded.

These facts are derived for the sequence, not imposed as hypotheses on the tableaux.

## 3. The fifth abscissa must collapse to zero

To isolate the fifth stage without assuming bounded or separated clocks, use
\[
 f(t)\coloneqq(t-x)(t-y),\qquad
 F\coloneqq\|\operatorname{coeff}(f)\|_2,\qquad \widehat f\coloneqq f/F .
 \tag{9}
\]
Here \(F\ge1\) because \(f\) is monic, and the coefficient vector of \(\widehat f\) has norm one. Applying the quadratic lower bound \(H\succeq\lambda I\) to this coefficient vector gives
\[
                   \mu_5\,\widehat f(w)^2\ge\lambda.
 \tag{10}
\]
This holds even if either \(x\) or \(y\) diverges, or the nodes approach one another.

The vector
\[
                    \mathbf G\coloneqq24\mathbf V-\mathbf c^4           \tag{11}
\]
has moments \(\mathbf b^T C^q\mathbf G=O(\delta)\) for \(q=0,1,2\). Indeed \(A^2\mathbf d\) is the weight vector of the chain of order five, and attaching \(q\) leaves at the root gives the target \(1/[24(5+q)]\); the power \(C^q\mathbf c^4\) has target \(1/(5+q)\). Their difference with coefficient 24 has target zero. These use order at most seven.

Pairing (11) with \(\mathbf b^T\widehat f(C)\) gives \(O(\delta)\), since the normalized polynomial coefficients are bounded. Its terms at stages 6 and 7 vanish by construction. The first four terms also tend to zero: \(\mathbf V\) vanishes there, \(|\widehat f(c_i)|\) is bounded for \(c_i\to0\), and \(|b_i c_i^4|\le M c_i^4\to0\). Therefore
\[
                      b_5\widehat f(w)(24V_5-w^4)\longrightarrow0 .
 \tag{12}
\]

If \(|w|\ge\epsilon>0\) along a subsequence, then
\((24V_5-w^4)/w^4\to-1\) by (6). But the general polynomial evaluation bound \(|\widehat f(w)|\le\sqrt{1+w^2+w^4}\le C_\epsilon w^2\), together with (10), implies
\[
 |b_5\widehat f(w)w^4|
 =\mu_5|\widehat f(w)|w^2
 \ge \lambda\,\frac{w^2}{|\widehat f(w)|}
 \ge\lambda/C_\epsilon>0 .
\]
This contradicts (12). Thus
\[
                                  w\longrightarrow0.              \tag{13}
\]
Since \(\widehat f(w)\) is now bounded, (10) also implies that \(\mu_5\) is bounded away from zero. There has been no division by a small clock difference or assumption that the other two clocks are bounded.

## 4. The remaining two nodes and a growing stage coefficient

For \(j=3,\ldots,6\), the fifth stage contribution to (7) is \(\mu_5 w^{j-2}\to0\). Thus
\[
 (b_6x^3+b_7y^3,\ldots,b_6x^6+b_7y^6)
                          \longrightarrow(1/4,1/5,1/6,1/7).
 \tag{14}
\]
The exact two-node recurrence used in the order-six proof determines \(x+y,xy\) from these four moments; its determinant tends to
\((1/4)(1/6)-(1/5)^2=1/600\ne0\).
Consequently
\[
 x+y\to10/7,\qquad xy\to10/21,\qquad (x-y)^2\to20/147>0 .
 \tag{15}
\]
Thus \(x,y\) are bounded, bounded away from zero, and separated. Their weights \(b_6,b_7\) are bounded by the first two equations in (14) (the determinant of that weight system is \(x^3y^3(y-x)\), bounded away from zero). Both weights are also bounded away from zero. Indeed the determinant in (14) equals \(b_6b_7 x^3 y^3(x-y)^2\), with nonzero positive limit. We already know \(b_6,b_7>0\).

Now \(\widehat f(w)\) is bounded away from zero: its numerator tends to \(xy\to10/21\ne0\), and \(F\) is bounded by (15). Equation (12) gives \(b_5(24V_5-w^4)\to0\). Since \(b_5 w^4=\mu_5 w^2\to0\), we get \(b_5 V_5\to0\), hence
\[
                         V_5/w^2\longrightarrow0                   \tag{16}
\]
using \(\mu_5=b_5w^2\) bounded away from zero.

The next chain vector
\[
                         \mathbf W\coloneqq A\mathbf V=A^3\mathbf d
\]
is supported on stages six and seven, with \(W_6=a_{65}V_5\). Its weights \(\mathbf b^T\mathbf W\), \(\mathbf b^T C\mathbf W\) have targets \(1/720,1/840\), since these are the chain of order six and its rooted sum with the two-vertex chain. Compare with \(\mathbf b^T\mathbf c^5/120,\ \mathbf b^T\mathbf c^6/120\), which have the same targets. The first five contributions to these power moments vanish by (3), (7), and (13). The two remaining equations therefore give
\[
\begin{pmatrix}1&1\\x&y\end{pmatrix}
\begin{pmatrix}
 b_6(W_6-x^5/120)\\ b_7(W_7-y^5/120)
\end{pmatrix}\longrightarrow\begin{pmatrix}0\\0\end{pmatrix}.
\]
The inverse is bounded by (15); \(b_6\) is bounded away from zero. Thus
\[
 W_6-x^5/120\to0,\qquad \inf |W_6|>0
\]
for sufficiently late terms. Combining \(W_6=a_{65}V_5\) with (16) and the nonzero chain gives
\[
                           |a_{65}|w^2\longrightarrow\infty.        \tag{17}
\]

## 5. A square moment rules out the required growth

The sixth component of \(A\mathbf c^2\) is
\[
 (A\mathbf c^2)_6=a_{65}w^2+\sum_{i=1}^4 a_{6i}c_i^2 .
\]
All terms in the sum tend to zero by (3), whereas the first term diverges in magnitude by (17). So \(|(A\mathbf c^2)_6|\to\infty\).

But the order-seven square moment
\[
                       \mathbf b^T(A\mathbf c^2)^2\longrightarrow1/63
 \tag{18}
\]
is bounded. The tree for this moment has two children, each the three-vertex bush, with tree factorial \(7\cdot3\cdot3=63\).

We must check that the potentially signed early-stage weights cannot cancel this growing square. The first two coordinates of \(A\mathbf c^2\) are zero. Its third and fourth are, exactly,
\[
 (A\mathbf c^2)_3=uD,\qquad
 (A\mathbf c^2)_4=uE+zv(v-u)=uE+a\chi/B .
\]
By (3), (5), and \(E=o(M^{-1})\), these are \(o(M^{-3})\) and \(o(M^{-3/2})\), respectively. Even multiplied by weights of magnitude at most \(M\), their squares tend to zero. Consequently
\[
                  \sum_{i=5}^7 b_i(A\mathbf c^2)_i^2\longrightarrow1/63 .
\]
Every summand here is nonnegative by the Hankel consequence in Section 2. In particular \(b_6>0\) is bounded away from zero, forcing \((A\mathbf c^2)_6\) bounded. This contradicts (17) and completes the proof of (2).

## Scope and reproducibility

The conditional small-\(u\) theorem for all \(p\) was used to reduce to (3)–(5), but the positivity step in this proof is special to seven stages: the last three weights are exactly the number of columns in the positive-definite \(3\times3\) Hankel matrix. At order eight or higher that same matrix does not force positivity of every surviving weight. We therefore do not extrapolate (2) to those orders.

The companion `verify.py` checks all tree-factorial targets, the moment-matrix determinants and limits, exact support and stage-six identities, and rational examples of the masked moment algebra, in addition to the source-hashed previous packets. Run `python verify.py` (Python and SymPy). An independent worker audited the normalized Hankel isolation (including unbounded clocks), the two-node limit, the growth contradiction, and the square-moment sign argument; all checks passed. This is a written theorem with exact symbolic replay, not yet a Lean-native proof.
