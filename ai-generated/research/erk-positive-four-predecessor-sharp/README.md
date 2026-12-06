# A sharp positive-coefficient four-predecessor ERK order bound

Status: independently peer-audited mathematical proof and exact rational replay; not a Lean proof. The peer audit independently expanded the polynomial in SymPy and verified each rectangle by direct affine substitution, reproducing the same 40 leaves, depth 8, and minimum coefficient.

**Theorem.** An explicit Runge–Kutta tableau over an ordered field, with nonnegative entries of both \(A\) and \(\mathbf b\) and at most four nonzero entries per row of \(A\), has order at most thirteen. Together with the independent positive Jacobi-mixture construction, the ceiling is attained over every real closed field (in particular, over \(\mathbb R\)). Attainment over every ordered field at order thirteen is not asserted by this proof.

The upper bound requires a finite rational polynomial certificate. It does not require bounded abscissae, algebraic coefficients, approximation, or floating-point optimization. There is no restriction on the number of stages.

## 1. Reduction to positive quadratures

Suppose that the tableau satisfies the order-fourteen conditions, and write \(\mathbf c=A\mathbf 1\), \(C=\operatorname{diag}(\mathbf c)\). Powers of vectors below are entrywise. The order conditions give
\[
 \mathbf b^\top\left(A\mathbf c^j-\frac{\mathbf c^{j+1}}{j+1}\right)^{\odot 2}=0
 \qquad(0\le j\le5).
 \tag{1}
\]
Indeed, the three expanded terms are the elementary weights of rooted trees of order \(2j+3\), with respective values \(1/[(2j+3)(j+1)^2]\), \(1/[(2j+3)(j+1)]\), and \(1/(2j+3)\), before inserting the displayed scalar multipliers. Nonnegative output weights imply that the vector inside the square vanishes on every stage with \(b_i>0\).

Since \(A\ge0\), all \(c_i\ge0\); if \(c_i=0\), its entire row is zero. At each stage \(i\) with \(b_i,c_i>0\), introduce the local probability quadrature
\[
 Q_i f\coloneqq \sum_{\ell<i}\frac{a_{i\ell}}{c_i} f(c_\ell/c_i).
 \tag{2}
\]
By (1), it is exact through degree five for the uniform functional \(I(f)\coloneqq\int_0^1 f(X)\,dX\). Here and below the polynomial integral is understood coefficientwise over the ordered field. The quadrature has at most four distinct nodes, after merging equal nodes and omitting zero weights.

Moreover, the order conditions show that the mixture of these quadratures with weights \(14b_i c_i^{13}\) is exactly uniform through degree twelve:
\[
 \sum_i 14 b_i c_i^{13}=1,\qquad
 \sum_{i:\ b_i,c_i>0}14 b_i c_i^{13}Q_i(X^r)
   =14\mathbf b^\top\! C^{12-r} A\mathbf c^r=\frac1{r+1}
   \quad(0\le r\le12).
 \tag{3}
\]
For the second identity the tree has order fourteen and factorial \(14(r+1)\). Zero-clock rows contribute zero, including at \(r=12\). Thus it suffices to rule out this positive mixture of four-node quadratures.

## 2. The local squared orthogonal-polynomial norms

Use \(Y=X-1/2\) and the monic centered Legendre polynomials \(G_j\). Their squared uniform norms \(h_j=I(G_j^2)\) and recurrence are
\[
 G_0=1,\quad G_1=Y,\quad G_{j+1}=YG_j-\beta_jG_{j-1},
 \qquad h_0=1,\quad \beta_j=\frac{h_j}{h_{j-1}}
                  =\frac{j^2}{4(4j^2-1)}.
 \tag{4}
\]
These rational identities also hold over every ordered field; they follow by the shifted Rodrigues formula and coefficientwise polynomial integration.

Consider any local positive quadrature \(Q\) as in (2), exact through degree five. The four functions \(G_0,G_1,G_2,G_3\) are pairwise \(Q\)-orthogonal, and the first three have their uniform norms. Put
\[
 z\coloneqq \frac{Q(G_3^2)}{h_2}\ge0.
 \tag{5}
\]
If \(z>0\), these four functions are independent and hence span the space of functions on the at-most-four-node support. Multiplication by \(Y\) is self-adjoint for the inner product \(Q(fg)\). Since \(YG_j\) has degree at most two when \(j\le1\), \(YG_3\) is orthogonal to \(G_0,G_1\). Its coefficient at \(G_2\) is \(Q(G_3YG_2)/h_2=z\), by (4). Hence for some \(s\) in the coefficient field
\[
                    YG_3=sG_3+zG_2
 \tag{6}
\]
as functions on the support. If \(z=0\), positivity implies that \(G_3\) vanishes there, so (6) holds with \(s=0\). In neither case do we divide by a clock difference or require the nodes to be interior.

For brevity in the following polynomial calculation set
\[
 (\eta,\rho,B,C_0,D,E)\coloneqq(\beta_1,\beta_2,\beta_3,\beta_4,\beta_5,\beta_6),
 \quad t\coloneqq s^2,\qquad y\coloneqq z-B.
 \tag{7}
\]
By (4) and (6), on the support,
\[
 \begin{aligned}
 G_4&=sG_3+yG_2,\\
 G_5&=(t+y-C_0)G_3+szG_2+\rho yG_1,\\
 G_6&=s(t+2z-B-C_0-D)G_3
       +[z(t+y-C_0)+y(\rho-D)]G_2
       +\rho szG_1+\rho\eta yG_0.
 \end{aligned}
 \tag{8}
\]
Consequently the local squared norms, divided by \(h_2\), are
\[
 \begin{array}{ll}
 Q(G_3^2)/h_2=z,&
 Q(G_4^2)/h_2=zt+y^2,\\[2pt]
 Q(G_5^2)/h_2=z(t+y-C_0)^2+tz^2+\rho y^2,&\\[2pt]
 Q(G_6^2)/h_2=
 zt(t+2z-B-C_0-D)^2+[z(t+y-C_0)+y(\rho-D)]^2
 +\rho tz^2+\rho\eta y^2.&
 \end{array}
 \tag{9}
\]
This uses only orthogonality, including the \(z=0\) case.

## 3. A local strict inequality excludes the mixture

Define the relative squared norms \(r_j\coloneqq Q(G_j^2)/h_j\) for \(3\le j\le6\). We claim
\[
                     r_6>\frac12r_5+\frac14r_4+\frac14r_3.
 \tag{10}
\]
By (9), the difference is the polynomial \(P(z,t)\) of bidegree \((4,3)\) obtained by dividing the four expressions by \(BC_0DE\), \(BC_0D\), \(BC_0\), and \(B\), respectively, and subtracting with the displayed multipliers. All its nonzero coefficients \(p_{ij}=[z^it^j]P\) are as follows.
\[
\begin{array}{c|r@{\qquad}c|r}
(i,j)&p_{ij}&(i,j)&p_{ij}\\\hline
(0,0)&15779/25000&(1,0)&-1161559/22500\\
(1,1)&1326969/500&(1,2)&-637098/25\\
(1,3)&308308/5&(2,0)&785813/500\\
(2,1)&-1602986/25&(2,2)&308308\\
(3,0)&-1294678/75&(3,1)&1849848/5\\
(4,0)&308308/5&&
\end{array}
\tag{11}
\]
The companion exact-arithmetic certificate verifies \(P>0\) on the full quadrant \(z,t\ge0\) as follows.

* The two polynomials \(P(z+1/8,t)\) and \(P(z,t+1/2)\) have nonnegative coefficients and positive constant terms. This covers both unbounded parts of the quadrant.
* On the remaining rectangle \(0\le z\le1/8,\ 0\le t\le1/2\), set \(x=8z\), \(v=2t\). In the tensor Bernstein basis of bidegree \((4,3)\) the initial coefficients are the rational numbers
\[
 B_{ij}=\sum_{a=0}^{i}\sum_{b=0}^{j}
       p_{ab}\,8^{-a}2^{-b}
       \frac{\binom ia\binom jb}{\binom4a\binom3b}.
 \tag{12}
\]
Bisect any rectangle whose Bernstein coefficients are not all strictly positive, alternately in the \(x\) and \(v\) directions starting with \(x\). Midpoint Bernstein subdivision is exact repeated averaging of the adjacent coefficients. The calculation terminates with forty rectangles, at maximum depth eight. The smallest coefficient among the final rectangles is \(34135789/58982400000>0\).

The last assertion is a finite rational certificate, replayed in `verify.js`; it also checks (9)–(12) and both unbounded strips directly. Each Bernstein basis polynomial is nonnegative on its rectangle and the basis polynomials sum to one. The same calculation therefore proves strict positivity throughout the rectangle over any ordered field. This proves (10).

Finally, (3) implies that the weighted average of \(r_j\) equals one for each \(3\le j\le6\), since \(G_j^2\) has degree at most twelve. But averaging (10) would give \(1>1/2+1/4+1/4=1\). This contradiction proves the theorem.
