# Quadratic obstruction at order six, and the only possible superquadratic regime at higher orders

For a real \(p\)-stage explicit tableau (\(p\ge5\)), define
\[
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le p}|t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1|.
 \tag{1}
\]
Here no order condition is assumed exact.

**Theorem 1.** For \(p=6\), there is an absolute \(K_6>0\) such that
\[
                             \boxed{\delta M^2\ge K_6.}              \tag{2}
\]
Together with the companion exact-order-five family satisfying \(\delta=t,\ M=5/t+O(1)\), this narrows the six-stage optimal residual-decay exponent to \([1,2]\). Neither endpoint is here claimed sharp at order six.

**Theorem 2.** For each fixed \(p\ge5\), any sequence with \(\delta M^2\to0\) must have
\[
 |c_2|=O(\delta),\qquad
 M c_3^2\to0,\qquad M c_4^2\to0 .
 \tag{3}
\]
Thus, even for \(p\ge7\), a hypothetical superquadratic approximation must be in the small-second-abscissa regime. Its first four abscissae collapse to zero unusually fast. The all-tableau lower bound \(\delta M^{p-3}\ge K_p>0\) from the previous packet remains valid at these higher orders.

The proof does not change the ordinary stage minima, and the constants \(K_6,K_p\) are existential, not numerical. All claims are for exactly \(p\) stages at target order \(p\).

## 1. The leading-five reduction and its scalar identities

We use the scaled moments from the general \(p-3\) obstruction (source-hashed in the inputs). Put \(r=p-5\), and use the effective row
\[
 \boldsymbol\beta^T\coloneqq p!\,\mathbf b^T\!A^r
 \tag{4}
\]
supported on stages 1–5. Its evaluation on a tree of order \(n\le5\) is \(p!n!/((n+r)!\,t!)\) up to relative error \(\delta\).

Write
\[
\begin{gathered}
 \mathbf c=A\mathbf1,\quad C=\operatorname{diag}(\mathbf c),\quad\mathbf d=A\mathbf c,\quad
 u=c_2,\ v=c_3,\ k=c_4,\ w=c_5,\\
 B=\beta_5a_{54},\quad z=a_{43},\quad D=d_3=a_{32}u,\quad E=d_4=a_{42}u+zv,\\
 \mu=\boldsymbol\beta^T\!A\mathbf d,\qquad
 \chi=\boldsymbol\beta^T\!A^2\mathbf d=BzD .
\end{gathered}
\tag{5}
\]
In particular \(\chi\to1,\ \mu\to p\) as \(\delta\to0\); all factors of the chain \(\chi\), including \(u,B,z,D,\beta_5\), are eventually nonzero.

The scalar \(a\), vector \(\mathbf P\), and scalar \(U\) from that proof are
\[
 a\coloneqq\frac{\boldsymbol\beta^T\!A^2\mathbf c^2-u\mu}{\chi},\qquad
 \mathbf P\coloneqq\mathbf c^2-u\mathbf c-a\mathbf d,\qquad
 U\coloneqq\frac{\boldsymbol\beta^T\!A\mathbf P}{p}.
 \tag{6}
\]
Now regard \(\mathbf P\) as a full \(p\)-component vector. By upper-left triangular causality its first three coordinates still vanish. Thus
\[
 v(v-u)=aD,\qquad BP_4=pU,\qquad P_4=k(k-u)-aE .
 \tag{7}
\]
When evaluated by \(\boldsymbol\beta\), this is exactly the vector supported on the final two stages of its effective five-stage tableau.

The previously proved uniform estimates give
\[
\begin{aligned}
 a&=2-pu+O_p(\delta(1+|u|)),\qquad
 U=u+O_p(\delta(1+|u|)),\\
 (1-k)U&=O_p(\delta(1+|u|)),\qquad
 (1-w)U=O_p(\delta(1+|u|)).
\end{aligned}
\tag{8}
\]
They do not depend on the size of the effective weights or the stage abscissae. The exact support identities on the leading five stages are
\[
\begin{aligned}
 Bk(k-u)(k-v)
 &=\boldsymbol\beta^T\!A\mathbf c^3
   -(u+v)\boldsymbol\beta^T\!A\mathbf c^2
   +uv\boldsymbol\beta^T\mathbf d,\\
 BE(k-v)&=\boldsymbol\beta^T\!AC\mathbf d-v\mu,\\
 \boldsymbol\beta^T\!CA\mathbf d
    &=w\mu+(k-w)\beta_4\chi/B ,
\end{aligned}
\tag{9}
\]
where the moment targets on the first line are \(6,2p,p(p-1)\), on the second \(3,p\), and on the third \(4\) for its left side.

The previous proof established an important conditional exclusion: if
\[
 \delta\to0,\qquad
 \delta/|u|\to0,\qquad
 M|uB|/(1+|u|)\to0 ,
 \tag{10}
\]
then no such sequence exists. To recall the reasoning, (8) gives \(k,w\to1\). If \(u\to0\), (9), the chain relation, and \(M|uB|\to0\) first force \(B\to0\) and then \(v\to3/p,D\to9/(2p^2)\). But \(Bua_{42}=BE-\chi v/D\to-2p/3\), impossible. If \(u\) is bounded away from zero, (10) implies \(B\to0,|D|\to\infty\); (9) rules out diverging \(u\) and gives either \((u,v)\to(2/p,1)\) or \(u\to2/(p-1), |v|\to\infty\). In those two cases the square-moment identity for the leading-five two-stage support of \(\mathbf P\) has its left side tending to a nonzero number (divide by \(v\) in the latter case), and its right side tending to zero. The full proof, including this identity's nonzero-divisor checks and affine dependence on \(v\), is in the preceding packet. The only use of the previous product assumption \(\delta MN\to0\) in its Case B was to infer the last condition in (10).

We will prove that \(\delta M^2\to0\) and \(\delta/|u|\to0\) already imply all of (10), using the original weights rather than the size of \(\boldsymbol\beta\).

## 2. All abscissae from stage four onward tend to one in the large-ratio regime

Assume \(\delta\to0,\ \delta/|u|\to0\), and set
\[
 \tau\coloneqq\delta(1+|u|)/|u|\longrightarrow0 .
 \tag{11}
\]
We prove the stronger assertion
\[
                  c_j=1+O_p(\tau)\quad (4\le j\le p).
 \tag{12}
\]
For \(j=4,5\), this already follows from (8). The full assertion follows more naturally by working backwards from the last stage.

Fix \(j\in\{4,\ldots,p\}\), and put \(h=j-4,\ d=j-2,\ L=p-j+1=p-d-1\). The vector \(A^h\mathbf P\) is supported only on stages \(j,\ldots,p\). For \(0\le q\le L\) its moment
\(\mathbf b^T C^q A^h\mathbf P\) uses trees of order at most \(p\). Unary extension multiplies the tree factorial by the consecutive new orders; taking the rooted sum with \(q\) copies of the two-vertex chain (attaching \(q\) single leaves at the root) multiplies the factorial by \((n+q)/n\) for the original order \(n\). By these rules, the three summands of \(\mathbf P\) give
\[
 \frac{\mathbf b^T\!C^q A^h\mathbf P}{u}
  = \frac1{d!}\left(\frac{p}{d+q+1}-\frac d{d+q}\right)+O_p(\tau)
  =\frac1{d!}\int_0^1 x^{d+q-1}(p x-d)\,dx+O_p(\tau).
 \tag{13}
\]
The error is uniform in the observed coefficients: each individual moment has bounded target, and \(a-(2-pu)=O_p(\delta(1+|u|))\). Dividing the error by \(u\) is legitimate since \(\chi\ne0\); it costs exactly the factor in (11).

Suppose the assertion (12) is known for the stages strictly after \(j\) (there are none when \(j=p\)). The diagonal polynomial
\[
 f_j(C)\coloneqq\prod_{s=j+1}^{p}(c_s I-C)
 \tag{14}
\]
kills each of those later components, even if the clocks are repeated, and \(f_j(C)A^h\mathbf P\) is supported only at stage \(j\). Because each later \(c_s=1+O_p(\tau)\), the coefficients of \(f_j(x)\) differ from those of \((1-x)^{L-1}\) by \(O_p(\tau)\). Evaluate (13) with this polynomial:
\[
 \frac{\mathbf b^T\! f_j(C) A^h\mathbf P}{u}
  =\frac1{d!}\int_0^1 x^{d-1}(p x-d)(1-x)^{L-1}\,dx+O_p(\tau).
 \tag{15}
\]
The limiting integral is nonzero. Indeed, writing \(\operatorname{B}(d,\ell)=\int_0^1 x^{d-1}(1-x)^{\ell-1}\,dx\) for positive integers,
\[
 \int_0^1 x^{d-1}(p x-d)(1-x)^m\,dx
   =\operatorname{B}(d,m+1)d\left(\frac p{d+m+1}-1\right).
 \tag{16}
\]
For \(m=L-1\), \(d+m+1=p-1\), so this is positive. For \(m=L\), \(d+m+1=p\), so it is zero.

Consequently the moment in (15) divided by \(u\) stays bounded away from zero. By its stage-\(j\) support and another application of (13), now with \((1-C)f_j(C)\), we get
\[
\begin{aligned}
 (1-c_j)\frac{\mathbf b^T\! f_j(C) A^h\mathbf P}{u}
 &=\frac{\mathbf b^T\!(I-C)f_j(C) A^h\mathbf P}{u}\\
 &=\frac1{d!}\int_0^1 x^{d-1}(p x-d)(1-x)^L\,dx+O_p(\tau)
 =O_p(\tau).
\end{aligned}
\]
This proves \(c_j=1+O_p(\tau)\), completing the backwards induction. In particular the derivation never assumed a priori boundedness or distinctness of any tail abscissae. Nor did it divide by an individual difference of clocks.

## 3. Replace the effective weights by a polynomial row with small fourth coefficient

Define an alternative row, supported on the first five stages,
\[
 \boldsymbol\beta'{}^T\coloneqq
    \frac{p!}{r!}\,\mathbf b^T\!\prod_{s=6}^{p}(c_s I-C).
 \tag{17}
\]
For \(p=5\) this is just \(5!\,\mathbf b^T\). For \(p\ge6\) the product kills the remaining tail exactly. By (12), its polynomial coefficients are \(O_p(\tau)\)-close to those of \((1-x)^r\).

For a tree \(t\) of order \(n\le5\), the moment
\(\mathbf b^T C^q\boldsymbol\Phi_t(A)\), \(0\le q\le r\), has target \(n/((n+q)t!)\). Hence
\[
\begin{aligned}
 \frac{p!}{r!}\mathbf b^T\!(I-C)^r\boldsymbol\Phi_t(A)
 &=
 \frac{p!}{r!}\frac{n}{t!}\int_0^1 x^{n-1}(1-x)^r\,dx+O_p(\delta)\\
 &=\frac{p!\,n!}{(n+r)!\,t!}+O_p(\delta).
\end{aligned}
\tag{18}
\]
Thus the row (17) has the same effective-tree moment targets as \(\boldsymbol\beta\), with errors \(O_p(\tau)\). This argument uses only known bounded order moments, not bounds on individual entries of the tree vectors.

Let \(B'=\beta'_5a_{54}\). The chain moment \(\chi'=\boldsymbol\beta'{}^T A^2\mathbf d=B'zD\) tends to 1, so \(B'/B=\chi'/\chi\to1\). The last identity in (9), applied to \(\boldsymbol\beta'\), gives
\[
                \frac{(k-w)\beta'_4}{B'}\longrightarrow4-p\ne0 .
\]
Therefore \(B'=O_p(|k-w|\,|\beta'_4|)\). But (12) shows
\[
 |\beta'_4|=\frac{p!}{r!}|b_4|\prod_{s=6}^{p}|c_s-k|
                  =O_p(M\tau^r),\qquad |k-w|=O_p(\tau).
\]
We obtain the improved estimate
\[
 B=O_p(M\tau^{r+1}),\qquad
 \frac{M|uB|}{1+|u|}
               =O_p\bigl((\delta M^2)\tau^r\bigr).
 \tag{19}
\]
If \(\delta M^2\to0\), (19) supplies the last condition in (10), while its first two hypotheses already hold. The earlier conditional exclusion is applicable, so this regime is impossible.

This proves that any sequence violating a quadratic bound must have \(|u|/\delta\) bounded. Otherwise pass to a subsequence with \(|u|/\delta\to\infty\) and apply the above contradiction. The case \(\delta=0\) was already excluded by the ordinary stage barrier (or by (8)–(9) directly). We now analyze the forced small-\(u\) regime.

## 4. The small-second-abscissa regime

Assume \(\delta M^2\to0\), now with \(|u|=O(\delta)\). No additional assumption on \(p\ge5\) is used in this section. We have \(M^2|u|\to0,\ a\to2,\ U\to0\). Then
\[
 |D|\le M|u|=o(M^{-1}),\qquad
 |v|^2\le |u|^2+2|aD|=o(M^{-1})
 \tag{20}
\]
by the first identity of (7). Since \(|B|=\chi/(|zD|)\ge1/(2M|D|)\to\infty\), the first line of (9) forces \(k\to0\); its right side tends to 6 as \(u,v\to0\).

In fact \(Mk^2\to0\). If \(|k|\) is bounded by a constant times \(\max(|u|,|v|)\) on a subsequence, this follows from (20). Otherwise pass to a subsequence with \(|k|/\max(|u|,|v|)\to\infty\). Then \(Bk^3\to6\) from (9), and
\[
 \frac{E}{k^2}=\frac{1-u/k-pU/(Bk^2)}a\longrightarrow1/2 .
\]
Here \(pU/(Bk^2)=pUk/(Bk^3)\to0\). The chain and \(v(v-u)=aD\) give
\[
 zv=\frac{\chi a}{B(v-u)},\qquad
 \frac{zv(v-u)}{k^3}=\frac{\chi a}{Bk^3}\longrightarrow1/3.
\]
The divisions are legitimate for sufficiently late terms: \(aD\ne0\) implies both \(v\ne0\) and \(v-u\ne0\), and \(Bk^3\to6\) implies \(k\ne0\). Since \((v-u)/k\to0\), \(E/(zv)\to0\). The equality \(E-zv=a_{42}u\) now yields
\[
 |zv|\le2M|u|,\qquad
 |k|^3\le12M|u(v-u)|,\qquad
 (Mk^2)^{3/2}\le12(M^2|u|)(\sqrt M\,|v-u|)\to0 .
\]
Thus \(Mk^2\to0\) in all cases. This proves (3).

An additional consequence used below is
\[
       \frac{|B|}{M^{3/2}}\longrightarrow\infty .
 \tag{21}
\]
Indeed all three factors \(k,\ k-u,\ k-v\) in (9) are \(o(M^{-1/2})\), while their product times \(B\) tends to 6. In particular the product is nonzero eventually.

## 5. Order six: two surviving quadrature nodes give the final contradiction

Take \(p=6\), so \(\boldsymbol\beta^T=720\,\mathbf b^T A\) and let \(x=c_6\). A hypothetical sequence with \(\delta M^2\to0\) satisfies the conclusions of Section 4. A bounded \(M\) subsequence is impossible (the chain would give \(B\) bounded against \(|B|\to\infty\)); we may assume \(M\to\infty\).

The first four clocks contribute zero in the limit to \(\mathbf b^T\mathbf c^j\) for \(j=2,3,4,5\), because \(M c_i^2\to0\) for each such stage and \(c_i\to0\). Define the surviving moments
\[
 m_j\coloneqq b_5 w^j+b_6 x^j\quad(j=2,\ldots,5).
\]
By the ordinary order conditions,
\[
        (m_2,m_3,m_4,m_5)\longrightarrow(1/3,1/4,1/5,1/6).
 \tag{22}
\]
For the two possibly signed weights and arbitrary real nodes, the exact recurrence
\[
 m_{j+2}=(w+x)m_{j+1}-wx\,m_j
\]
holds. The two equations for \(j=2,3\) determine \(w+x,wx\) linearly. Their determinant \(m_2m_4-m_3^2\to1/240\ne0\) makes inversion valid eventually. Taking limits gives
\[
 w+x\to4/3,\qquad wx\to2/5.
 \tag{23}
\]
Thus the two clocks are bounded, bounded away from zero, and separated by a positive distance: they are roots of a quadratic whose limiting discriminant is \(8/45>0\) and constant term \(2/5\ne0\). Solving the two moment equations for \(m_2,m_3\) with this pair of nodes gives bounded \(b_5,b_6\) as well. This required no assumption on their signs and made no inference from an ill-conditioned approximate Vandermonde matrix.

Finally use the two original tall-tree moments
\(\mathbf b^T A^2\mathbf d\to1/120\) and \(\mathbf b^T C A^2\mathbf d\to1/144\).
The vector \(A^2\mathbf d\) is supported only on stages five and six. Its fifth component is
\[
                  a_{54}zD=\chi/\beta_5.
\]
Because \(B=\beta_5a_{54}\), (21) gives \(|\beta_5|\ge|B|/M\to\infty\). Thus the fifth component tends to zero. Its contributions to both moments vanish since \(b_5,w\) are bounded. Therefore
\[
 b_6(A^2\mathbf d)_6\longrightarrow1/120,\qquad
 b_6 x(A^2\mathbf d)_6\longrightarrow1/144,\qquad
 x\longrightarrow5/6 .
\]
But (23) implies that this limiting value must be a root of \(X^2-\tfrac43X+\tfrac25\), whereas
\[
              (5/6)^2-\tfrac43(5/6)+\tfrac25=-1/60\ne0 .
\]
Contradiction. Hence no real six-stage sequence has \(\delta M^2\to0\), proving (2).

The same small-\(u\) argument for \(p=5\) leaves only one tail node and gives the simpler moment contradiction already in the universal quadratic packet. For \(p\ge7\), the tail contains more than two nodes and (22)–(23) no longer determine them by the same argument. We leave those remaining small-\(u\) regimes open.

## Verification and scope

Run `python verify.py` (Python and SymPy) to verify extension and root-leaf factorials, the normalized tail-clock moments, the beta integrals and alternative row target, all constants in the two-node recurrence, and the exact support identities. The earlier source-hashed general packet supplies the independently checked square-moment exclusion (10).

An independent worker audited the tail-clock moment formula, polynomial masking and alternative row normalization, and the order-six two-node limit obstruction; these checks passed. This is a written real-coefficient proof with exact algebraic replay, not yet a Lean-native certificate. The bound (2) holds regardless of exact lower-order conditions, including in the exact-order-five subclass studied by the separate construction. It is a residual-size obstruction and not a bound on actual numerical errors for a given differential equation.
