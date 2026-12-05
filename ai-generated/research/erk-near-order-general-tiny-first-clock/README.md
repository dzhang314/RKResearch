# An improved general approximate-order exponent, with stronger bounds at orders eight and nine

For a real \(p\)-stage explicit Runge–Kutta tableau define the coefficient size and relative order residual
\[
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le p}|t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1|.
 \tag{1}
\]
No lower order is assumed exact.

**Theorem.** For every fixed \(p\ge6\) there exists \(K_p>0\), independent of the tableau, such that
\[
                    \boxed{\delta M^{(8p-15)/15}\ge K_p .}        \tag{2}
\]
For \(p=8,9\) respectively, there are stronger bounds
\[
          \boxed{\delta M^{59/21}\ge K'_8,\qquad
                 \delta M^{23/7}\ge K'_9,\qquad K'_8,K'_9>0.}       \tag{3}
\]
The universal quadratic obstruction for \(p=5,6,7\) remains stronger than (2). In particular the certified upper bounds furnished by these packets on the optimal relative-residual decay exponent \(\alpha_p\) are
\[
 \alpha_p\le
 \begin{cases}
 2 &p=5,6,7,\\
 59/21 &p=8,\\
 23/7 &p=9,\\
 (8p-15)/15 &p\ge10 .
 \end{cases}
\]
Only \(\alpha_5=2\) is known sharp here. The preceding lower obstruction was \(p-3\); (2) reduces it for every \(p\ge8\). These are necessary bounds for approximation with exactly \(p\) stages, not ordinary exact-order stage bounds or a claim that these approximation rates are achievable. All constants are existential.

## 1. The forced small second abscissa, with a quantitative collapse rate

We use the preceding general scaled-moment theorem and the tail-clock theorem (source-hashed). The latter excluded the regime \(\delta/|c_2|\to0\) whenever \(\delta M^2\to0\), and hence forced \(|c_2|=O(\delta)\).

We will suppose, successively, that \(\delta M^\gamma\to0\) for various fixed \(\gamma\ge2\), and derive contradictions. Since \(M\ge1\), this always implies \(\delta M^2\to0\). The second abscissa satisfies \( |u|=O(\delta)=o(M^{-\gamma})\), where \(u=c_2\). Bounded \(M\) is impossible by compactness and the ordinary order barrier, so \(M\to\infty\).

Recall the leading-five effective row and its variables:
\[
\begin{gathered}
 \boldsymbol\beta^T\coloneqq p!\,\mathbf b^T\!A^{p-5},\qquad
 \mathbf c=A\mathbf1,\quad C=\operatorname{diag}(\mathbf c),\quad
 \mathbf d=A\mathbf c,\\
 u=c_2,\ v=c_3,\ k=c_4,\ w=c_5,\quad
 B=\beta_5 a_{54},\ z=a_{43},\ D=a_{32}u,\ E=d_4,\quad
 \chi=\boldsymbol\beta^T\!A^2\mathbf d=BzD\to1,\\
 a=\frac{\boldsymbol\beta^T\!A^2\mathbf c^2-u\,\boldsymbol\beta^T\!A\mathbf d}{\chi},
 \quad \mathbf P=\mathbf c^2-u\mathbf c-a\mathbf d,\quad
 U=\boldsymbol\beta^T\!A\mathbf P/p .
\end{gathered}
\tag{4}
\]
All chain factors are eventually nonzero. The earlier exact support identities and estimates yield
\[
\begin{gathered}
 a\to2,\quad U=O_p(\delta),\quad v(v-u)=aD,\quad
 B[k(k-u)-aE]=pU,\quad E=a_{42}u+zv,\\
 Bk(k-u)(k-v)\to6,\qquad
 \boldsymbol\beta^T\!CA\mathbf d
        =w\,\boldsymbol\beta^T\!A\mathbf d+(k-w)\beta_4\chi/B.
\end{gathered}
\tag{5}
\]
For fixed \(p\), each \(|\beta_i|\le N\coloneqq p! p^{p-5} M^{p-4}\). Its support is confined to the first five stages. Its moment targets include
\[
 \boldsymbol\beta^T\mathbf c^4\to24,\quad
 \boldsymbol\beta^T\!A\mathbf d\to p,\quad
 \boldsymbol\beta^T\!CA\mathbf d\to4 .
 \tag{6}
\]

We first sharpen the collapse rate of the first four clocks. Since \(|D|\le M|u|=o(M^{-(\gamma-1)})\), the exact identity \(v(v-u)=aD\) gives \(v^2\le u^2+2|aD|=o(M^{-(\gamma-1)})\); hence \(v=o(M^{-(\gamma-1)/2})\). The chain relation implies \(|B|>\!1/(2M|D|)\to\infty\), as \(\gamma\ge2\). The fifth identity in (5) implies \(k\to0\).

If \(|k|/\max(|u|,|v|)\) remains bounded on a subsequence, \(k=o(M^{-(\gamma-1)/2})\) there. Otherwise take a subsequence where that ratio tends to infinity. Then, exactly as in the universal tail-collapse proof,
\[
 Bk^3\to6,\quad
 E/k^2\to1/2,\quad
 zv=\chi a/[B(v-u)],\quad
 zv(v-u)/k^3\to1/3 .
\]
So \(E/(zv)\to0\); from \(E-zv=a_{42}u\) it follows that
\[
 |k|^3\le12M|u(v-u)|=o(M^{-3(\gamma-1)/2}).
\]
All divisions are legitimate eventually since \(aD\ne0\) and \(Bk^3\to6\). The two types of subsequences prove \(k=o(M^{-(\gamma-1)/2})\) in general. Thus
\[
 R\coloneqq\max(|u|,|v|,|k|)
             =o(M^{-(\gamma-1)/2}),\qquad
 |B|/M^{3(\gamma-1)/2}\longrightarrow\infty.
 \tag{7}
\]
The second conclusion follows from \(Bk(k-u)(k-v)\to6\) since the three factors are all \(o(M^{-(\gamma-1)/2})\).

This proof did not need the effective weight cap \(N\) to force the head collapse. We will use \(N\) only to control its remaining moments.

## 2. A general contradiction using the effective fifth-stage moment

Take \(\gamma=(8p-15)/15\), \(p\ge6\). Then \(\gamma>2\), and elementary exponent identities give
\[
 e\coloneqq3(\gamma-1)/2=(4p-15)/5>1,\qquad
 2(\gamma-1)-(p-4)=p/15>0.
 \tag{8}
\]
Therefore \(NR^4\to0\) in (7). Since \(\boldsymbol\beta\) is supported on the first five stages, (6) implies
\[
                           \beta_5 w^4\longrightarrow24.           \tag{9}
\]
Also \(|\beta_5|\ge|B|/M\to\infty\) by (7). Thus \(w\to0\) and, for a constant depending only on \(p\),
\[
                           |w|\le C_p(M/|B|)^{1/4}.
 \tag{10}
\]
The support identity on the last line of (5), together with (6) and \(w\to0\), gives \((k-w)\beta_4\chi/B\to4\ne0\). Hence
\[
 |B|\le C_p N(|k|+|w|).
\]
The \(k\) term is negligible relative to \(B\): by (7)–(8),
\[
 N|k|=o(M^{p-4-(\gamma-1)/2})=o(M^e)=o(|B|).
\]
It follows that \(|B|\le C'_p N |w|\) eventually. Using (10), this implies
\[
 |B|^{5/4}\le C''_p N M^{1/4},\qquad
 |B|=O_p(M^{(4p-15)/5}).
\]
This contradicts \(|B|/M^e\to\infty\) in (7)–(8), proving (2).

The proof includes all signed weights and degenerate or unbounded abscissae; in particular (9) forced the fifth clock to zero without any distinctness assumption.

## 3. Two useful moment-matrix facts for a small surviving tail

For the improved bounds at orders eight and nine, we use a weaker consequence of the bounded moment \(\boldsymbol\beta^T\mathbf c^4\) than (9). If \(\gamma\le(p-2)/2\), put \(s=(\gamma-1)/2\). From (6)–(7) and the effective weight cap \(N=O_p(M^{p-4})\),
\[
 |\beta_5 w^4|\le C_p+3N R^4,\qquad
 |\beta_5|/M^{3s-1}\to\infty .
\]
In our two special cases \(p-4-4s>0\) and \(3s-1>0\), so
\[
 w^4=o(M^{p-3-7s}).
 \tag{11}
\]
The chain vector
\[
 \mathbf V\coloneqq A^2\mathbf d,\qquad
 \mathbf W\coloneqq A^3\mathbf d
\]
satisfies \(V_i=0\) for \(i\le4,\ V_5=\chi/\beta_5\), and \(W_i=0\) for \(i\le5,\ W_6=a_{65}V_5\). In both special cases \(3s-1>1\), hence
\[
 |W_6|\le M|\chi/\beta_5|\longrightarrow0 .                         \tag{12}
\]
These hold without sign assumptions or without requiring the first four effective contributions to \(\boldsymbol\beta^T\mathbf c^4\) to vanish.

We record two elementary facts about a surviving tail of exactly \(L\) real nodes \(\xi_i\) with possibly signed weights \(\lambda_i\). Suppose its power moments
\[
 m_j=\sum_{i=1}^L\lambda_i \xi_i^j\longrightarrow1/(j+1),
                \qquad j=a,a+1,\ldots
\]
for a fixed nonnegative integer \(a\). In our applications \(a=2,3,4\).

**Positive Hankel fact.** If the \(2L-1\) moments \(m_a,\ldots,m_{a+2L-2}\) converge as indicated, their \(L\times L\) Hankel matrix converges to the positive-definite Gram matrix of polynomials of degree at most \(L-1\) in the weight \(x^a\,dx\) on \([0,1]\). Thus its decomposition by the \(L\) Vandermonde columns forces distinct nodes and positive adjusted weights \(\lambda_i\xi_i^a\) eventually. The same matrix gives a uniform quadratic lower bound on the moment of a square of any normalized polynomial of degree at most \(L-1\).

**Node recovery fact.** If one further moment \(m_{a+2L-1}\) converges, the monic polynomial with roots \(\xi_i\) has its other coefficients determined by \(L\) linear recurrence equations in these moments, with the positive-definite Hankel matrix as coefficient matrix. Its coefficients converge to those of the monic degree-\(L\) polynomial orthogonal to all degrees \(<L\) in the weight \(x^a\,dx\) on \([0,1]\). This limiting polynomial has \(L\) simple roots in \((0,1)\): otherwise the product of its linear factors at its interior sign-change roots would have degree smaller than \(L\), and multiplication by that product would make the polynomial of constant nonzero sign almost everywhere, contradicting orthogonality. Thus the nodes are uniformly bounded, bounded away from zero, and mutually separated. Inverting the first \(L\) moment equations gives bounded weights, and the positive-definite Hankel matrix with this bounded Vandermonde inverse implies each adjusted weight is bounded below by a positive constant. In particular the original weights are positive and bounded away from zero for these positive nodes.

Both arguments apply to the current tableaux without assuming a priori boundedness, separation, or positive weights. They apply also if the assignment of limiting nodes to stage indices varies, by taking a subsequence if necessary.

## 4. Order eight: use the cubic shifted moments

Take \(p=8,\gamma=59/21\), hence \(s=19/21,\ 3s-1=12/7,\ p-4-4s=8/21\). By (11) we have \(w=o(M^{-1/3})\). Thus
\[
                   M|c_i|^3\to0\quad(1\le i\le5).
 \tag{13}
\]
The first five contributions to moments \(\mathbf b^T\mathbf c^j\) vanish for \(j=3,\ldots,7\), leaving the last three nodes \(x=c_6,y=c_7,z=c_8\). The five surviving shifted moments have the positive Hankel property with \(L=3,a=3\). Therefore \(\mu_i=b_i c_i^3>0\) for \(i=6,7,8\). These adjusted weights are bounded above by their sum. Note that this does not assert \(b_i>0\) for a negative clock.

Let \(\widehat f\) be \(f(t)=(t-y)(t-z)\) divided by the Euclidean norm of its coefficient vector. The positive Hankel property gives \(\mu_6\widehat f(x)^2\ge\lambda>0\). The chain defect \(120\mathbf W-\mathbf c^5\) has moments with \(C^q\) of target zero for \(q=0,1,2\) (order at most eight). Pair it with \(\mathbf b^T\widehat f(C)\); later stages vanish by the mask, earlier ones by (13) and the support of \(\mathbf W\). Thus
\[
 b_6\widehat f(x)(120W_6-x^5)\to0 .                                 \tag{14}
\]
If \(|x|\ge\epsilon>0\) on a subsequence, the ratio \((120W_6-x^5)/x^5\to-1\) by (12), whereas
\[
 |b_6\widehat f(x)x^5|
   =\mu_6|\widehat f(x)|x^2
   \ge\lambda x^2/|\widehat f(x)|\ge\lambda/C_\epsilon>0 ,
\]
using \(|\widehat f(x)|\le\sqrt{1+x^2+x^4}\le C_\epsilon x^2\). This contradiction forces \(x\to0\), and \(\mu_6\) is bounded away from zero because \(\widehat f(x)\) is bounded.

The remaining two nodes \(y,z\) now have their moments of degrees 4 through 7 converging to \(1/(j+1)\); the sixth-stage contribution \(\mu_6 x^{j-3}\to0\). Node recovery with \(L=2,a=4\) gives bounded positive separated nodes and weights bounded above and below. In particular \(\widehat f(x)\) is bounded away from zero. Equation (14) and \(b_6x^5=\mu_6 x^2\to0\) yield \(b_6W_6\to0\), hence
\[
                             W_6/x^3\to0 .                        \tag{15}
\]
The next chain \(\mathbf X\coloneqq A\mathbf W=A^4\mathbf d\) is supported on stages seven and eight. Its two moments with \(C^q,\ q=0,1\), have the same targets as \(\mathbf c^6/720\) (order at most eight). The first six contributions to these power moments vanish by (13) and \(\mu_6x^{q+3}\to0\). Bounded two-node inversion gives \(X_7-y^6/720\to0\), with \(|X_7|\) bounded below. Since \(X_7=a_{76}W_6\), (15) forces \(|a_{76}x^3|\to\infty\). Then
\[
 (A\mathbf c^3)_7=a_{76}x^3+\sum_{i=1}^5a_{7i}c_i^3
\]
diverges in magnitude by (13).

This is impossible, as the following separate masked moment shows without a positivity assumption on \(b_6\). Pair \(A\mathbf c^3\) with
\(\mathbf b^T(C-wI)(C-xI)(C-zI)\). This polynomial mask has degree three; its moments use order at most eight because \(A\mathbf c^3\) has tree order five. The mask coefficients are bounded and its value at \(y\) is bounded away from zero, since \(w,x\to0\) and \(y,z\) have positive separated limits. It kills stages five, six and eight. At earlier stages, \(|(A\mathbf c^3)_i|\le3 M R^3\), so even multiplying by the weight cap gives \(O(M^2 R^3)=o(1)\) because \(3s=19/7>2\). Hence the bounded masked moment forces \(b_7(A\mathbf c^3)_7\) bounded. The weight \(b_7\) has a positive lower bound, contradiction.

Thus no sequence can have \(\delta M^{59/21}\to0\), proving the order-eight inequality in (3).


## 5. Order nine: positivity and one more collapsed node

For \(p=9,\gamma=23/7\), we have \(s=8/7\) and \(p-3-7s=-2\). Equation (11) gives \(w=o(M^{-1/2})\), hence \(M c_i^2\to0\) for \(i\le5\). The surviving tail has four nodes \(c_6,\ldots,c_9\). The seven moments of degrees 2 through 8 converge as in Section 3 with \(L=4,a=2\). Thus \(\mu_i=b_i c_i^2>0\), and all four tail weights are positive. Let \(t=c_6\), and let \(\widehat f\) be the polynomial
\[
 f(x)=\prod_{i=7}^9(x-c_i)
\]
divided by the Euclidean norm of its coefficient vector. The positive Hankel fact gives \(\mu_6\widehat f(t)^2\ge\lambda>0\) eventually.

The chain defect \(120\mathbf W-\mathbf c^5\) has moments with \(C^q\) of target zero for \(0\le q\le3\), all at order at most nine. Pair it with \(\mathbf b^T\widehat f(C)\); the later stages vanish by the polynomial mask and the earlier ones by the collapse of the first five clocks and the support of \(\mathbf W\). We get
\[
 b_6\widehat f(t)(120W_6-t^5)\longrightarrow0 .
 \tag{16}
\]
If \(|t|\ge\epsilon>0\) along a subsequence, the ratio \((120W_6-t^5)/t^5\) tends to \(-1\) by (12). The degree-three normalized polynomial satisfies \(|\widehat f(t)|\le(1+t^2+t^4+t^6)^{1/2}\le C_\epsilon |t|^3\). Thus
\[
 |b_6\widehat f(t)t^5|
    =\mu_6|\widehat f(t)||t|^3
    \ge\lambda |t|^3/|\widehat f(t)|\ge\lambda/C_\epsilon>0 ,
\]
contrary to (16). So \(t\to0\) and \(\mu_6\) remains bounded away from zero, because \(\widehat f(t)\) is bounded. The adjusted weights are bounded above by their sum.

It follows that the three remaining nodes satisfy the node recovery fact with \(L=3,a=3\): the sixth-stage contribution to moments of degrees 3 through 8 is \(\mu_6 t^{j-2}\to0\), and the first five contributions vanish by the collapse of the first five clocks. Thus \(c_7,c_8,c_9\) are positive, bounded away from zero, bounded and separated, with positive weights bounded above and below. In particular \(\widehat f(t)\) is now bounded away from zero. From (16) and \(b_6 t^5=\mu_6 t^3\to0\) we get \(b_6 W_6\to0\), hence
\[
                          W_6/t^2\longrightarrow0 .                \tag{17}
\]
Both components and denominators here are nonzero eventually by positivity and the chain.

The vector \(\mathbf X\coloneqq A\mathbf W=A^4\mathbf d\) is an order-seven chain, supported on stages 7–9. Its three moments with \(C^q,\ q=0,1,2\), have the same targets as \(\mathbf c^6/720\). The first six terms of these power moments vanish by the collapse of the first five clocks and \(\mu_6 t^{4+q}\to0\). Vandermonde inversion as above gives \(X_7-c_7^6/720\to0\), hence \(|X_7|\) has a positive lower bound. Since \(X_7=a_{76}W_6\), (17) gives \(|a_{76}|t^2\to\infty\).

The seventh stage value of \(A\mathbf c^2\) is \(a_{76}t^2+\sum_{i\le5}a_{7i}c_i^2\). The latter sum vanishes by the collapse of the first five clocks, so its magnitude diverges. This contradicts the bounded order-seven square moment \(\mathbf b^T(A\mathbf c^2)^2\to1/63\): the last four weights are positive and \(b_7\) is bounded below. The first five contributions to this square moment vanish, because each such row depends only on the first four clocks, and
\[
 |(A\mathbf c^2)_i|\le4 M R^2=o(M^{-9/7})\quad(i\le5)
\]
by (7) with \(\gamma=23/7\). Even signed weights of magnitude at most \(M\) have no surviving contribution from these squares. Contradiction, proving \(\delta M^{23/7}\ge K'_9>0\).

## Verification and limits

The companion `verify.py` checks the exact exponent inequalities, tree factorial targets, and the relevant Hankel matrices, recovery polynomials, and support identities at orders eight and nine. The all-tableau lower bounds follow from the limit proofs above, not those finite checks. A separate worker audited the general scaling contradiction, the signed-node moment arguments, and the longer-prefix recurrence whose independently checked order-eight and order-nine instances also give the strengthened exponents (3). These are written mathematical proofs over the reals with exact replay, not yet Lean-native certificates.

For \(p\ge10\), the simple collapse through stage five leaves too many tail nodes for the available power moments to force positivity or determine every node by the argument in Sections 3–5. We therefore keep the general bound (2) there. In particular the proof does not assume positivity of weights at any stage where the number of moment-matrix columns would not justify it.
