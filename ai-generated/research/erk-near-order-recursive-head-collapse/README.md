# Recursive coefficient-cap obstruction by longer head collapse

For any real \(p\)-stage explicit tableau, let \(M\) be the maximum of 1 and the absolute values of its tableau coefficients and weights, and let \(\delta\) be the maximum of \(|t!\mathbf b^T\boldsymbol\Phi_t(A)-1|\) over \(|t|\le p\). These quantities are as in the previous tiny-second-abscissa obstruction. No lower-order conditions are assumed exact.

**Theorem.** For the following orders, there is a positive constant \(K_p\), independent of the tableau, such that \(\delta M^\gamma\ge K_p\) with the indicated rational exponent.

| \(p\) | \(\gamma\) (exact) | Approximate | Prior general bound \((8p-15)/15\) |
|---:|---:|---:|---:|
| 8 | 59/21 | 2.809524 | 3.266667 |
| 9 | 23/7 | 3.285714 | 3.800000 |
| 10 | 559/141 | 3.964539 | 4.333333 |
| 11 | 211/47 | 4.489362 | 4.866667 |
| 12 | 577/111 | 5.198198 | 5.400000 |
| 13 | 157/27 | 5.814815 | 5.933333 |
| 14 | 6155/957 | 6.431557 | 6.466667 |

The first two rows also follow from their separate proofs; the other five improve the general exponent. At orders 15–20 the previous \((8p-15)/15\) estimate remains the stronger certified result. These rational exponents are sufficient obstructions, not claimed optimal. In particular, this theorem does not change any ordinary exact-order stage minimum.

The proof gives a reusable head-collapse and tail-mask criterion, rather than five separate analyses.

## 1. Projecting to progressively longer prefixes

Here is the general criterion. Fix \(p\ge8\), a real \(\gamma\ge2\), an integer \(m\) with \(5\le m\le p-2\), and let
\[
 s\coloneqq(\gamma-1)/2,\qquad
 L\coloneqq p-m,\qquad a\coloneqq2m-p+1 .
 \tag{1}
\]
Require \(a\ge1\). Define a list of real exponents by the elementary recurrence
\[
 r_4\coloneqq s,\qquad
 r_j\coloneqq\min\left\{r_{j-1},
          \frac{3s-j+4}{j-1},
          r_{j-1}+\frac{3s-p+3}{j-1}\right\}
                 \quad (5\le j\le m).
 \tag{2}
\]

**Sufficient criterion.** If
\[
                     a r_m\ge1,\qquad
                     a r_{m-1}\ge2,\qquad
                     3s\ge m-3 ,                                 \tag{3}
\]
then \(\delta M^\gamma\ge K>0\) uniformly over all real \(p\)-stage explicit tableaux, for a constant depending only on the fixed \(p,\gamma,m\).

To prove it, suppose there were a sequence with \(\delta M^\gamma\to0\). Use the earlier all-\(p\) tail theorem to force \(|c_2|=O(\delta)\), since \(\gamma\ge2\). The refined tiny-\(u\) estimate from the preceding packet then gives
\[
 R_4\coloneqq\max_{1\le i\le4}|c_i|=o(M^{-s}),\qquad
 |B|/M^{3s}\longrightarrow\infty ,
 \tag{4}
\]
where \(B\) is the fourth terminal coefficient of the effective row \(p!\mathbf b^TA^{p-4}\). (It is the previous packet's \(B=\beta_5 a_{54}\) for \(\boldsymbol\beta^T=p!\mathbf b^TA^{p-5}\).) Here \(M\to\infty\), since a bounded subsequence would limit to a forbidden order-\(p\), \(p\)-stage tableau.

For each \(j\) from 4 to \(m\), use the effective row
\[
                  \boldsymbol\beta^{(j)T}\coloneqq
                           p!\,\mathbf b^T A^{p-j}.               \tag{5}
\]
It is supported on stages 1 through \(j\), and each coefficient has magnitude \(O_p(M^{p-j+1})\) by counting paths of length \(p-j\). Its terminal coefficient is
\[
       \beta^{(j)}_j=p!b_p\,a_{p,p-1}a_{p-1,p-2}\cdots a_{j+1,j}.
\]
There is only this one decreasing path from \(p\) to \(j\) with length \(p-j\). As \(B=\beta^{(4)}_4\), it follows that
\[
 B=\beta^{(j)}_j \prod_{i=4}^{j-1}a_{i+1,i},\qquad
 |\beta^{(j)}_j|/M^{3s-j+4}\longrightarrow\infty .
 \tag{6}
\]
All these coefficients are nonzero eventually, by the full chain moment
\(p!\mathbf b^TA^{p-1}\mathbf1\to1\).

For the tree of order \(j\) with \(j-1\) leaves, extension by \(p-j\) unary roots gives
\(\boldsymbol\beta^{(j)T}\mathbf c^{j-1}\to(j-1)!\).
In particular its moment is bounded. Suppose \(R_{j-1}
=\max_{i<j}|c_i|=o(M^{-r_{j-1}})\). Isolating the terminal term of this bounded moment gives
\[
\begin{aligned}
 |\beta^{(j)}_j c_j^{j-1}|
 &\le O_p(1)+O_p(M^{p-j+1})\,R_{j-1}^{j-1}\\
 &=O_p(M^{\max(0,p-j+1-(j-1)r_{j-1})}).
\end{aligned}
\]
By (6),
\[
 |c_j|=o\!\left(M^{-\frac{3s-j+4-\max(0,p-j+1-(j-1)r_{j-1})}{j-1}}\right).
\]
Combining this with the earlier clocks gives exactly (2); induction from (4) proves
\[
                R_j=\max_{i\le j}|c_i|=o(M^{-r_j})
                            \quad(4\le j\le m).                  \tag{7}
\]
The estimate allows arbitrary repeated, zero, negative or unbounded clocks during the induction; it only uses the moments and caps. If a rate is negative, the little-\(o\) estimate is simply an upper bound on growth, not an assertion of collapse.

Under the first two conditions in (3), (7) implies
\[
             M R_m^a\to0,\qquad M^2 R_{m-1}^a\to0 .              \tag{8}
\]

## 2. Collapse of the first surviving chain component

Let \(\mathbf d=A\mathbf c\) and
\[
 \mathbf W\coloneqq A^{m-2}\mathbf d,\qquad
 \chi\coloneqq p!\,\mathbf b^T A^{p-3}\mathbf d\to1 .
\]
The vector \(\mathbf W\) is the weight vector of the order-\((m+1)\) chain, supported on stages \(m+1,\ldots,p\). Its predecessor \(A^{m-3}\mathbf d\), supported on stages \(m,\ldots,p\), has only the \(m\)-th coordinate visible to \(\boldsymbol\beta^{(m)}\); hence that coordinate equals \(\chi/\beta^{(m)}_m\). Therefore
\[
 W_{m+1}=a_{m+1,m}\chi/\beta^{(m)}_m,\qquad
 |W_{m+1}|=o(M^{m-3-3s})\to0                                  \tag{9}
\]
by (6) and the last condition of (3). The chain makes \(W_{m+1}\ne0\) eventually.

This is the component whose vanishing is incompatible with the surviving tail moments.

## 3. A positive shifted Hankel form on precisely the surviving stages

By (8), moments of degrees \(q=a,\ldots,p-1\) receive no surviving contribution from stages 1 through \(m\). Thus
\[
              \sum_{i=m+1}^{p}b_i c_i^q\longrightarrow1/(q+1).
 \tag{10}
\]
There are exactly \(L=p-m\) surviving stages and \(p-a=2L-1\) such moments. The \(L\times L\) Hankel matrix of these moments converges to the positive-definite Gram matrix of polynomials of degree at most \(L-1\) with weight \(x^a\,dx\) on \([0,1]\). As shown in the earlier packet's positive Hankel fact, the square Vandermonde decomposition then implies distinct nonzero tail nodes and positive adjusted weights
\[
                       \mu_i\coloneqq b_i c_i^a>0
                              \quad(m+1\le i\le p).
\]
In particular these adjusted weights are bounded above by their sum. This does not require or assert positivity of \(b_i\) before knowing the signs of the clocks when \(a\) is odd.

Let \(t=c_{m+1}\). Take the polynomial \(f(x)=\prod_{i=m+2}^{p}(x-c_i)\) of degree \(L-1\), and normalize its coefficient vector to Euclidean norm one, writing \(\widehat f\). The positive Hankel lower bound gives
\[
                            \mu_{m+1}\widehat f(t)^2\ge\lambda>0.  \tag{11}
\]

The order-\((m+1)\) chain defect \(m!\mathbf W-\mathbf c^m\) has moments with \(C^q\), \(0\le q\le L-1\), whose targets vanish: both terms have target \(1/(m+1+q)\). These moments fit within order \(p\) since \(m+1+L-1=p\). After pairing with \(\mathbf b^T\widehat f(C)\), the later stages vanish by construction and the first \(m\) stages vanish in the limit by (8), since the chain is zero there and \(m-a=L-1\ge1\). Hence
\[
                      b_{m+1}\widehat f(t)(m!W_{m+1}-t^m)\to0 .   \tag{12}
\]

If \(|t|\ge\epsilon>0\) on a subsequence, the ratio \((m!W_{m+1}-t^m)/t^m\to-1\) by (9). The normalized polynomial satisfies
\(|\widehat f(t)|\le C_\epsilon |t|^{L-1}\): its coefficient norm is one and its degree is \(L-1\). Consequently
\[
 |b_{m+1}\widehat f(t)t^m|
 =\mu_{m+1}|\widehat f(t)|\,|t|^{m-a}
 \ge\lambda |t|^{L-1}/|\widehat f(t)|
 \ge\lambda/C_\epsilon>0 .
\]
This contradicts (12), proving \(t\to0\). Also \(\mu_{m+1}\) is bounded away from zero, since \(\widehat f(t)\) remains bounded in (11).

Remove this one small node from (10). The remaining \(L-1\) nodes have moments of degrees \(a+1,\ldots,p-1\) converging to \(1/(q+1)\) (the omitted contribution is \(\mu_{m+1}t^{q-a}\to0\)). The number is exactly \(2L-2\), twice their number. By the node recovery fact in the preceding packet these nodes converge, up to permutation, to the simple interior roots of a degree-\((L-1)\) monic orthogonal polynomial in weight \(x^{a+1}\,dx\), with positive weights bounded above and below. In particular all are bounded, bounded away from zero, and separated.

This makes \(\widehat f(t)\) bounded away from zero. Equation (12), with \(b_{m+1} t^m=\mu_{m+1} t^{L-1}\to0\), gives \(b_{m+1} W_{m+1}\to0\). Therefore
\[
                           W_{m+1}/t^a\longrightarrow0            \tag{13}
\]
because \(\mu_{m+1}\) is bounded away from zero.

## 4. A final masked stage moment

The next chain vector \(\mathbf X=A\mathbf W=A^{m-1}\mathbf d\) has order \(m+2\) and is supported on stages \(m+2,\ldots,p\). Its moments with \(C^q,\ 0\le q\le L-2\), match the targets of \(\mathbf c^{m+1}/(m+1)!\). The first \(m+1\) contributions of those powers vanish by (8) and \(\mu_{m+1}t^{m+1+q-a}\to0\). Inverting the bounded Vandermonde system on the \(L-1\) recovered nodes yields
\[
 X_{m+2}-c_{m+2}^{m+1}/(m+1)!\longrightarrow0.
\]
Thus \(|X_{m+2}|\) has a positive lower bound. Since \(X_{m+2}=a_{m+2,m+1}W_{m+1}\), (13) implies
\[
                  |a_{m+2,m+1}t^a|\longrightarrow\infty .
\]
But the other terms in \((A\mathbf c^a)_{m+2}\) are bounded by \(m M R_m^a\to0\), so \(|(A\mathbf c^a)_{m+2}|\to\infty\).

Pair \(A\mathbf c^a\) with the row \(\mathbf b^T h(C)\), where \(h\) is the monic polynomial with roots all tail nodes other than \(c_{m+2}\) (including \(t\)). Its degree is \(L-1\). All needed moments are bounded: the order of \(A\mathbf c^a\) is \(a+2\), so even with \(L-1\) more leaves the order is \(a+L+1=m+2\le p\). Its coefficients are bounded and its value at \(c_{m+2}\) is bounded away from zero, because the recovered nodes are separated/positive and \(t\to0\). The early stages contribute at most \(O_p(M^2 R_{m-1}^a)\to0\) by (8), since each stage up to \(m\) depends only on earlier clocks up to \(m-1\). All other tail stages vanish by the mask. Thus the bounded masked moment forces \(b_{m+2}(A\mathbf c^a)_{m+2}\) bounded. The corresponding weight is bounded below by a positive constant, contrary to its divergence.

This proves the general criterion. In particular, no sign assumption on the original coefficients was used; the square Vandermonde form certifies positivity only where there are precisely enough surviving moments.

## 5. Exact rational instances

Take \(m=\lfloor p/2\rfloor+1\) for \(p=8,\ldots,14\), hence \(a=3\) for even \(p\), \(a=2\) for odd \(p\). The recurrence (2) gives the following exact values (the last two columns of tests must be at least 1 and 2 respectively):

| \(p\) | \(m\) | \(a\) | \(s\) | \(a r_m\) | \(a r_{m-1}\) |
|---:|---:|---:|---:|---:|---:|
| 8 | 5 | 3 | 19/21 | 1 | 19/7 |
| 9 | 5 | 2 | 8/7 | 1 | 16/7 |
| 10 | 6 | 3 | 209/141 | 1 | 119/47 |
| 11 | 6 | 2 | 82/47 | 1 | 99/47 |
| 12 | 7 | 3 | 233/111 | 1 | 87/37 |
| 13 | 7 | 2 | 65/27 | 29/27 | 2 |
| 14 | 8 | 3 | 2599/957 | 1 | 709/319 |

Every row also satisfies \(3s\ge m-3\). The script computes these with exact fractions and verifies the moment-order budgets, the terminal path product, the shifted moment matrices and recovery polynomials, and the chain/root-leaf terms. The resulting exponents \(\gamma=1+2s\) give the theorem's table.

The choice of \(m,\gamma\) is a sufficient exact certificate, not an empirical fit or a guarantee of optimality. Other proof techniques could give smaller exponents. The previous general obstruction remains sharper than the instances of this criterion currently tested at orders 15–20.

Reproduce with `python verify.py` (Python and SymPy). This packet is a compact written proof with exact arithmetic replay, depending only on the earlier source-hashed general tail and tiny-\(u\) proofs. An independent worker audited the effective row/terminal path scaling, the recurrence including potentially negative rates, both chain-mask order budgets, the vanishing early linear contribution, and independently reproduced all seven exact rational rows. It is not yet a Lean formalization.
