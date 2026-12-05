# Bounded-coefficient compactness and quantitative approximate-order obstructions

**Results.** With real coefficients and a fixed number of stages, a coefficient cap makes residual minimization compact. Unattained limiting residual targets have a power-law approximation rate in that cap. We prove a quantitative version of the \(p+1\)-stage order barrier:

For every real explicit tableau with exactly \(p\ge5\) stages, write
\[
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le p}\left|t!\,\mathbf b^{\mathsf T}\!
          \boldsymbol\Phi_t(A)-1\right| .\tag{1}
\]
Then
\[
 \boxed{\displaystyle
 \delta M^{p-1}\ge
 \frac1{2000p^4\bigl(1+2p!+p!p^{p-5}\bigr)} .}\tag{2}
\]
For five stages a sharper explicit constant is
\[
 \boxed{\delta M^4\ge\frac1{40\,000\,000}.}\tag{3}
\]
Neither exponent nor constant is claimed sharp for the approximate ordinary-order problem. These are rigorous uniform bounds on **every** tableau, not a restricted design family. The inequalities also hold in ordered fields. They quantify a necessary growth of coefficients, not a universal floating-point error bound.

For the particular nonclosed four-stage exact-order-four target from the separate coalescing-stage study, we prove a sharp asymptotic \(M\delta\to5/4\) along optimally bounded approximations, and a sharp relative coefficient-conditioning product \(5/3\) for its order-two residual. This demonstrates why compactness and numerical conditioning must be considered together.

## 1. Five-stage approximate order: control the crucial basis

The goal is to show that small relative order residuals force the fourth and fifth abscissae near one, in a manner quantitatively incompatible with another order-five moment.

Take \(p=5\), let \(\mathbf c=A\mathbf1\), \(C=\operatorname{diag}(\mathbf c)\),
\(u=c_2=a_{21}\), \(\xi=|u|\), and set
\[
 B\coloneqq b_5a_{54},\qquad
 \chi\coloneqq B a_{43}a_{32}u=b^{\mathsf T}A^3\mathbf c .
 \tag{4}
\]
If \(\delta\ge 1/2\), (3) is immediate. Otherwise the chain condition gives \(\chi\ge1/240\). In particular its factors are nonzero and
\[
 \xi\ge\frac1{240M^4},\qquad
 \frac1{|Bu|}=\frac{|a_{43}a_{32}|}{\chi}\le240M^2.
 \tag{5}
\]
The second inequality is important: bounding the inverses of \(B\) and \(u\) separately would produce a much worse exponent. Define
\[
 \eta\coloneqq\delta M^4,\qquad
 \tau\coloneqq\delta(1+\xi^{-1})\le241\eta .\tag{6}
\]
To prove (3), suppose \(\eta<1/40\,000\,000\). Then \(\tau<1/10000\); we will keep all estimates explicit.

As in the exact order-five proof, use the rows \(L_0=\mathbf b^{\mathsf T}\!A\), \(L_1=\mathbf b^{\mathsf T}\!AC\). Instead of all three original vectors, use
\[
 \mathbf v\coloneqq\mathbf c^{\odot2}-u\mathbf c,\qquad
 \mathbf d\coloneqq A\mathbf c.
\]
Both vanish in coordinates one and two; both rows ignore the fifth coordinate. Write the moments
\[
 \begin{split}
 a&\coloneqq\mathbf b^{\mathsf T}\!A\mathbf c,&
 b'&\coloneqq\mathbf b^{\mathsf T}\!A\mathbf c^{\odot2},&
 d'&\coloneqq\mathbf b^{\mathsf T}\!A^2\mathbf c,\\
 e&\coloneqq\mathbf b^{\mathsf T}\!A\mathbf c^{\odot3},&
 f&\coloneqq\mathbf b^{\mathsf T}\!ACA\mathbf c.
 \end{split}
\]
Their target values are respectively \(1/6,1/12,1/24,1/20,1/40\), with relative errors at most \(\delta\). The matrix of the two rows on \(\mathbf v,\mathbf d\) is
\[
 K\coloneqq
 \begin{pmatrix}b'-ua&d'\\ e-ub'&f\end{pmatrix}.
\]
Its determinant at the target moments equals \(-u/1440\). A product of two quantities with relative errors at most \(\delta\le1/2\) differs from its target product by at most \(5\delta/2\) times that product. Therefore
\[
 \left|\det K+\frac u{1440}\right|
 \le\frac{\delta}{96}+\frac{55\delta\xi}{2880}
 \le\frac{55\tau\xi}{2880}.
\]
Our assumption implies \(|\det K|\ge\xi/2880\). Since the rows ignore coordinate five, this proves that the projections of \(\mathbf v,\mathbf d\) to coordinates three and four form a basis. In particular
\[
 \mathbf e_4=B(\beta\mathbf v+\gamma\mathbf d)+\zeta\mathbf e_5,
 \quad
 \beta=\frac{f-d'c_4}{\det K},\quad
 \gamma=\frac{(b'-ua)c_4-(e-ub')}{\det K}.
 \tag{7}
\]
Here \(K(\beta,\gamma)^{\mathsf T}=(1,c_4)^{\mathsf T}\) follows by applying \(L_0,L_1\) and dividing by \(B\). The moment bounds give
\[
 |\beta|\le\frac{108+180|c_4|}{\xi},\qquad
 |\gamma|\le\frac{216+360|c_4|}{\xi}+360+720|c_4| .
 \tag{8}
\]

## 2. Force two abscissae to be close to one

Introduce the rows used by the exact proof,
\[
 \mathbf g^{\mathsf T}\coloneqq
 \mathbf b^{\mathsf T}\!A(I-C)-2\mathbf b^{\mathsf T}\!A^2,\qquad
 \mathbf r^{\mathsf T}\coloneqq
 \mathbf b^{\mathsf T}\!A-\mathbf b^{\mathsf T}(I-C).
 \tag{9}
\]
Their relevant moment evaluations have target zero. The following bounds are direct sums of relative order-condition error bounds:
\[
\begin{array}{c|ccc}
 &\mathbf c&\mathbf c^{\odot2}&\mathbf d\\\hline
 |\mathbf g^{\mathsf T}(\cdot)|/\delta&1/3&1/6&1/12\\
 |\mathbf r^{\mathsf T}(\cdot)|/\delta&1&2/3&1/3
\end{array}
\quad
\begin{array}{c|cc}
 &\mathbf c^{\odot3}&C\mathbf d\\\hline
 |\mathbf r^{\mathsf T}(\cdot)|/\delta&1/2&1/4.
\end{array}\tag{10}
\]
When \(\delta=0\), the bounds mean the corresponding evaluations are zero, without division. For example,
\(\mathbf g^{\mathsf T}\mathbf c=bAc-bAc^2-2bA^2c\)
uses target values \(1/6-1/12-2/24=0\).
All other entries follow in exactly the same way.

By explicitness, \(g_5=0\), \(g_4=B(1-c_4)\). Apply (7), then use (8) and (10):
\[
 |1-c_4|
 \le\delta\left[\frac{36+60|c_4|}{\xi}+66+120|c_4|\right]
 \le\tau(66+120|c_4|).
\]
Since \(\tau<1/10000\), this first implies \(|c_4|<2\) by the triangle inequality, and so
\[
 |1-c_4|\le306\tau,\qquad
 |\beta|\le468/\xi,\quad |\gamma|\le936/\xi+1800. \tag{11}
\]

Next \(r_4=B-b_4(1-c_4)\). Using **the coupled chain bound** in (5),
\[
 \left|\frac{r_4}{B}-1\right|
 \le306\delta\,\frac{|b_4|(1+\xi)}{|Bu|}
 \le146880\,\eta<\frac12.
 \tag{12}
\]
Thus \(|r_4/B|\ge1/2\), irrespective of how small \(B\) is.

The row \(\mathbf r^{\mathsf T}(C-c_5I)\) ignores the fifth coordinate. Applying it to (7) gives
\[
 (c_4-c_5)\frac{r_4}{B}
 =\beta\,\mathbf r^{\mathsf T}(C-c_5I)\mathbf v+
   \gamma\,\mathbf r^{\mathsf T}(C-c_5I)\mathbf d .
\]
Since \(\mathbf v=\mathbf c^{\odot2}-u\mathbf c\), use (10)--(12):
\[
\begin{split}
 |c_4-c_5|
 &\le2\delta\left[
 \frac{468}{\xi}\left(\frac12+\frac{2\xi}3+
                    |c_5|\left(\frac23+\xi\right)\right)
 +\left(\frac{936}{\xi}+1800\right)
       \left(\frac14+\frac{|c_5|}3\right)\right]\\
 &\le\tau(1524+2136|c_5|).
\end{split}
\]
Because \(|c_4|<2\) and \(\tau<1/10000\), this implies \(|c_5|<3\). Consequently
\[
 |c_4-c_5|\le7932\tau,\qquad |1-c_5|\le8238\tau .
 \tag{13}
\]

## 3. The contradiction, without additional coefficient powers

The final weight vector \(A^2\mathbf c\) is supported only at stages four and five. Its fourth entry is \(a_{43}a_{32}u\). Put \(m=\mathbf b^{\mathsf T}\!A^2\mathbf c\); we have \(|m|\le1/16\). Crucially, the full expression at the last stage need never be bounded separately. By this support,
\[
 \mathbf b^{\mathsf T}(I-C)A^2\mathbf c
 =(1-c_5)m+(c_5-c_4)b_4a_{43}a_{32}u .
 \tag{14}
\]
Use (13), (6) and \(\xi\le M\):
\[
 \begin{split}
 \left|\mathbf b^{\mathsf T}(I-C)A^2\mathbf c\right|
 &\le(8238/16)\tau+
       7932\,\delta(1+\xi)|b_4a_{43}a_{32}|\\
 &\le\left(8238\cdot241/16+15864\right)\eta\\
 &=\frac{1119591}{8}\eta<\frac1{240}.
 \end{split}
\]
On the other hand the order-four and order-five weights
\(\mathbf b^{\mathsf T}\!A^2\mathbf c,\mathbf b^{\mathsf T}\!CA^2\mathbf c\)
have target \(1/24,1/30\). Their difference has magnitude at least
\[
 \frac1{120}-\delta\left(\frac1{24}+\frac1{30}\right)\ge \frac1{240}
\]
because \(\delta<1/18\). Contradiction. This proves (3).

The cancellation in (14), and the coupled inverse in (5), are essential for the exponent four. A direct bound on every large intermediate coefficient or on the basis inverse separately can easily introduce many unnecessary powers of \(M\).

## 4. The same quantitative obstruction for every \(p\ge5\)

Take exactly \(p\) stages. Define the row and constants
\[
 \Lambda\coloneqq p!\,\mathbf b^{\mathsf T}\!A^{p-5},\qquad
 H_p\coloneqq1+2p!,\qquad K_p\coloneqq p!p^{p-5}.
\]
This row is supported on the first five stages. On those stages all subsequent applications of \(A\) and \(C\) are the usual ones. The scaled extended-tree targets for moments of the base vectors are as follows: extending a tree of order \(n\) by \(p-5\) unary roots multiplies its factorial by \((n+p-5)!/n!\).

| Expression paired with \(\Lambda\) | Target |
|--|--:|
| \(\mathbf c\) | \(p(p-1)(p-2)\) |
| \(\mathbf c^{\odot2}\) | \(2p(p-1)\) |
| \(A\mathbf c\) | \(p(p-1)\) |
| \(\mathbf c^{\odot3}\) | \(6p\) |
| \(CA\mathbf c\) | \(3p\) |
| \(A\mathbf c^{\odot2}\) | \(2p\) |
| \(A^2\mathbf c\) | \(p\) |
| \(\mathbf c^{\odot4}\) | 24 |
| \(C^2A\mathbf c\) | 12 |
| \(A\mathbf c^{\odot3}\) | 6 |
| \(ACA\mathbf c\) | 3 |
| \(A^2\mathbf c^{\odot2}\) | 2 |
| \(CA^2\mathbf c\) | 4 |
| \(A^3\mathbf c\) | 1 |

Each target has relative error at most \(\delta\). Write now \(B=\Lambda_5 a_{54}\), \(u=a_{21}\), \(\xi=|u|\). The scaled chain is
\(\Lambda(A^3\mathbf c)=p!b_p a_{p,p-1}\cdots a_{21}\ge1/2\)
when \(\delta\le1/2\). Therefore \(1/|Bu|\le2M^2\) and \(\xi\ge1/(2p! M^{p-1})\). Counting at most \(p^{p-5}\) path terms in \(\Lambda_4\) gives \(|\Lambda_4|\le K_p M^{p-4}\).

Define \(\eta=\delta M^{p-1}\), \(\tau=\delta(1+1/\xi)\le H_p\eta\). Suppose \(\eta<1/[2000p^4(H_p+K_p)]\). This implies \(\delta<1/18\) and \(\tau<1/(1000p^3)\).

For completeness, the following are the quantitative substitutions in the five-stage argument; they involve only the displayed moments. Use the two rows \(\Lambda A,\Lambda AC\), the same vectors \(\mathbf v,\mathbf d\), and the matrix \(K\) of (7) with \(a,b',d',e,f\) now the corresponding paired moments. Their target values are \(p(p-1),2p,p,6,3\). The determinant has target \(-up(p-3)\); its error is bounded by
\[
 (5\delta/2)\,p\bigl[12+\xi(5p-3)\bigr].
\]
Our bound on \(\tau\) makes \(|\det K|\ge\xi p(p-3)/2\). The expansion (7) again holds in the first five coordinates. Its normalized coefficients satisfy
\[
 |\beta|\le2(1+|c_4|)/\xi,\qquad
 |\gamma|\le(3/\xi+6)(1+|c_4|),
\]
by the target-moment bounds and \(p\ge5\).

Use the weighted rows
\[
 \mathbf g^{\mathsf T}\coloneqq\Lambda A(I-C)-(p-3)\Lambda A^2,\qquad
 \mathbf r^{\mathsf T}\coloneqq(p-4)\Lambda A-\Lambda(I-C).
\]
Their evaluations in (10) now have the following upper bounds after division by \(\delta\):
\[
\begin{array}{c|ccc}
 &\mathbf c&\mathbf c^{\odot2}&\mathbf d\\\hline
 \mathbf g&2p^2&4p&2p\\
 \mathbf r&2p^3&4p^2&2p^2
\end{array}
\qquad
\begin{array}{c|cc}
 &\mathbf c^{\odot3}&C\mathbf d\\\hline
 \mathbf r&12p&6p .
\end{array}
\]
These are sums of the target values with absolute coefficients; each target combination vanishes.

Repeating the application of \(\mathbf g\) to (7), use \(g_4=B(1-c_4)\) and \(g_5=0\) to obtain
\[
 |1-c_4|\le\tau\,7p^2(1+|c_4|).
\]
This implies \(|c_4|<2\), then \(|1-c_4|\le21p^2\tau\), \(|\beta|\le6/\xi,\ |\gamma|\le9/\xi+18\). Next \(r_4=(p-4)B-\Lambda_4(1-c_4)\) gives
\[
 \left|r_4/B-(p-4)\right|
 \le21p^2\delta\,\frac{|\Lambda_4|(1+\xi)}{|Bu|}
 \le84p^2 K_p\eta<(p-4)/2.
\]
Applying \(\mathbf r^{\mathsf T}(C-c_5I)\) to (7) gives
\[
 |c_4-c_5|\le\tau(92p^2+40p^3|c_5|)
 \le100p^3\tau(1+|c_5|).
\]
Since \(\tau<1/(1000p^3)\), we have \(|c_5|<3\), \(|c_4-c_5|\le400p^3\tau\), and \(|1-c_5|\le405p^3\tau\).

Finally equation (14) holds with \(\Lambda\) in place of \(\mathbf b^{\mathsf T}\) and \(\Lambda_4\) in place of \(b_4\). The target of its left-hand side is \(p-4\), so its magnitude is at least \((p-4)/2\ge1/2\). But \(|m|\le3p/2\), and the two terms of (14) have sum bounded by
\[
 (608p^4 H_p+800p^3 K_p)\eta<1/2,
\]
by the assumed bound on \(\eta\). Contradiction proves (2). The symbolic replay verifies every moment formula, cancellation, determinant identity and the polynomial inequalities used uniformly for \(p\ge5\).

If there are fewer than \(p\) stages, the chain weight is zero so \(\delta\ge1\) regardless of coefficient magnitude. The nontrivial regime of arbitrary approximation without exact attainability begins at \(s=p\).

## 5. Compactness and the exact asymptotic exponent

Fix the number of stages, finitely many target elementary weights, and optionally a semialgebraic constraint set of tableaux (e.g. exact lower-order conditions). For a closed such constraint set (strict exclusions such as a nonzero diagonal need a separate lower cap or closure treatment), the minimum of the maximum of finitely many absolute residuals under \(M\le R\) is attained whenever that cap is feasible. This follows from compactness of the closed coefficient box and continuity of the polynomial elementary weights. Equivalently, any approximating sequence with bounded coefficients has a convergent subsequence whose limit attains the target. No unattained target can be approached at bounded coefficient cap.

Let \(\delta_*(R)\) denote this minimum for all sufficiently large feasible \(R\). If the target is in the closure but unattained, then \(\delta_*(R)>0\) for every finite \(R\) and \(\delta_*(R)\to0\). There is always an exact asymptotic power law
\[
 \delta_*(R)\sim cR^{-\alpha}\quad(R\to\infty),
 \qquad c>0,\quad \alpha\in\mathbb Q_{>0}. \tag{15}
\]
For clarity, this is a statement about the true constrained optimum, not an assertion that a particular parametrized sequence is optimal.

Here is an elementary dominant-balance proof once semialgebraicity is available. The graph of \(\delta_*\) is semialgebraic by real quantifier elimination: it is defined by the existence of a feasible attaining tableau and the universal inequality against every feasible tableau. It is eventually continuous, by the one-variable semialgebraic monotonicity/cell decomposition theorem. A graph of a function has empty planar interior. In a quantifier-free sign description of that graph, at any point where none of its finitely many nonzero polynomials vanish, the signs persist on a neighborhood and the entire neighborhood would belong to the graph. Hence a nonzero product polynomial vanishes on the graph.

Set \(t=1/R,\ y(t)=\delta_*(1/t)\), and substitute into that polynomial, clearing powers of \(t\). We have \(P(t,y(t))=0\), with \(P\) a nonzero polynomial and \(y(t)>0\), \(y(t)\to0\). Among the finitely many monomials of \(P\), a largest in absolute value must be cancelled by the sum of the others; at least one other term has comparable magnitude (up to a factor depending only on their number). For sufficiently small \(t\), comparable distinct monomials cannot have the same \(y\)-exponent. Thus \(\log y(t)/\log t\) lies within \(O(1/|\log t|)\) of one of finitely many rational slopes given by two monomial exponents. Continuity on a sufficiently small interval forces it to remain near a single such slope \(\alpha\). Since \(y(t)\to0\), \(\alpha>0\), and \(z(t)=y(t)/t^\alpha\) is bounded above and away from zero. Divide the polynomial by the smallest power \(t^{i+\alpha j}\) among its monomials. Every limit point of \(z(t)\) is a positive root of the nonzero leading polynomial in \(z\). There are finitely many such roots; continuity forces \(z(t)\) to converge to one of them. This proves (15). Equivalent norms on the finite coefficient space preserve the exponent, although the leading constant may change.

For the ordinary-order \(p\)-stage problem, the separately proved clustered-node interpolation constructions show that exact order \(p\) lies in the closure. The improved construction uses \(r=p-3\) coalescing nodes followed by three fixed tail nodes and gives
\(\delta=O(\varepsilon)\), \(M=O(\varepsilon^{-(2^{p-4}-1)})\).
Combined with (2), (15) yields the rigorous exponent bracket
\[
 \frac1{2^{p-4}-1}\le\alpha_p\le p-1 .\tag{16}
\]
In particular \(1\le\alpha_5\le4\). The improved-tail replay additionally obtains \(\delta=(4/11)\varepsilon+O(\varepsilon^2)\) and \(M=(7/54)\varepsilon^{-1}+O(1)\) for its five-stage specialization, giving its attained product limit \(14/297\). This is an upper asymptote for the best achievable error at a large cap, not a matching exponent theorem. The optimal exponent remains undetermined, not merely the leading constant.

### Independent audit of the improved construction

The separate improved-tail proof uses \(r=p-3\) clustered nodes \(0,\varepsilon^{2^{r-2}},\ldots,\varepsilon\), and
\[
 u_*=\frac{(r+1)^2}{(r+2)(r+3)},\qquad
 v_*=\frac{r+1}{r+3},\qquad 1 .
\]
Each stage integrates its earlier derivative interpolant, and the output integrates the interpolant through all \(p\) nodes. The clustered part converges coefficientwise to the exact Taylor polynomial of each tree slope through degree \(r-1\): earlier derivative errors are \(O(c_j^j)\), while their interpolation coefficient amplification has denominator of order \(c_j^{j-1}\prod_{k>j}c_k\); the power-of-two exponents leave a factor \(O(\varepsilon)\). For a fixed tree, its exact test-equation slope is a monomial of degree \(|t|-1\), which gives the same convergence for exact sampled slopes.

At the limit, the \(u_*\) stage derivative is exact through grade \(r+1\), and the \(v_*,1\) derivatives are exact through \(r+2\). At grade \(r+3\) only unary extensions of a grade-\(r+2\) child can introduce a new error at those two tail stages. The ordinary interpolation remainder at \(v_*\) vanishes one further degree because \(\int_0^{v_*}x^r(x-u_*)\,dx=0\); the output weight of \(u_*\) vanishes because \(\int_0^1x^r(x-v_*)(x-1)\,dx=0\). The other output weights obey \(\beta_{v_*}v_*^{r+1}=\beta_1\), and the corresponding stage coefficients are \(a_{v_*,u_*}=v_*^{r+1}/((r+1)u_*^r)\), \(a_{1,u_*}=-1/((r+1)u_*^r)\), so their remaining errors cancel. The symbolic replay independently checks all these Hermite-integral identities.

Thus every target tree through order \(p\) is matched in the rational coefficientwise limit. Because the finitely many weight functions are rational in \(\varepsilon\) with removable limits, their discrepancies are \(O(\varepsilon)\). The largest possible cluster-denominator exponent is \(2^{r-1}-1\): for a nonorigin cluster node \(j\ge2\) it is at most \(j\,2^{r-j}-1\le2^{r-1}-1\). The same bound holds for the origin. All stage and output coefficients therefore obey the claimed uniform growth bound. This independently verifies the improved exponent in (16) without rerunning the other worker's full tree enumeration.

## 6. A sharp coefficient/conditioning trade-off for the coalescing target

The earlier exact-order-four coalescing family has four-stage tableau
\[
 \begin{array}{c|rrrr}
 0\\
 t&t\\
 1/2&1/2-1/(8t)&1/(8t)\\
 1&1/(2t)-1&-1/(2t)&2\\\hline
 &1/6&0&2/3&1/6
 \end{array},\qquad t>0 .
 \tag{17}
\]
All its elementary weights have a finite limit as \(t\to0\); that limiting target has order four, but its grade-five weights cannot be matched by any four-stage tableau. Let \(\delta\) in this section mean the maximum of the **factorial-cleared discrepancies from this target** over the nine grade-five trees, restricting candidate tableaux to order exactly four.

Use the already proved unconditional ERK4 residual identities. For any candidate let \(u=c_2,v=c_3\). The two residuals for \(A^2\mathbf c^{\odot2}\) and \(ACA\mathbf c\) are \((5u-2)/2,(5v-3)/3\). At the target they have values \(-1,-1/6\). Thus \(\delta\ge(5/2)|u|\), and \(\delta\to0\) forces \((u,v)\to(0,1/2)\).

The generic reconstruction formulas are valid throughout a punctured neighborhood of that limit: \(u\ne0\) by the order-four chain, distinct nodes, and nonzero denominators. They imply
\[
 u a_{32}\to1/8,\quad u a_{31}\to-1/8,\quad
 u a_{42}\to-1/2,\quad u a_{41}\to1/2,\qquad
 b_3\to2/3,\ b_4\to1/6 .\tag{18}
\]
For example \(u a_{42}=(A\mathbf c)_4-a_{43}v\), and the reconstruction gives \((A\mathbf c)_4\to1/2,\ a_{43}\to2\). These limits are ordinary evaluations of rational functions with their removable factors canceled. The symbolic replay verifies every listed limit.

Since \(M\ge|a_{42}|\), every sequence approaching the target satisfies
\[
 \liminf_{\delta\downarrow0} \delta M\ge\frac54 .
 \tag{19}
\]
Conversely for (17), the only nonzero grade-five relative discrepancies from the target are \(5t/2\) and \(-5t/8\); for \(0<t\le1/4\), \(M=1/(2t)\). Hence \(\delta M=5/4\) exactly. This proves the sharp minimum-cap asymptotic
\[
 \delta_*(M)\sim\frac{5}{4M}.
 \tag{20}
\]
It is a property of the entire order-four variety near this target, not just one choice of parametrization.

More importantly, here one can prove an **observable coefficient-conditioning penalty**, not merely divergence of a raw coefficient norm. Independently perturb each nonzero \(a_{ij}\) by a relative amount of magnitude at most \(\epsilon\), leaving \(\mathbf b\) fixed. The worst possible change in the factorial-cleared order-two residual, \(2\mathbf b^{\mathsf T}A\mathbf1-1\), is exactly \(\epsilon\kappa\), with
\[
 \kappa\coloneqq2\sum_{i,j}|b_i a_{ij}|.
\]
This is an exact worst-case relative coefficient perturbation calculation because that order condition is linear in \(A\).

Equation (18) forces \(|u|\kappa\to2/3\) for every target-approaching sequence. Indeed the third and fourth rows contribute respectively \((2/3)(1/4)\) and \((1/6)(1)\) before multiplying by two. The second row contributes zero in the scaled limit, since \(u b_2\to0\); the first is empty. Therefore
\[
 \liminf_{\delta\downarrow0}\delta\kappa\ge5/3 .
\]
In (17), \(\kappa=2/(3t)-1/3\), so its product with \(\delta\) attains the limit exactly. For the explicit robust objective
\(\max(\delta,\epsilon\kappa)\), minimizing over all four-stage order-four approximations to this target gives a sharp combined asymptotic \(\sqrt{(5/3)\epsilon}\) as \(\epsilon\to0\): the product bound supplies the lower bound, and choose \(t\sim\sqrt{4\epsilon/15}\) in (17) for the upper bound. This is a deterministic adversarial coefficient-perturbation result, **not** a lower bound on actual nearest-even coefficient rounding or on every ODE solve. Exact dyadic arithmetic and correlations can avoid worst-case perturbations.

The near-order interpolation family has large signed output weights instead: its coefficient \(b_1\) grows as a negative power of the clustering scale. The worst-case consistency error under independent relative perturbations to the output weights is exactly \(\epsilon\sum_i|b_i|\). Balancing this with the \(O(t)\) approximation gives another natural regularization consideration, though other order conditions and arithmetic may be worse. In contrast, the coalescing target above has bounded output weights and its unavoidable penalty occurs in the stage coefficients.

## 7. Do not identify a coefficient cap with every conditioning score

A simple counterexample shows why the preceding observable penalty matters. With two stages, take \(a_{21}=M,\ b_2=M^{-2},\ b_1=1-M^{-2}\), \(M\ge1\). The elementary weights through grade three are respectively \(1,M^{-1},1,0\) (leaf, two-vertex chain, three-vertex bush, three-vertex chain). Their limit is unattainable by any two-stage tableau: a zero weight \(b_2a_{21}\) with finite real coefficients forces \(b_2a_{21}^2=0\). Yet all coefficients are nonnegative, so every absolute tree monomial sum through grade three equals the bounded exact weight. The relative componentwise condition numbers of these finitely many moment polynomials are bounded as well, since every derivative-times-coefficient is bounded by the degree times that monomial mass.

This is a nonclosed target, not the exact order-two or order-three flow. It shows that exploding individual coefficients need not force every finite-grade conditioning measure to diverge. Bounded coefficient norms supply compactness automatically; bounded selected arithmetic/relative-moment scores may not. To claim a numerical trade-off for a particular target one must establish a conditioning penalty such as the order-two calculation in Section 6, not infer it solely from noncompactness.

## Replay

The independent exact rational/symbolic replay requires only Python and SymPy:

    python verify.py > verify.txt

The proofs above supply the inequalities for all real tableaux, and the script checks the moment formulas, row cancellations, determinant identities, constants, sharp coalescing family and limiting coefficient/conditioning values, and the improved-tail integral identities. The earlier approximate-order/coalescing proofs and their extensive finite tree evaluations are not copied here. No Lean formalization or alteration of exact stage-count bounds is claimed.
