# The small-second-clock obstruction via reversed Newton interpolation

For a real explicit \(p\)-stage RK tableau let
\[
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le p}|t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1| .
\]
No lower-order condition is required to hold exactly.

**Lemma (small second clock).** For every fixed \(p\ge5\) and \(L>0\), there exists \(K_{p,L}>0\) such that
\[
             |c_2|\le L\delta\quad\Longrightarrow\quad\delta M\ge K_{p,L}.
\]
Equivalently no sequence of these tableaux satisfies \(\delta M\to0\) and \(|c_2|=O(\delta)\).

The central ingredient is a uniform collapse lemma. If the second clock is at most of the size of the residual, then all stages collapse whenever \(\delta M\to0\). Newton interpolation relates two adjacent effective rows without dividing by uncontrolled clock separations. This is a component of the companion universal linear obstruction, not a weaker separate exponent result.

## 1. Statement and initial five-stage head

Write \(\mathbf c=A\mathbf1\), \(C=\operatorname{diag}(\mathbf c)\), \(\mathbf d=A\mathbf c\). For each \(m\le p\), define the effective weight row
\[
                      \boldsymbol\beta_m^T\coloneqq p!\,\mathbf b^T A^{p-m}.
\tag{2}
\]
It is supported only on the first \(m\) stages, and \(\boldsymbol\beta_m^T=\boldsymbol\beta_{m+1}^T A\) when \(m<p\).

Unary extension of trees shows that for a tree \(t\) of order \(n\le m\), its effective moment is
\[
 \boldsymbol\beta_m^T\boldsymbol\Phi_t(A)
     =\frac{p!\,n!}{(n+p-m)!\,t!}(1+O(\delta)).
\tag{3}
\]
In particular the top ordinary clock moment \(\boldsymbol\beta_m^T\mathbf c^{m-1}\to(m-1)!\) as \(\delta\to0\), and every moment in (3) remains bounded.

We prove first that for any \(p\ge5\) there is **no** sequence satisfying
\[
 \delta\to0,\qquad \delta M\to0,\qquad |c_2|=O(\delta).
\tag{4}
\]
Put \(u=c_2,v=c_3,k=c_4,w=c_5\) and \(S=\sqrt{M\delta}\to0\). Our goal is to prove successively that every clock is \(O(S)\). The effective leading-five support identities in the preceding [general and quadratic proofs](../p6-universal-quadratic/README.md) give, with \(\boldsymbol\beta=\boldsymbol\beta_5\),
\[
\begin{gathered}
 B=\beta_5 a_{54},\quad z=a_{43},\quad D=d_3=a_{32}u,\quad E=d_4=a_{42}u+zv,\\
 \chi=\boldsymbol\beta^T A^2\mathbf d=BzD\to1,\quad
 \mu=\boldsymbol\beta^T A\mathbf d\to p,\quad
 T=\boldsymbol\beta^T CA\mathbf d\to4,\\
 a=\frac{\boldsymbol\beta^TA^2\mathbf c^2-u\mu}{\chi}
     =2-pu+O(\delta(1+|u|)),\quad
 \mathbf P=\mathbf c^2-u\mathbf c-a\mathbf d,\quad
 U=\boldsymbol\beta^TA\mathbf P/p=u+O(\delta(1+|u|)).
\end{gathered}
\tag{5}
\]
The first three entries of \(\mathbf P\) vanish, and by exact triangular support
\[
 v(v-u)=aD,\qquad B[k(k-u)-aE]=pU,\qquad
 T=\mu w+(k-w)\beta_4\chi/B.
\tag{6}
\]
The effective moment targets also give
\[
 Bk(k-u)(k-v)=6-2p(u+v)+p(p-1)uv+O_p(\delta(1+|u|)(1+|v|)).
\tag{7}
\]
All chain factors, including \(B,D,z,u\), are nonzero eventually.

Under (4), \(a\to2,\ U=O(\delta),\ D=O(M\delta)=O(S^2)\), so \(v=O(S)\) by (6). If \(|k|/S\) were unbounded, pass to a subsequence on which it tends to infinity. Then (7) gives \(Bk^3\to6\); (6) gives \(E/k^2\to1/2\) (use \(Uk=O(M\delta)\to0\)). The chain gives \(zv(v-u)/k^3\to1/3\). Hence \(E/(zv)\to0\), and \(E-zv=a_{42}u\) implies \(|zv|=O(S^2)\). Multiplying by \(|v-u|=O(S)\) forces \(k^3=O(S^3)\), a contradiction. Thus \(k=O(S)\).

We also prove \(w=O(S)\), by the fifth-stage identity. Strict triangularity with \(X=(\boldsymbol\beta^TA)_3\) gives
\[
 XD+BE=\mu,\qquad
 \beta_5(d_5-a_{52}u)=Xv+Bk-\beta_4 zv.
\]
Multiplying the second equation by \(v-u\), using (6) and \(zD=\chi/B\), yields
\[
 (v-u)\beta_5(d_5-a_{52}u)
           =a\mu+pU-Bk(k-v)-a\chi\beta_4/B.                 \tag{8}
\]
Two effective polynomial masks, with \(F(t)=t(t-u)\), isolate stage five:
\[
\begin{aligned}
 \beta_5 F(w)(w-v)(w-k)&\to24,\\
 \beta_5 d_5(w-v)(w-k)&\to12.
\end{aligned}
\tag{9}
\]
The first mask uses \(\boldsymbol\beta^TF(C)(C-vI)(C-kI)\mathbf1\); the second uses \(\boldsymbol\beta^T(C-vI)(C-kI)\mathbf d\). Stage two is killed **exactly** by each. Their limits are the effective fourth clock moment and the effective \(C^2\mathbf d\) moment, with tree factorials \(5\) and \(10\).

If \(|w|/S\to\infty\) on a subsequence, (9) gives \(\beta_5 w^4\to24\), \(\beta_5d_5 w^2\to12\), even if \(w\) is unbounded. The last identity in (6) gives \(\beta_4\chi/B=O(1+1/|w|)\). Multiply (8) by \(k-u\). Its right side tends to \(-6\), by (7) and \(S/|w|\to0\), while the two terms on its left are
\[
                  O(S^2/|w|^2)+O(S^4/|w|^4)\to0,
\]
using \(M|u|=O(S^2)\). Contradiction. This proves the initial collapse
\[
                         |c_i|=O(S)\quad(1\le i\le5).      \tag{10}
\]

## 2. Newton cancellation forces the next clock to collapse

Suppose \(5\le m<p\) and \(c_1,\ldots,c_m=O(S)\). Set
\(\boldsymbol\beta^T=\boldsymbol\beta_m^T\), \(\boldsymbol\alpha^T=\boldsymbol\beta_{m+1}^T\), so \(\boldsymbol\beta^T=\boldsymbol\alpha^T A\). Let \(x=c_{m+1}\). We show \(x=O(S)\), with no a priori boundedness assumption on \(x\).

For each \(i=2,\ldots,m\) the monic degree-\((m-1)\) mask \(t\prod_{2\le j\le m,\,j\ne i}(t-c_j)\) kills every other stage seen by \(\boldsymbol\beta\). Its coefficients tend to those of \(t^{m-1}\). Equation (3) gives
\[
             \beta_i c_i\prod_{\substack{2\le j\le m\\j\ne i}}(c_i-c_j)
                          \longrightarrow(m-1)! .           \tag{11}
\]
Thus all the clocks \(c_2,\ldots,c_m\) are eventually nonzero and pairwise distinct, and all these weights \(\beta_i\) are nonzero. This is a consequence, not an assumption.

Assume for contradiction that \(|x|/S\to\infty\) on a subsequence. Define
\[
 P(t)=\prod_{j=2}^m(t-c_j),\qquad
 G_z(t)=\frac{P(t)-P(z)}{t-z}.
\]
The quotient is a polynomial jointly in \(t,z\), including when \(t=z\). At \(z=c_i\), it is the product of the factors other than \(t-c_i\). Define the two polynomials in \(z\)
\[
 g_\beta(z)=\boldsymbol\beta^T C G_z(C)\mathbf1,\qquad
 g_\alpha(z)=\boldsymbol\alpha^T C(C-xI)G_z(C)\mathbf1.
\tag{12}
\]
The second polynomial includes the mask killing the additional stage. Their moment degrees are at most \(m-1\) and \(m\), respectively, so (3) bounds their coefficients by \(O(1)\) and \(O(1+|x|)\). Moreover \(g_\beta(0)\to(m-1)!\). Thus the smooth real function
\[
                         r(z)=\frac{g_\alpha(z)}
                                         {(z-x)g_\beta(z)}
\tag{13}
\]
is defined on an interval \(|z|\le C_0 S\) containing all the head clocks. It agrees exactly with \(\alpha_i/\beta_i\) at \(z=c_i\), \(2\le i\le m\), by their isolated moments. The denominator \(g_\beta\) stays uniformly away from zero on that interval. By the ordinary derivative rules, for every fixed derivative order \(d\le m-3\),
\[
 \max_{|z|\le C_0 S}|r^{(d)}(z)|
 =\begin{cases}
 O(|x|^{-d-1})&x\to0,\\
 O(1)&|x|\text{ bounded away from zero (possibly unbounded)}.
 \end{cases}                                                   \tag{14}
\]
These bounds use \(|x|/S\to\infty\). For example the polynomial quotient \(g_\alpha/g_\beta\) has derivatives \(O(1+|x|)\), while the derivatives of \((z-x)^{-1}\) are bounded by constants times \(|x|^{-d-1}\).

Our goal is to compare the second coordinates in \(\boldsymbol\beta^T=\boldsymbol\alpha^T A\). The early contribution is
\[
        \sum_{i=3}^m \alpha_i a_{i2}
                      =\boldsymbol\beta^T r(C) A\mathbf e_2 ,
\tag{15}
\]
where only the values of \(r\) at \(c_3,\ldots,c_m\) matter. Here \(\mathbf e_2\) is the second coordinate vector. Use Newton interpolation at these nodes, in the reverse stage order \(c_m,c_{m-1},\ldots,c_3\). Its basis consists of
\[
 g_\ell(t)=\prod_{j=\ell+1}^m(t-c_j),\quad 3\le\ell\le m .
\]
Thus on those nodes \(r=\sum_{\ell=3}^m d_\ell g_\ell\), and \(d_\ell\) is a divided difference of order \(m-\ell\). The mean-value theorem for divided differences and (14) give
\[
 |d_\ell|=O(|x|^{-(m-\ell+1)})
\]
when \(x\to0\), and \(O(1)\) otherwise. No bound on the pairwise gaps enters this estimate.

The key advantage of the reversed Newton basis is that \(g_\ell(C)\) kills all output stages after \(\ell\) in the effective row. By strict triangularity, the vector \(A\mathbf e_2\) on stages at most \(\ell\) can therefore be replaced by
\[
 A\left[
   \frac{\mathbf c\prod_{j=3}^{\ell-1}(\mathbf c-c_j\mathbf1)}
        {u\prod_{j=3}^{\ell-1}(u-c_j)}\right],
]
because the bracketed polynomial vector agrees with \(\mathbf e_2\) on stages 1 through \(\ell-1\). Thus exactly
\[
 \boldsymbol\beta^T g_\ell(C) A\mathbf e_2
 =\frac{\boldsymbol\beta^T g_\ell(C)A
               [\mathbf c\prod_{j=3}^{\ell-1}(\mathbf c-c_j\mathbf1)]}
        {u\prod_{j=3}^{\ell-1}(u-c_j)}.
\tag{16}
\]
All the products on vectors are entrywise. The numerator involves only moments \(\boldsymbol\beta^T C^q A\mathbf c^r\) with
\(q\le m-\ell,\ r\le\ell-2\). Each corresponding tree has order \(q+r+2\le m\), and the polynomial coefficients here stay bounded. Thus the numerator is uniformly bounded by (3). Normalize (16) by the nonzero second-coordinate mask (11); the small denominators cancel exactly, leaving
\[
 \frac{\boldsymbol\beta^T g_\ell(C)A\mathbf e_2}{\beta_2}
                  =O\left(\left|\prod_{j=\ell}^m(u-c_j)\right|\right)
                  =O(S^{m-\ell+1}).
\tag{17}
\]
Multiplying by the divided differences and summing proves
\[
                         \sum_{i=3}^m\alpha_i a_{i2}=o(\beta_2).
\tag{18}
\]
In the small-\(x\) case, every normalized term is \(O((S/|x|)^{m-\ell+1})\to0\); for \(x\) away from zero it is \(O(S^{m-\ell+1})\to0\).

Now the exact second-coordinate equation
\[
                 \beta_2=\sum_{i=3}^m\alpha_i a_{i2}
                                      +\alpha_{m+1}a_{m+1,2}
\]
forces \(|\beta_2|=O(M|\alpha_{m+1}|)\). But the monic mask \(tP(t)\) for the additional stage gives
\[
                     \alpha_{m+1}x\prod_{j=2}^m(x-c_j)\to m!,
\]
whence \(\alpha_{m+1}=O(|x|^{-m})\), since \(|x|/S\to\infty\). Return to the second-coordinate mask (11):
\[
 \left|\beta_2u\prod_{j=3}^m(u-c_j)\right|
       =O\left(\frac{M\delta\,S^{m-2}}{|x|^m}\right)
       =O\left((S/|x|)^m\right)\to0 .
\]
This contradicts its nonzero limit. Therefore \(c_{m+1}=O(S)\), as desired.

## 3. Complete the small-second-clock exclusion

Starting from (10) and iterating Section 2, every physical stage has clock \(O(S)\). Finally \(\boldsymbol\beta_p^T=p!\,\mathbf b^T\), so its second coefficient is \(O(M)\). Its monic mask (11), now with \(m=p\), has nonzero limit \((p-1)!\); yet its absolute size is at most
\[
                            O(M\delta S^{p-2})=O(S^p)\to0 .
\]
Contradiction. This proves the exclusion (4) for every \(p\ge5\). It uses neither exact lower-order conditions nor assumptions on the coefficient signs. The argument is entirely within the column-two support and elementary rooted-tree moments. In particular the special fifth-row divided-difference cancellation can be understood as the first case of the reversed Newton basis.

## Reproduction and scope

The exact replay verifies all effective tree grades and unary-extension target formulas, polynomial masks, reverse Newton support identities and the fifth-row algebra. An independent reviewer audited the initial collapse, the Newton derivative and support estimates, all denominator and unbounded-clock cases, and the final physical-weight contradiction. No gap was found. This is a written proof over the reals with exact algebraic replay, not a Lean-native certificate.

The earlier independent leading-five packet supplies the initial support identities. The unrestricted large-second-clock regime is treated separately in the companion linear theorem; no superfluous weaker exponent theorem is reproduced here.
