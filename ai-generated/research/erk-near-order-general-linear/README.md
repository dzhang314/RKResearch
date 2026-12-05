# A linear coefficient–residual obstruction for every explicit order p ≥ 6 at p stages

For a real \(p\)-stage explicit Runge–Kutta tableau, let
\[
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le p}|t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1|.
\]

**Theorem.** For every fixed \(p\ge6\), there exists \(K_p>0\) such that every such tableau satisfies
\[
                         \boxed{\delta M\ge K_p.}             \tag{1}
\]
No lower-order conditions need be exact. This bounds the unrestricted residual-decay exponent by one at *all* these orders, improving the previous near-linear and recursive-head bounds. The exponent is attained at order six by the known six-stage family with exact order five. We do not assert that the exponent one is attained for \(p\ge7\). The constant \(K_p\) is existential.

The independently reviewed reversed-Newton lemma excludes the small-second-clock regime under \(\delta M\to0\). Here a simple identity involving only tall-tree weight vectors forces all clocks from stage six onward much closer to one in the other regime. The resulting polynomial masks exclude that regime as well.

## 1. Reduce to the large-second-clock regime

Write \(\mathbf c=A\mathbf1\), \(C=\operatorname{diag}(\mathbf c)\), \(\mathbf d=A\mathbf c\), and
\[
 \boldsymbol\beta_m^T\coloneqq p!\,\mathbf b^TA^{p-m}
 \quad(1\le m\le p).
\tag{2}
\]
This row vanishes beyond stage \(m\). Its moment on a tree \(t\) of order \(n\le m\), by unary extension \(p-m\) times, is
\[
 \boldsymbol\beta_m^T\boldsymbol\Phi_t(A)
      =\frac{p!\,n!}{(n+p-m)!\,t!}(1+O(\delta)).
\tag{3}
\]
The effective moment targets therefore stay bounded independently of the individual coefficients.

Suppose for contradiction that there is a sequence with \(\delta M\to0\). The ordinary stage barrier gives \(\delta>0\) at every member. Let \(u=c_2,v=c_3,k=c_4,w=c_5\). The [reversed-Newton proof](../general-near-order-newton-collapse/README.md), Sections 1–3, excludes any subsequence with \(|u|=O(\delta)\). It covers every \(p\ge5\) without exact lower conditions. Hence pass to a subsequence with \(\delta/|u|\to0\). In particular \(u\ne0\).

We use the independently audited [large-ratio tail estimate and conditional exclusion](../p6-universal-quadratic/README.md), Sections 1–3. Put
\[
 \tau\coloneqq\frac{\delta(1+|u|)}{|u|}\to0,\quad
 B\coloneqq(\boldsymbol\beta_5)_5a_{54}.
\]
These lemmas give
\[
\begin{gathered}
 c_j=1+O_p(\tau)\quad(4\le j\le p),\
 B=O_p(M\tau^{p-4}),\
 \frac{M|uB|}{1+|u|}=O_p(\delta M^2\tau^{p-5}).
\end{gathered}
\tag{4}
\]
They also exclude any sequence in this regime on which \(M|uB|/(1+|u|)\to0\).

In particular \(u\to0\). Otherwise a subsequence with \(|u|\) bounded away from zero has \(\tau=O(\delta)\). Since \(p\ge6\), the last estimate in (4) is then \(O_p(M^2\delta^{p-4})=O_p((M\delta)^2\delta^{p-6})\to0\), contrary to the conditional exclusion.

## 2. A tall-tree identity sharpens all final clock estimates

The following identity is the main new ingredient, and applies to arbitrary real explicit tableaux. Fix \(4\le m\le p\) and let
\[
 \mathbf e=A^{m-3}\mathbf1,\qquad
 k'=c_{m-2},\quad w'=c_{m-1},\quad x=c_m,
 \qquad \boldsymbol\beta^T=\boldsymbol\beta_m^T.
\]
The vector \(\mathbf e\) is supported on stages \(m-2,m-1,\ldots,p\), and is the weight vector of the tall tree of order \(m-2\). Consider four scalars
\[
\begin{aligned}
 P&=\boldsymbol\beta^T A^2\mathbf e,&
 Q&=\boldsymbol\beta^T(C-k'I)(C-xI)\mathbf e,\\
 J&=\boldsymbol\beta^T A(C-k'I)\mathbf e,&
 L&=\boldsymbol\beta^T(C-xI)A\mathbf e .
\end{aligned}
\tag{5}
\]
Their supports give the exact identity \(PQ=JL\), without any division. Indeed
\[
\begin{aligned}
 P&=\beta_m a_{m,m-1}a_{m-1,m-2} e_{m-2},\
 Q&=\beta_{m-1}(w'-k')(w'-x)e_{m-1},\
 J&=\beta_m a_{m,m-1}(w'-k')e_{m-1},\
 L&=\beta_{m-1}(w'-x)a_{m-1,m-2}e_{m-2}.
\end{aligned}
\]
Here scalar subscripts on \(\beta\) denote individual components of the chosen effective row.

The exact target values of the scalars in (5), obtained from (3), are the following polynomials in the two observed clocks:
\[
\begin{aligned}
 P_0&=1,\\
 Q_0&=(m-1)(m-2)-p(m-2)(k'+x)+p(p-1)k'x,\\
 J_0&=m-2-pk',\qquad L_0=m-1-px.
\end{aligned}
\]
For instance \(\boldsymbol\beta^T\mathbf e\) has target \(p(p-1)\), \(\boldsymbol\beta^TA\mathbf e\) target \(p\), \(\boldsymbol\beta^TC\mathbf e\) target \((m-2)p\), and \(\boldsymbol\beta^T AC\mathbf e,\boldsymbol\beta^TCA\mathbf e\) targets \(m-2,m-1\). All underlying tree orders are at most \(m\).

The target product difference simplifies exactly:
\[
                         J_0L_0-P_0Q_0=p k'(x-1).
\]
The actual product difference is zero, and (3) bounds the error in these products by \(O_p(\delta(1+|k'|)(1+|x|))\). This estimate remains valid if either clock is unbounded, because \(J,L\) are linear in only one clock each and \(Q\) is bilinear. Thus we have proved the uniform relation
\[
                  |c_{m-2}(c_m-1)|
               =O_p\bigl(\delta(1+|c_{m-2}|)(1+|c_m|)\bigr).
\tag{6}
\]

Return to the sequence from Section 1. For \(6\le m\le p\), both clocks in (6) tend to one by (4), so
\[
           c_m=1+O_p(\delta)\quad(6\le m\le p),\qquad
           |v(w-1)|=O_p(\delta(1+|v|)),
\tag{7}
\]
where the second estimate uses \(m=5\). Unlike (4), this controls the final clocks at the actual residual scale \(\delta\), not at the generally larger scale \(\tau\).

## 3. Exclude every subsequence with third clock bounded away from zero

Use two ordinary polynomial masks to isolate the fourth and fifth weights. Set
\[
 f(t)=t(t-u)(t-v),\qquad D_6(t)=\prod_{j=6}^p(t-c_j),
\]
and define
\[
 N_4=\mathbf b^Tf(C)(C-wI)D_6(C)\mathbf1,\qquad
 N_5=\mathbf b^Tf(C)(C-kI)D_6(C)\mathbf1 .
\tag{8}
\]
Both polynomials have degree \(p-1\), hence involve only the available ordinary order moments. They isolate stages four and five even if clocks coincide:
\[
 N_4=b_4 f(k)(k-w)D_6(k),\qquad
 N_5=b_5 f(w)(w-k)D_6(w).
\]

Suppose \(|v|\) is bounded away from zero on a subsequence. Then (7) gives \(w-1=O(\delta)\), even if \(v\) is unbounded. By (4), \(w-k=O(\tau)\), and (7) gives \(D_6(w)=O(\delta^{p-5})\). Therefore
\[
           N_5=O_p(M\tau\delta^{p-5}(1+|v|))
               =o(\tau(1+|v|)),                              \tag{9}
\]
since \(M\delta\to0\) and \(p-5\ge1\).

On the other hand each ordinary clock moment \(\mathbf b^T\mathbf c^j\), \(0\le j\le p-1\), differs from \(1/(j+1)\) by at most \(\delta/(j+1)\). Thus polynomial evaluation can be replaced by integration with error bounded by \(\delta\) times a constant times the polynomial coefficient norm. Because \(u\to0\) and all tail clocks tend to one, the polynomial in \(N_5\) differs coefficientwise from \(t^2(t-v)(t-1)^{p-4}\) by \(o(1+|v|)\). Consequently
\[
 N_5=(-1)^{p-4}\frac{2!(p-4)!}{(p-1)!}
                    (3/p-v)+o(1+|v|).
\tag{10}
\]
The mean \(3/p\) here is the ratio of two consecutive beta integrals. Combining (9) and (10) forces \((3/p-v)/(1+|v|)\to0\), i.e. \(v\to3/p\). This also proves boundedness of the third clock on this subsequence.

Now \(N_4-N_5=(k-w)\mathbf b^Tf(C)D_6(C)\mathbf1=O(\tau)\), since the remaining polynomial moments have bounded coefficients and targets. From (9), \(N_4=O(\tau)\).

Recall the alternative effective row used in the proof of (4):
\[
  \boldsymbol\beta'{}^T
      =\frac{p!}{(p-5)!}\mathbf b^T\prod_{j=6}^p(c_jI-C).
\tag{11}
\]
It is supported on the first five stages, and its moment targets through effective order five approach those of \(\boldsymbol\beta_5\). Indeed (7) now even gives coefficient error \(O_p(\delta)\) relative to \((I-C)^{p-5}\); the beta integral argument in the cited lemma gives (3) as its limiting target. Let \(B'=\beta'_5a_{54}\), \(\chi'=\boldsymbol\beta'{}^TA^2\mathbf d\to1\). With \(\chi=\boldsymbol\beta_5^TA^2\mathbf d\to1\), both are the same unique-path factor times \(B'\) or \(B\). Thus \(B'/B\to1\).

The exact support identity
\[
 \boldsymbol\beta'{}^TCA\mathbf d
       =w\boldsymbol\beta'{}^TA\mathbf d+(k-w)\beta'_4\chi'/B'
\]
has limiting left and first-right moments \(4\) and \(p\). Since \(w\to1\), it implies
\((k-w)\beta'_4/B'\to4-p\ne0\).
But \((k-w)\beta'_4\) is a constant multiple of \(N_4/f(k)\) by (8) and (11). Here \(f(k)\to1-3/p\ne0\). We have shown \(B'=O(\tau)\), and hence \(B=O(\tau)\). It follows that
\[
              \frac{M|uB|}{1+|u|}=O(M\delta)\to0,
\]
contradicting the conditional exclusion in (4). This rules out every subsequence on which \(|v|\) is bounded away from zero.

## 4. Exclude the remaining third-clock collapse

It remains to analyze \(v\to0\). Now (10), which did not use \(w-1=O(\delta)\), implies
\[
                  N_5\longrightarrow\int_0^1 t^3(t-1)^{p-4}\,dt\ne0 .
\]
Use its isolated form in (8) together with (4), (7) and bounded first factors: for some positive constant,
\[
                 M\tau (|w-1|+C_p\delta)^{p-5}\ge c>0 .
\tag{12}
\]
Here \(C_p>0\) is fixed. Let \(r=p-5\ge1\), and set \(h=(M\tau)^{-1/r}\). Equation (12) gives \(|w-1|+C_p\delta\ge c'h\). Since
\[
           \delta/h=\delta(M\tau)^{1/r}
                    =\bigl((M\delta)\delta^{r-1}\tau\bigr)^{1/r}\to0,
\]
we know \(|w-1|\ge c''h\) eventually. The second estimate in (7) therefore implies \(|v|=O(\delta(M\tau)^{1/r})\), and
\[
          \frac{|v|}{\tau}
             =O\left((M\delta)^{1/r}(\delta/\tau)^{(r-1)/r}\right)
             \longrightarrow0 .                            \tag{13}
\]
The exponent \((r-1)/r\) is nonnegative, including the endpoint \(p=6\). Thus \(v=o(\tau)\), with no assumed sign or relative size of \(u,v\).

For the last contradiction use the leading-five identities from the preceding proofs. Let \(\boldsymbol\beta=\boldsymbol\beta_5\), \(z=a_{43}\), \(D=d_3=a_{32}u\), \(E=d_4=a_{42}u+zv\),
\[
 \chi=\boldsymbol\beta^TA^2\mathbf d=BzD\to1,\qquad
 a=\frac{\boldsymbol\beta^TA^2\mathbf c^2-u\boldsymbol\beta^TA\mathbf d}{\chi}\to2.
\]
They give \(v(v-u)=aD\) exactly and the moment identities
\[
\begin{aligned}
 Bk(k-u)(k-v)&\longrightarrow6,\\
 BE(k-v)&\longrightarrow3,
\end{aligned}
\]
because \(u,v\to0\). Since \(k\to1\), we obtain \(B\to6\) and \(E\to1/2\). In particular the bound \(B=O(M\tau^{p-4})\) in (4) implies \(M\tau^{p-4}\ge c_0>0\). Since \(p\ge6\) and \(\tau\to0\), this implies \(M\tau^2\ge c_0\) as well.

The definition of \(\tau\) gives \(M|u|\tau=M\delta(1+|u|)\to0\). Hence
\[
 Mu^2=\frac{(M|u|\tau)^2}{M\tau^2}\to0,\qquad
 M|uv|=(M|u|\tau)(|v|/\tau)\to0
\]
by (13). But the exact chain identity \(zv(v-u)=a\chi/B\) gives
\[
           a_{42}u(v-u)=E(v-u)-a\chi/B\longrightarrow-1/3 .
\]
Its left-hand side tends to zero, being bounded in magnitude by \(M|u(v-u)|\to0\). Contradiction.

Both cases and the small-second-clock regime are impossible. Therefore no sequence satisfies \(\delta M\to0\), proving the positive infimum in (1).

## Reproduction and scope

The companion exact replay checks the moment target formulas and the new tall-tree support-product identity on symbolic/rational tableaux, the polynomial mask algebra, beta integrals and all limit exponents. The input manifests identify the earlier leading-five lemmas and the reversed-Newton small-clock exclusion. An independent reviewer audited every part of the new proof, including the support-product identity and its uniform error, the masks with unbounded third clock, alternative effective row normalization, and all exponents in the final branch. No gap was found. This is a written proof over the reals, not a numerical fit, a chart-specific claim, or a Lean-native certificate. It does not claim a particular numerical value of \(K_p\), a stronger ordinary stage minimum, or sharpness of the linear rate beyond order six.
