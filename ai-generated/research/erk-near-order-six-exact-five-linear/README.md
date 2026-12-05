# Exact order five forces D(1) near the six-stage order-six target

Let $(A,\mathbf b)$ be a real six-stage explicit RK tableau satisfying all 17 order conditions through order five exactly. We make no simplifying-assumption, abscissa, or weight-sign hypotheses. Set
$$
 \mathbf c\coloneqq A\mathbf1,\qquad
 C\coloneqq\operatorname{diag}(\mathbf c),\qquad
 \chi\coloneqq720\,\mathbf b^{\mathsf T}\!A^5\mathbf1 .
 \tag{1}
$$
Thus $\chi$ is the factorial-cleared elementary weight of the six-vertex chain.

**Theorem.** If
$$
                  \chi>\frac{3(\sqrt5-1)}4=0.92705098\ldots ,
 \tag{2}
$$
then the tableau necessarily satisfies D(1):
$$
                   \boxed{\mathbf b^{\mathsf T}\!A
                                   =\mathbf b^{\mathsf T}(I-C).}
 \tag{3}
$$
In particular every sequence of exact-order-five six-stage tableaux whose order-six residual tends to zero eventually satisfies D(1) exactly.

**Corollary.** There is an absolute constant $K>0$ such that every real six-stage explicit tableau of exact order five obeys
$$
\begin{gathered}
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|=6}|t!\,\mathbf b^{\mathsf T}\!\boldsymbol\Phi_t(A)-1|,\\
                              \boxed{\delta M\ge K .}
\end{gathered}
\tag{4}
$$
The reciprocal-cap decay exponent is exactly one in the **whole exact-order-five class**, including tableaux not initially assumed to satisfy D(1). The [known exact-order-five family](../erk-near-order-six-exact-five) attains that exponent with $\delta=t$, $M=5/t+O(1)$. The result does not settle the exponent if the lower-order conditions are also allowed to have residuals.

## Proof of the theorem

The order conditions alone show that the row
$$
             \mathbf b^{\mathsf T}\!A-\mathbf b^{\mathsf T}(I-C)
 \tag{5}
$$
annihilates each Butcher weight vector of order at most four. Indeed, for a rooted tree $t$ of order $n\le4$, extension $[t]$ and rooted sum $t\#[\bullet]$ give
$$
 \mathbf b^{\mathsf T}\!A\boldsymbol\Phi_t(A)
       =\frac1{(n+1)t!},\qquad
 \mathbf b^{\mathsf T}\!C\boldsymbol\Phi_t(A)
       =\frac n{(n+1)t!}.
$$
Together with $\mathbf b^{\mathsf T}\boldsymbol\Phi_t(A)=1/t!$, these imply the assertion about (5). To prove (3), we therefore need to exhibit six independent vectors in that span.

Let
$$
\begin{gathered}
 \mathbf d\coloneqq A\mathbf c,\quad
 \mathbf e\coloneqq A\mathbf d,\quad
 \boldsymbol\beta^{\mathsf T}\coloneqq720\,\mathbf b^{\mathsf T}\!A,\quad
 u\coloneqq c_2,\quad D\coloneqq d_3,\quad B\coloneqq\beta_5a_{54},\\
 a\coloneqq\frac{\boldsymbol\beta^{\mathsf T}\!A^2\mathbf c^{\odot2}-6u}{\chi},\quad
 \mathbf P\coloneqq\mathbf c^{\odot2}-u\mathbf c-a\mathbf d,\quad
 U\coloneqq2-5u-a .
\end{gathered}
\tag{6}
$$
The nonzero tall chain factors as $\chi=B a_{43}D$ with $D=a_{32}u$. Therefore $u,D,B,a_{43}$ are nonzero. Three vectors $\mathbf1,\mathbf c,\mathbf d$ already have independent first three coordinates, by the lower-triangular matrix
$$
 \begin{pmatrix}
 1&0&0\\
 1&u&0\\
 1&c_3&D
 \end{pmatrix}.
$$
For the other three independent vectors we seek vectors supported on stages four, five, and six.

The first two coordinates of $\mathbf P$ vanish. Its definition and the exact order-five chain $\boldsymbol\beta^{\mathsf T}\!A\mathbf d=6$ give $\boldsymbol\beta^{\mathsf T}\!A^2\mathbf P=0$. Since $\boldsymbol\beta^{\mathsf T}$ is supported on the first five stages, that expression is $B a_{43}P_3=0$. Thus $P_3=0$. As a result $\mathbf e,\mathbf P,A\mathbf P$ are supported only on stages four to six. They are all linear combinations of Butcher weight vectors of order at most four.

To establish their independence, pair them with the fourth-coordinate functional multiplied by $B$, and with $\mathbf b^{\mathsf T}$ and $\mathbf b^{\mathsf T}\!C$. The matrix of these evaluations, with the three vectors as columns, is
$$
\begin{pmatrix}
 \chi&6U&0\\[2pt]
 1/24&(U+2u)/6&(U+u)/24\\[2pt]
 1/30&(3U+7u)/24&(4U+5u)/120
\end{pmatrix}.
\tag{7}
$$
For the first row use $B e_4=\chi$, $B P_4=\boldsymbol\beta^{\mathsf T}\!A\mathbf P=6U$, and $(A\mathbf P)_4=0$. The other rows follow simply by expanding $\mathbf P,A\mathbf P$ and using exact order five. This uses no conditions at order six other than the specified value of $\chi$.

The determinant of (7) is
$$
                \frac{\chi U^2+(2\chi-6)Uu+5\chi u^2}{2880}.
 \tag{8}
$$
The quadratic form in its numerator has symmetric matrix
$$
              \begin{pmatrix}\chi&\chi-3\\\chi-3&5\chi\end{pmatrix},
$$
whose determinant is $4\chi^2+6\chi-9$. Assumption (2) makes both leading principal minors positive. Since $u\ne0$, (8) is strictly positive, proving the independence of $\mathbf e,\mathbf P,A\mathbf P$. Their first three coordinates vanish; together with $\mathbf1,\mathbf c,\mathbf d$ they form a basis of $\mathbb R^6$ from weight vectors of order at most four.

The row (5) annihilates this basis, so it is zero. This proves (3). $\square$

## Proof of the corollary

Let $\chi_0=3(\sqrt5-1)/4<1$. If $\chi\le\chi_0$, the six-vertex chain alone implies $\delta M\ge\delta\ge1-\chi_0>0$. Otherwise the theorem gives D(1), and the [sharp D(1) linear obstruction](../erk-near-order-six-d1-linear) proves $\delta M\ge K_1>0$. Taking $K=\min(1-\chi_0,K_1)$ proves (4).

The use of the exact lower-order conditions is essential to this argument: (5) annihilates the eight weight vectors through order four **exactly**, and the homogeneous quadratic form (8) is positive even when $u,U$ are very small. Approximate lower-order conditions alone would not supply these two exact statements. No distinct-clock classification, C(2), D(2), nonzero interior weight, or bound on the coefficients is needed.

## Verification

The accompanying `verify.py` checks the support, the exact evaluation matrix (7), the determinant (8), and the positive-definiteness threshold symbolically. It independently verifies D(1)'s annihilation of the whole weight-vector space through order four from the rooted-tree factorial recurrence. It also checks the known non-D(1) fifth-order member of Fehlberg's six-stage pair: all 17 lower conditions hold exactly, but $\chi=9/26$, well below (2).

The corollary combines the theorem with the independently reviewed sharp D(1) result. Neither result is yet Lean-native; no optimal leading constant or improvement of the ordinary stage-count minimum is claimed.
