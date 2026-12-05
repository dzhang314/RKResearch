# Automatic D(1) and a positive seventh-order residual gap for all exact-six seven-stage methods

For a real explicit \(s\)-stage Runge–Kutta tableau, let \(\mathbf c=A\mathbf1\), \(C=\operatorname{diag}(\mathbf c)\), and let
\[
 \delta\coloneqq\max_{|t|=p}|t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1|
\]
when all lower conditions through order \(p-1\) are exact.

**Theorem 1 (automatic D(1)).** Suppose \(s=p\ge6\), all order conditions through \(p-1\) are exact, and the factorial-cleared tall-\(p\) weight
\[
        \chi\coloneqq p!\,\mathbf b^T A^{p-1}\mathbf1
\]
satisfies
\[
 \chi>\frac p8\left(\sqrt{(p-5)^2+4}-(p-5)\right).
 \tag{1}
\]
Then the tableau satisfies
\[
                           \mathbf b^TA=\mathbf b^T(I-C).
\]
The threshold in (1) is less than 1 for \(p\ge6\). This conditionally applies at all such orders; in particular it gives automatic D(1) near exact order six at six stages and near exact order seven at seven stages. It is not an assertion of existence of exact-order-\((p-1)\) tableaux at \(p\) stages for larger \(p\).

**Theorem 2 (global positive gap).** For all real seven-stage explicit tableaux satisfying all 37 conditions through order six exactly, there is a constant \(K>0\), independent of the coefficients, such that
\[
                           \boxed{\delta\ge K>0}\qquad(p=7).
 \tag{2}
\]
In particular the order-seven weight vector is **not** in the closure of the order-seven weight vectors of the entire seven-stage exact-order-six class. This is stronger qualitatively than any inverse-power coefficient-cap estimate in that class: arbitrarily large coefficients cannot remove the residual while retaining exact order six. No stage-order C(2), sign condition, distinct clocks, or prior D(1) assumption is used for this theorem. The constant in (2) is existential.

The proof of automatic D(1) uses an elementary dimension-growth principle for spaces of tree weights. The gap proof uses the induced D(2) defect to locate all possible limiting clocks, then an exact square identity whose limiting positive middle-stage contribution cannot cancel.

## 1. Leading-five support and automatic D(1)

We use the tree-weight conventions of the source-hashed general approximate-order theorem. For \(s=p\), put
\[
\begin{gathered}
 \boldsymbol\beta^T=p!\,\mathbf b^TA^{p-5},\quad
 \mathbf d=A\mathbf c,\quad \mathbf e=A\mathbf d,\\
 u=c_2,\ v=c_3,\ k=c_4,\ w=c_5,\quad
 B=\beta_5a_{54},\quad z=a_{43},\quad D=d_3=a_{32}u,\quad E=d_4=a_{42}u+zv,\\
 \mu=\boldsymbol\beta^T A\mathbf d=p,\qquad
 \chi=\boldsymbol\beta^T A^2\mathbf d=BzD,\\
 a=(\boldsymbol\beta^T A^2\mathbf c^2-u\mu)/\chi,\qquad
 \mathbf P=\mathbf c^2-u\mathbf c-a\mathbf d,\qquad
 U=\boldsymbol\beta^T A\mathbf P/p=2-(p-1)u-a .
\end{gathered}
\tag{3}
\]
The effective row \(\boldsymbol\beta\) is supported on the first five stages, and vector powers are entrywise. The exact equalities \(\mu=p\), \(U=2-(p-1)u-a\) use only conditions through order \(p-1\): the effective moments \(\boldsymbol\beta^TA\mathbf c^2,\boldsymbol\beta^T\mathbf d,\boldsymbol\beta^TA\mathbf d\) have targets \(2p,p(p-1),p\). The chain has a unique path through all \(p\) stages. Under (1) its factors, including \(u,D,B,z,b_p\) and all adjacent subdiagonals, are nonzero.

By construction \(\mathbf P\) has zero first three components, \(v(v-u)=aD\), and \(BP_4=pU\). The vector \(\mathbf e\) has support on stages four onward, with \(Be_4=\chi\); \(A\mathbf P\) is supported on stages five onward. All three are combinations of tree weight vectors of order at most four.

Pair the vectors \(\mathbf e,\mathbf P,A\mathbf P\) with the three rows \(B\mathbf e_4^T,\mathbf b^T,\mathbf b^TC\) (here \(\mathbf e_4\) is the fourth coordinate vector). Their matrix, using the exact ordinary moments through order five, is
\[
 \begin{pmatrix}
 \chi&pU&0\\
 1/24&(U+(p-4)u)/6&(U+(p-5)u)/24\\
 1/30&(3U+(3p-11)u)/24&(4U+(4p-19)u)/120
 \end{pmatrix}.
\]
Its determinant is
\[
 \frac{\chi U^2+((2p-10)\chi-p)Uu+(p^2-10p+29)\chi u^2}{2880}.  \tag{4}
\]
For \(\chi\) as in (1), the quadratic form in \(U,u\) is positive definite: its leading coefficient is \(\chi>0\), and its discriminant in \(U\), divided by \(u^2\), is
\(p^2-4p(p-5)\chi-16\chi^2<0\). Since \(u\ne0\), (4) is nonzero. In particular \(\mathbf e,\mathbf P,A\mathbf P\) are linearly independent.

Let \(V_n\) be the span of all tree weight vectors through order \(n\), and let \(T_n\) denote its subspace of vectors vanishing at the first three stages. We have proved \(\dim T_4\ge3\). By explicitness \(A T_n\subseteq T_{n+1}\). If for some \(n\ge4\), \(T_{n+1}=T_n\) before its dimension reaches \(p-3\), then \(T_n\) would be \(A\)-invariant and contain \(\mathbf e\). But
\[
                     \mathbf e,A\mathbf e,\ldots,A^{p-4}\mathbf e
\]
are \(p-3\) linearly independent vectors: their first nonzero coordinates are respectively \(4,5,\ldots,p\), because the adjacent subdiagonal factors and \(e_4\) are nonzero. Contradiction. Hence the dimension increases by at least one each step until the full tail dimension is reached. By order \(p-2\), after \(p-6\) such steps, \(T_{p-2}\) has dimension \(p-3\). Adding \(\mathbf1,\mathbf c,\mathbf d\), independent on the first three coordinates, proves \(V_{p-2}=\mathbb R^p\).

Finally the row \(\mathbf b^TA-\mathbf b^T(I-C)\) annihilates every tree weight vector through order \(p-2\): for a tree of order \(n\), extension and appending a single root leaf give the same target for this difference, zero, using exact conditions through \(n+1\le p-1\). The full span forces the row to vanish. This proves Theorem 1.

## 2. Consequences for an exact-six sequence approaching order seven

We now take \(p=7\) and suppose, toward contradiction, there is a sequence of seven-stage real tableaux with exact order six and \(\delta\to0\). No coefficient cap is assumed. Write \(x=c_6,\ y=c_7\) in addition to (3). We have \(\chi\to1\), so D(1) holds by Theorem 1 eventually. At the last coordinate, D(1) and \(b_7\ne0\) give \(y=1\).

Define the D(2) defect row
\[
                  \mathbf r^T=\mathbf b^TCA-\tfrac12\mathbf b^T(I-C^2).
\]
It annihilates \(V_4\) by exact order six: on a tree of order \(n\le4\) both terms have target \(1/[(n+2)t!]\). Its seventh coefficient vanishes since \(y=1\). But its sixth coefficient does not vanish. Indeed D(1) at column six gives
\(b_7a_{76}=b_6(1-x)\ne0\); hence
\[
                         r_6=\tfrac12 b_6(1-x)^2\ne0 .           \tag{5}
\]
Thus D(2) itself is impossible in this regime.

By Section 1, the three tail vectors \(\mathbf e,\mathbf P,A\mathbf P\) and the three head vectors \(\mathbf1,\mathbf c,\mathbf d\) are independent in \(V_4\). Because \(\mathbf r\ne0\) annihilates \(V_4\), this space has dimension exactly six. Its projection to the first six coordinates has dimension at most five since \(r_7=0\). Accordingly the projection of the tail subspace \(T_4\) to coordinates 4,5,6 has dimension at most two.

Evaluate its three vectors \(\mathbf e,\mathbf P,A\mathbf P\) with the rows \(B\mathbf e_4^T,\mathbf b^TA,\mathbf b^TAC\), all of which ignore coordinate seven. Exact moments through order six give the matrix
\[
 \begin{pmatrix}
 \chi&7U&0\\
 1/120&(U+2u)/24&(U+u)/120\\
 1/180&(3U+8u)/120&(2U+3u)/360
 \end{pmatrix}.
\]
Its determinant must vanish, so
\[
                     \chi U^2+(2\chi-7)Uu+6\chi u^2=0 .         \tag{6}
\]
In particular \(U\ne0\), and on a subsequence we have
\[
       U/u\longrightarrow R\in\{2,3\}.
 \tag{7}
\]
Indeed the normalized equation tends to \((U/u-2)(U/u-3)=0\); its real roots remain bounded as \(\chi\to1\). From (3) and the effective moments,
\(a=2-7u+O(\delta(1+|u|))\), hence \(U=u+O(\delta(1+|u|))\). Since (7) is separated from one, this yields \(u=O(\delta)\to0\). In particular \(a=2-(6+U/u)u\to2\). All arguments below use only a subsequence of one of the two limit types in (7).

## 3. Locate all limiting clocks, including potential unbounded ones

The two projected vectors \(\mathbf e,A\mathbf P\) are independent: \(e_4\ne0\), whereas \(A\mathbf P\) has fourth component zero and fifth component \(a_{54}P_4\ne0\) (by \(U\ne0\)). They form a basis of the two-dimensional projection of \(T_4\). Define a row ignoring coordinate seven:
\[
 \boldsymbol\ell^T=\gamma B\mathbf e_4^T+\mathbf b^TA(C-\lambda I),
 \qquad
 \lambda=\frac{2U+3u}{3(U+u)},\quad
 \gamma=\frac{\lambda/120-1/180}{\chi}.
 \tag{8}
\]
These denominators are nonzero eventually by (7). The exact pairings in Section 2 show \(\boldsymbol\ell^T A\mathbf P=0\) and \(\boldsymbol\ell^T\mathbf e=0\). Hence it annihilates all of \(T_4\). Its parameter limits are
\[
 (\lambda_0,\gamma_0)=
 \begin{cases}(7/9,\,1/1080)&R=2,\\(3/4,\,1/1440)&R=3.\end{cases}
 \tag{9}
\]

Apply (8) to \(C\mathbf P\), a tail vector of order at most four. Using exact moments through six (and \(BP_4=7U\)) gives
\[
 0=\gamma\,7kU+(U+3u)/60-\lambda(3U+8u)/120.
\]
Divide by \(u\); the coefficient of \(k\) tends to \(7R\gamma_0\ne0\), so this controls even an initially unbounded \(k\). The respective limits are
\[
                    k\longrightarrow k_0=
                      \begin{cases}4/7&R=2,\\3/7&R=3.\end{cases} \tag{10}
\]
Apply (8) also to \((C-vI)\mathbf d\in T_4\). The exact support identity
\(BE(k-v)=\boldsymbol\beta^T AC\mathbf d-v\mu=3-7v+O(\delta)\)
uses \(\mu=7\) exact and one approximate seventh-order moment. The result is
\[
 0=\gamma(3-7v+O(\delta))+(1/60-v/40)-\lambda(1/40-v/24).
\]
Its constant term tends to zero, while its coefficient of \(v\) tends to \(1/1080\) or \(1/720\), respectively. Thus \(v\to0\), even if it was initially unbounded.

To control \(w\), the effective moments of \(\mathbf P,C\mathbf P\) are exact:
\[
 \boldsymbol\beta^T\mathbf P=42(U+u),\qquad
 \boldsymbol\beta^T C\mathbf P=21(U+2u).
\]
Because \(\boldsymbol\beta\) sees only stages four and five of \(\mathbf P\), their difference gives
\[
 (k-w)\beta_4/B=3[(U+2u)-2w(U+u)]/U.
\]
On the other hand \(\boldsymbol\beta^T C\mathbf e=7w+(k-w)\beta_4\chi/B=4+O(\delta)\). Thus \(w\) satisfies a scalar linear equation with coefficients tending to
\(6-2w=4\) if \(R=2\), and \(5-w=4\) if \(R=3\). Both force \(w\to1\), including unbounded possibilities. No clock difference was divided out here.

Finally \(\boldsymbol\ell\) is nonzero on the projected tail: its evaluation on \(A\mathbf e\), supported from stage five onward, tends to \(1/1008-\lambda_0/720\ne0\). This follows from the exact sixth-order chain moment \(\mathbf b^TA^2\mathbf e=1/720\) and the approximate seventh-order moment \(\mathbf b^TAC A\mathbf e\to1/1008\). Therefore \(\boldsymbol\ell^T\) and \(\mathbf r^T\) are nonzero proportional functionals on the projected tail 4,5,6 (the annihilator of its two-dimensional \(T_4\) projection). Write
\[
                          \mathbf r|_{\rm tail}=\theta\,\boldsymbol\ell|_{\rm tail}.
\]
They also both ignore stage seven, and \(\mathbf r^TA\mathbf e=O(\delta)\) from the seventh-order conditions. Hence \(\theta=O(\delta)\to0\).

At the sixth stage, using (5), D(1), and (8),
\[
        \tfrac12 b_6(1-x)^2
              =\theta b_6(1-x)(x-\lambda).
\]
Since \(b_6(1-x)\ne0\), this gives \((1-x)/2=\theta(x-\lambda)\), so \(x\to1\).

We have proved all the following limits without assuming boundedness or distinctness of any clock:
\[
 \begin{gathered}
 (c_1,c_2,c_3)\to(0,0,0),\quad c_4\to k_0\in\{4/7,3/7\},\quad
 (c_5,c_6,c_7)\to(1,1,1),\\
 U/u\to R\in\{2,3\},\qquad
 B\to B_0=6/k_0^3,\qquad E\to k_0^2/2 .
 \end{gathered}
 \tag{11}
\]
For the last two limits use the effective cubic support moment
\(Bk(k-u)(k-v)=6-14(u+v)+42uv+O(\delta)\) and \(BE(k-v)=3-7v+O(\delta)\).

## 4. A cluster-moment lemma, valid even at repeated clocks

All scalar moment sums \(\sum_i b_i c_i^j\) for \(0\le j\le6\) converge to \(1/(j+1)\) by the exact lower orders and \(\delta\to0\). Individual weights may diverge or have either sign, so we must not discard their clustered contributions.

The following elementary fact gives the correct limits. Suppose a cluster of \(m\) of the seven nodes tends to a common \(\xi\), and all other nodes have limits different from \(\xi\). Let \(Q(t)\) be the monic product of factors \(t-c_i\) for nodes of this cluster (degree \(m\)), and \(G(t)\) the analogous product over all other nodes (degree \(7-m\)). For any polynomial \(f\) with coefficients converging to a fixed polynomial \(f_0\), define the unique polynomial \(R_f\) of degree \(<m\) satisfying
\[
                            G R_f\equiv f\pmod Q .
\]
This inverse exists eventually and its coefficients converge: on the quotient basis \(1,t,\ldots,t^{m-1}\), multiplication by \(G\) followed by reduction modulo the monic \(Q\) is a matrix polynomial in their coefficients, with invertible limit because \(Q\to(t-\xi)^m\) and \(G(\xi)\) has nonzero limit. Thus the inverse matrix and the modular remainder of \(f\) are continuous. Repeated nodes inside a cluster cause no difficulty.

At every cluster node \(G R_f=f\), and at every other node \(G R_f=0\). Therefore the cluster sum equals \(\sum_i b_i G(c_i) R_f(c_i)\), where \(G R_f\) has degree at most six and convergent coefficients. It follows that
\[
             \sum_{i\ {\rm in\ cluster}} b_i f(c_i)
                   \longrightarrow\int_0^1 G_0(t)R_{f,0}(t)\,dt .\tag{12}
\]
Here \(R_{f,0}\) is the degree-\((m-1)\) Taylor remainder polynomial of \(f_0/G_0\) at \(\xi\) (its Taylor polynomial through that degree). In particular the limit is zero when \(f_0\) vanishes to order at least \(m\) at \(\xi\). This lemma requires only bounded convergent principal moments, not individual coefficient bounds.

The lone stage four in (11) can be isolated by the polynomial of degree six with roots at the other six clocks. The integral at the limit is \(\int_0^1 t^3(t-1)^3\,dt=-1/140\); its value at \(k_0\) is \(k_0^3(k_0-1)^3<0\). Hence
\[
                  b_4\to b_4^{(0)}=1/[140 k_0^3(1-k_0)^3]>0.    \tag{13}
\]
For the three-node head cluster at zero, \(G_0=(t-k_0)(t-1)^3\), \(G_0(0)=k_0\). Thus by (12), a polynomial whose limit modulo \(t^3\) is \(t^2\) has cluster sum tending to
\[
 \frac1{k_0}\int_0^1 t^2(t-k_0)(t-1)^3\,dt
 =\frac1{60}-\frac1{140 k_0}
 =\begin{cases}1/240&R=2,\\0&R=3.\end{cases}                    \tag{14}
\]
This nonnegative limit is the key square-moment contribution from the head.

## 5. The exact square contradiction

Define the stage-order-two defect
\[
                           \mathbf q=2\mathbf d-\mathbf c^2 .
\]
Exact order six gives \(\sum_i b_i(1-c_i)q_i^2=0\): the two moments \(\mathbf b^T\mathbf q^2,\mathbf b^TC\mathbf q^2\) vanish separately by their rooted-tree targets. More generally the row with coefficients \(b_iq_i\) annihilates every tree weight vector through order four, since adjoining either \(\mathbf d\) or \(\mathbf c^2\) at the root increases the tree order by two and their targets differ by the factor two. All such products have order at most six. As \(\dim V_4=6\) and its annihilator is spanned by the nonzero \(\mathbf r^T\), this row is a scalar multiple of \(\mathbf r^T\). In particular, for some real scalar \(\sigma\),
\[
             b_i q_i=\sigma\,\ell_i\quad (i=4,5,6,7),
 \tag{15}
\]
using the tail proportionality from Section 3. This includes \(b_i=0\), without dividing by it.

We determine the scale of \(\sigma\) from stage four. From \(\mathbf P=\mathbf c^2-u\mathbf c-a\mathbf d\),
\[
 \mathbf q=(2/a-1)\mathbf c^2-(2/a)u\mathbf c-(2/a)\mathbf P .
\]
Here \((2/a-1)/u\to(6+R)/2\) by (7), and \(P_4/u=7(U/u)/B\to7R/B_0\). Therefore
\[
 q_4/u\to q_4^{(0)}=\frac{6+R}{2}k_0^2-k_0-\frac{7R}{B_0}
       =\begin{cases}44/147&R=2,\\6/49&R=3.\end{cases}            \tag{16}
\]
Both are nonzero. Also D(1) gives
\(\ell_4=\gamma B+b_4(1-k)(k-\lambda)\).
Substituting (9)–(13), its limits are \(-343/25920\) and \(-3773/103680\) respectively, both nonzero. Thus (15) at stage four gives \(\sigma/u\) bounded (in fact convergent).

At stages five, six and seven, D(1) gives
\(\ell_i=b_i(1-c_i)(c_i-\lambda)\), because the coordinate-four term of (8) vanishes there. From (15), whether or not \(b_i=0\),
\[
 b_i(1-c_i)(q_i/u)^2
       =(\sigma/u)^2 b_i(1-c_i)^3(c_i-\lambda)^2\quad(i=5,6,7).
\]
The sum of these terms tends to zero by the cluster lemma (12): this three-node cluster tends to one and the limiting polynomial has a factor \((1-t)^3\). The multiplier \((\sigma/u)^2\) is bounded. Thus no diverging individual weight at the final three stages can alter this limit.

For stages one through three, \(P_i=0\) identically, so
\[
 b_i(1-c_i)(q_i/u)^2
   = b_i(1-c_i)\left[\frac{2/a-1}{u}c_i^2-\frac2a c_i\right]^2.
\]
The polynomial on the right has bounded convergent coefficients and its limit modulo \(t^3\) is exactly \(t^2\), since \(2/a\to1\). By (14), the head sum has the nonnegative limit \(1/240\) or zero. Stage four has the strictly positive limit
\[
                         b_4^{(0)}(1-k_0)(q_4^{(0)})^2>0
\]
by (13) and (16).

But the exact order-six identity gives
\[
               0=\frac{\mathbf b^T(I-C)\mathbf q^2}{u^2}
                 =\sum_i b_i(1-c_i)(q_i/u)^2
\]
for every tableau in the sequence, whereas its limit just proved is strictly positive. Contradiction. This excludes every sequence of seven-stage exact-order-six tableaux with \(\delta\to0\), proving a uniform positive infimum \(K>0\) in (2).

## Reproduction and scope

The companion `verify.py` checks the generalized determinants, every new exact moment target, both limiting clock branches, the cluster-mask integrals, the stage-four constants and the exact-square targets. These are exact arithmetic calculations supplementing the support and subsequence proof, not a numerical search or a restricted tableau-chart argument. The source-hashed preceding packets supply the leading-five support identities and earlier conditional lower bounds.

An independent reviewer checked every dimension and support argument, both determinant formulas, all limiting branches (including unbounded initial clocks), the confluent cluster lemma, and the square-row proportionality and constants. No gap was found. These are written mathematical proofs over the reals, including the positivity and compact cluster argument, not yet Lean-native certificates. Theorem 2 gives a positive global gap without a numerical value, so it does not assert a specific best residual or sharp lower constant. It is independent of tableau magnitude and includes repeated clocks, zero output weights, and all signed coefficients.

