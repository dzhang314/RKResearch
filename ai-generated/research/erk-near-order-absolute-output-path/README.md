# A sharp residual bound from absolute output path amplification

**Theorem.** For every integer \(p\ge5\), there is a positive rational \(K_p\) such that every real \(p\)-stage explicit Runge–Kutta tableau satisfies
\[
 \boxed{W\delta_{\mathrm{sp}}^{\,p-4}\ge K_p},
 \qquad
 W\coloneqq\max\left(1,|\mathbf b|^T\sum_{\ell=0}^{p-1}|A|^\ell\mathbf1\right).
 \tag{1}
\]
Absolute values on \(A,\mathbf b\) are entrywise. The residual \(\delta_{\mathrm{sp}}\) includes only the two families of rooted-tree weights below. Neither exact lower-order conditions nor bounds on individual coefficients or abscissae are required.

The lower bound holds over **every ordered field** with the same rational constant, including non-Archimedean fields. The balanced Hermite rational near-order families attain the sharp real rate
\[
 \inf_{W\le R}\delta_{\mathrm{full}}
   =\Theta_p(R^{-1/(p-4)}),\qquad
 \inf_{W\le R}\delta_{\mathrm{sp}}
   =\Theta_p(R^{-1/(p-4)})
 \quad(R\to\infty),
\]
where \(\delta_{\mathrm{full}}\) is the maximum factorial-relative residual of all rooted trees through order \(p\). The earlier coefficient-cap result has exponent \(2/(p-4)\); the absolute path sum is a distinct conditioning measure. It sums the magnitudes of products along tableau dependency paths before cancellation, rather than measuring only the stability polynomial. Any fixed positive weight on each path length gives the same exponent by finite norm equivalence. The maximum with one is necessary only to include degenerate inconsistent tableaux.

There is also an exact consequence over arbitrary nonzero commutative unital rings: the same small set of order conditions already excludes \(p\) explicit stages of order \(p\).

## 1. Which order conditions are needed?

Let \(\mathbf c\coloneqq A\mathbf1\) and \(C\coloneqq\operatorname{diag}(\mathbf c)\). For nonnegative \(r,j,k\) with \(n=r+j+k+1\le p\), consider both weight vectors
\[
 A^r C^j A^k\mathbf1,\qquad C^r A^k C^j\mathbf1 .
 \tag{2}
\]
They correspond to successively extending a rooted tree (applying \(A\)) and adjoining a leaf to its root (applying \(C\)). Their tree factorials are respectively
\[
 \frac{n!\,k!}{(j+k)!},\qquad
 \frac{n\,(j+k)!}{j!}.
\]
Let \(\delta_{\mathrm{sp}}\) be the maximum of \(|t!\,\mathbf b^T\boldsymbol\Phi_t(A)-1|\) for these trees. There are at most \(2\binom{p+2}{3}\) conditions, including duplicates. The full chain and the ordinary abscissa moments are included. In the lower-bound proof write \(\delta=\delta_{\mathrm{sp}}\).

The strategy is to select a polynomial-weighted linear functional whose ideal elementary weight is bounded away from zero but whose support reduces to one explicit dependency path, or to that path plus a few controlled side terms. The factors in the selected polynomials become small when abscissae are forced close to the endpoints 0 and 1. A lower bound on the absolute path sum then follows directly.

For polynomials \(U,V\) and integer \(\ell\ge0\) with
\(\deg U+\deg V+\ell\le p-1\), the second family in (2) implies
\[
 \left|\mathbf b^T U(C) A^\ell V(\mathbf c)
          -\int_0^1U(t)\mathcal I^\ell V(t)\,dt\right|
 \le \delta\,\|U\|_1\|V\|_1,
 \qquad \mathcal I V(t)\coloneqq\int_0^tV(s)\,ds .
 \tag{3}
\]
Here \(\|\cdot\|_1\) is the sum of absolute polynomial coefficients. All integrals denote the algebraic polynomial operations \(t^n\mapsto t^{n+1}/(n+1)\) and \(t^n\mapsto1/(n+1)\); therefore (3) is an ordered-field identity/estimate, not an analytic integration assumption. For the endpoint polynomials its exact ideal value is
\[
 \int_0^1(t-1)^v\mathcal I^\ell(t^u)\,dt
    =(-1)^v\frac{u!v!}{(u+v+\ell+1)!}.
 \tag{4}
\]
This follows from repeated polynomial integration by parts. Every main moment selected below has \(u+v+\ell+1=p\), so the ideal absolute value is at least \(1/p!\).

Strict lower triangularity gives \((A^\ell)_{ij}=0\) if \(i-j<\ell\), for \(\ell>0\). Moreover,
\[
 |b_i(A^\ell)_{ij}|\le |b_i|(|A|^\ell)_{ij}\le W.
 \tag{5}
\]
If \(V(t)=\prod_{q<j}(t-c_q)\), \(U(t)=\prod_{q>i}(t-c_q)\), and \(\ell=i-j>0\), the moment in (3) consists of exactly the pair \(j\to i\): the input support starts at \(j\), \(A^\ell\) shifts it at least to \(i\), and the output mask vanishes after \(i\). Its total degree plus \(\ell\) is exactly \(p-1\). No distinct-abscissa assumption is needed.

## 2. A restriction on the order of abscissae

We first show, using only the first family in (2), that abscissae separated by at least two stages satisfy
\[
 |c_i(c_j-1)|\le K\delta(1+|c_i|)(1+|c_j|)
       \qquad (1\le i<j\le p,\ j-i\ge2),
 \tag{6}
\]
with an explicit rational constant \(K\) depending on \(p\).

For \(m=i+2\) or \(m=i+3\), write the effective row and tall-chain vector as
\[
 \boldsymbol\beta^T\coloneqq p!\,\mathbf b^T\!A^{p-m},
 \qquad
 \mathbf e\coloneqq A^{i-1}\mathbf1.
 \tag{7}
\]
They vanish after \(m\) and before \(i\), respectively. Write \(a=c_i,\ d=c_m\); for \(m=i+3\) also \(b=c_{i+1}\). Define \(F(t)=t-a\) for \(m=i+2\) and \(F(t)=(t-a)(t-b)\) for \(m=i+3\). Consider the four moments
\[
 \begin{aligned}
 P&=\boldsymbol\beta^T\! A^{m-i}\mathbf e,&
 Q&=\boldsymbol\beta^T(C-dI) F(C)\mathbf e,\\
 J&=\boldsymbol\beta^T\! A F(C)\mathbf e,&
 L&=\boldsymbol\beta^T(C-dI)A^{m-i-1}\mathbf e .
 \end{aligned}
\]
Strict lower triangularity and the indicated masks imply \(PQ=JL\) exactly: \(P\) is the adjacent path \(i\to m\), \(J\) is \(m-1\to m\) with the factor \(F(c_{m-1})e_{m-1}\), \(L\) is the adjacent path \(i\to m-1\) with the output factor \(c_{m-1}-d\), and \(Q\) is the single remaining diagonal stage \(m-1\). Multiplication gives the same scalar products, even if a factor vanishes. Their grade budgets are all \(p\) and their monomial terms belong to (2).

Normalize each factor \(t-x\) by \(1+|x|\). Write
\[
 \gamma(x)\coloneqq\frac{x}{1+|x|},\qquad
 \sigma(x)\coloneqq\frac1{1+|x|},\qquad
 \lambda(x)\coloneqq\gamma(x)-\sigma(x).
 \tag{8}
\]
The normalized affine polynomial \(\sigma(x)t-\gamma(x)\) has coefficient mass one. The support identity remains exact. The ideal value of \(P\) is 1. For distance two, the ideal values of \(J,L,Q\) are
\[
 \begin{aligned}
 J_*&=i\sigma(a)-p\gamma(a),\\
 L_*&=(i+1)\sigma(d)-p\gamma(d),\\
 Q_*&=i(i+1)\sigma(a)\sigma(d)
      -pi[\gamma(a)\sigma(d)+\sigma(a)\gamma(d)]
      +p(p-1)\gamma(a)\gamma(d).
 \end{aligned}
\]
They follow by expanding the polynomials and using the first factorial formula in (2). Hence \(J_*L_*-Q_*=p\gamma(a)\lambda(d)\). For distance three, the corresponding ideal values are
\[
 \begin{aligned}
 J_*={}&i(i+1)\sigma(a)\sigma(b)
       -pi[\gamma(a)\sigma(b)+\sigma(a)\gamma(b)]
       +p(p-1)\gamma(a)\gamma(b),\\
 L_*={}&(i+2)\sigma(d)-p\gamma(d),\\
 Q_*={}&i(i+1)(i+2)\sigma(a)\sigma(b)\sigma(d)\\
       &-pi(i+1)[\gamma(a)\sigma(b)\sigma(d)+
                    \sigma(a)\gamma(b)\sigma(d)+\sigma(a)\sigma(b)\gamma(d)]\\
       &+p(p-1)i[\gamma(a)\gamma(b)\sigma(d)+
                    \gamma(a)\sigma(b)\gamma(d)+\sigma(a)\gamma(b)\gamma(d)]\\
       &-p(p-1)(p-2)\gamma(a)\gamma(b)\gamma(d).
 \end{aligned}
\]
Then
\[
 J_*L_*-Q_*=-p\lambda(d)
 [2(p-1)\gamma(a)\gamma(b)-i(\gamma(a)\sigma(b)+\gamma(b)\sigma(a))].
\]
For \(\delta\le1\), a normalized moment's ideal magnitude is at most \(p!\) and its error at most \(p!\delta\). The exact product identity therefore bounds either ideal defect by \(D\delta\), where \(D\coloneqq6(p!)^2\).

Distance two controls \(|\gamma(b)\lambda(d)|\le D\delta\). The distance-three formula and triangle inequality give \(|\gamma(a)\sigma(b)\lambda(d)|\le(3p+1)D\delta\); adding the bound for \(|\gamma(a)\gamma(b)\lambda(d)|\), and using \(\sigma(b)+|\gamma(b)|=1\), yields \(|\gamma(a)\lambda(d)|\le(3p+2)D\delta\). There is no division by a middle clock.

Longer gaps propagate because \(|\gamma(x)|+|\lambda(x)|\ge1/2\). For an intermediate \(k=i+2\) and \(j-k\ge2\),
\[
 \tfrac12|\gamma(c_i)\lambda(c_j)|
 \le|\gamma(c_i)\lambda(c_k)|+|\gamma(c_k)\lambda(c_j)|.
\]
Induction on the gap proves (6), for example with \(K=2^{p+1}(3p+4)D\). The relation is automatic if \(i=1\) or \(\delta\ge1\). Thus this step uses no Archimedean or compactness assumption.

## 3. Select endpoint clusters with a uniform finite gap

Choose the positive rational constants
\[
 \begin{gathered}
 B=2\cdot3^p,\qquad
 \eta_0=\rho=\frac1{1024(p+1)p!\,3^p},\qquad
 \eta_q=\eta_0\rho^q\quad(0\le q\le p+1),\\
 \eta_*=\eta_{p+1},\qquad
 \delta_0=\min(\eta_0,\eta_*^2/(12K)).
 \tag{9}
 \end{gathered}
\]
It suffices to prove the bound for \(\delta\le\delta_0\), since otherwise \(W\ge1\).

The \(p\) distances \(\min(|c_i|,|c_i-1|)\) cannot occupy all \(p+1\) disjoint half-open annuli \((\eta_{q+1},\eta_q]\), \(0\le q\le p\). Choose an empty annulus. Label each abscissa 0 if \(|c_i|\le\eta_{q+1}\), 1 if \(|c_i-1|\le\eta_{q+1}\), and middle otherwise. A middle clock has both distances \(>\eta_q\), and the endpoint labels are disjoint.

A clock not labelled 0 has \(|\gamma|\ge\eta_*/2\), and one not labelled 1 has \(|\lambda|\ge\eta_*/3\), directly from (8). Since \(K\delta\le\eta_*^2/12\), (6) implies:
- A clock not labelled 0 forces every clock at least two stages later to be labelled 1.
- A clock not labelled 1 forces every clock at least two stages earlier to be labelled 0.

Moreover the forced endpoint deviations are bounded by \(R\delta\), where \(R\coloneqq6K/\eta_*\). Call these endpoint clocks regular; \(c_1=0\) is always regular. Every endpoint clock, regular or not, has deviation at most \(\eta_0\). For a zero and a one separated by at least two stages, (6) gives the product estimate \( |c_i|\,|c_j-1|\le3K\delta\). Hence the corresponding enlarged deviations \(|c_i|+R\delta\) and \(|c_j-1|+R\delta\) have product at most \(S\delta\) and individually are at most \(T\), where
\[
 S\coloneqq3K+2R+R^2,\qquad T\coloneqq1+R .
 \tag{10}
\]
Differences between regular clocks at the same endpoint are at most \(2R\delta\); a difference of a regular clock and any other clock of that endpoint is bounded by the latter's enlarged deviation.

These facts restrict label strings to precisely the following types. Here \(a,d\) denote middle labels, and \(0^h,1^N\) are blocks of consecutive endpoint labels.
1. All zero labels. The first \(p-2\) are regular.
2. \(0^h a d1^N,\ 0^h a0\,1^N,\ 0^h1a1^N,\ 0^h10\,1^N\) with \(h+N=p-2\). Both outer blocks are regular.
3. \(0^h a1^N\) with \(h+N=p-1\). The last zero and first one may be nonregular; all other endpoint clocks are regular. If both these clocks occur their enlarged deviations have product at most \(S\delta\).
4. \(0^h1^N\), \(h+N=p\), \(h,N\ge1\). Only the last two zeros and first two ones may be nonregular.

In each type \(h\ge1\), since \(c_1=0\). To see completeness, start at the first nonzero-labelled stage, if present. Our implication forces every stage beyond its immediate successor to be labelled 1 and regular. If that successor is not labelled 1, it forces every preceding stage except its immediate predecessor to be regular zero. If the successor is 1 or absent, the string is a monotone endpoint string or has a single middle stage. This classification does not assume bounded middle clocks.

## 4. Strategy for the main moment

We will select \(U,V,\ell>0\) with combined degree plus \(\ell=p-1\), using only polynomial factors \(t-c_k\) from endpoint clocks. By (3), every such moment has magnitude at most \(B\), since each factor has coefficient mass at most 3. Replacing all its factors by the corresponding powers of \(t\) and \(t-1\) changes its ideal value by at most \(p\eta_0 3^p\) (telescope the products). Thus the main moment \(P=\mathbf b^T U(C)A^\ell V(\mathbf c)\) has
\[
 |P|\ \ge\ \frac1{p!}-3^p(\delta+p\eta_0)
        \ \ge\ \frac1{p!}-\frac1{1024p!}
 \tag{11}
\]
by (4) and (9).

For each geometry we arrange that a distinguished pair \(j\to i\) has small mask product, and the remaining terms together have magnitude at most \(1/(8p!)\). The distinguished term is \(b_i U(c_i)(A^\ell)_{ij}V(c_j)\). Once
\[
 |U(c_i)V(c_j)|\le G\delta^{p-4},
 \qquad G\coloneqq4(2R+1)^p(S+1)^2(T+1)^2
 \tag{12}
\]
is established, its magnitude is at most \(W G\delta^{p-4}\) by (5). Comparison with (11) proves the desired lower bound.

### 4.1. All-zero and two-special-stage geometries

For all zero labels, take \(j=p-2,i=p,\ell=2\) with the full prefix and suffix masks of Section 1. This isolates one pair. The product at its endpoints has \(p-3\) regular-difference factors, at most \((2R\delta)^{p-3}\). This is bounded by (12), since \(\delta\le1\).

For type 2 with \(N\ge1\), take \(j=h,i=h+3,\ell=3\) with full prefix/suffix masks. Only the distinguished pair survives. Both ends are regular, with respectively \(h-1\) and \(N-1\) regular-difference factors; their sum is exactly \(p-4\). If \(N=0\), take \(j=h,i=p,\ell=2\), whose sole mask has \(p-3\) regular-difference factors. Again (12) and no side terms.

### 4.2. One middle clock between endpoint clusters

The boundary cases also give isolated pairs by using full prefix/suffix masks. If \(h=1\), take \(j=1,i=4,\ell=3\); the suffix has \(p-4\) regular-difference factors. If \(N=1\) and \(h\ge2\), take \(j=h-1,i=p,\ell=3\); the prefix has \(h-2=p-4\) regular-difference factors. If \(N=0\), take \(j=h-1,i=p,\ell=2\); the prefix has \(p-3\) such factors.

For \(h,N\ge2\), denote the last zero, middle clock, and first one by \(v=c_h,a=c_{h+1},w=c_{h+2}\). Take \(j=h-1,i=h+3,\ell=2\); the two distinguished endpoint clocks are regular. Define prefix/suffix and whole-cluster polynomials
\[
 \begin{aligned}
 F(t)&=\prod_{k<j}(t-c_k),& H(t)&=\prod_{k\le h}(t-c_k),\\
 L(t)&=\prod_{k>i}(t-c_k),& D(t)&=\prod_{k>h+1}(t-c_k).
 \end{aligned}
\]
Set \(V(t)=F(t)(t-v)\), \(U(t)=L(t)(t-w)\). Thus \(V\) is the whole head product except for the factor at \(j\), and \(U\) the whole tail product except at \(i\). Their combined degree plus 2 is \(p-1\). The only possible pairs are \(j\to h+1,\ j\to i,\ h+1\to i\), by strict lower triangularity of \(A^2\).

At the selected endpoints there are \(h-2+N-2=p-5\) regular-difference factors and the two possibly slow factors \(c_j-v,\ c_i-w\). The latter have product at most \(S\delta\) by (10). This proves (12).

The other two contributions equal the isolated moments
\[
 \mathbf b^T D(C)A^2 F(\mathbf c),\qquad
 \mathbf b^T L(C)A^2 H(\mathbf c)
\]
multiplied respectively by \((c_j-v)/(a-c_i)\) and \((c_i-w)/(a-c_j)\). These are exact identities from the same pair supports; the denominators compare a middle clock to an endpoint, never two same-cluster clocks. Both ratios have absolute value at most
\[
 \frac{2\eta_{q+1}}{\eta_q-\eta_{q+1}}\le4\rho.
\]
Both isolated moments have degree budget \(p-1\) and magnitude at most \(B\). The total side contribution is therefore at most \(8B\rho\le1/(8p!)\).

### 4.3. Monotone endpoint string

Suppose the labels are \(0^h1^N\). Choose \(j=h-\min(2,h-1)\), and \(i=h+3\) if \(N\ge3\), otherwise \(i=p\). There are \(l_0=h-j\in\{0,1,2\}\) head stages after \(j\) and \(l_1=i-h-1\in\{0,1,2\}\) tail stages before \(i\). Stage \(j\) is regular; if \(N\ge3\), stage \(i\) and its successors are regular.

Write \(H,D\) for the whole head and tail products, and \(F,L\) for the prefix before \(j\) and suffix after \(i\). Select \(V=H/(t-c_j)\) and \(U=D/(t-c_i)\), where the notation means omission of the indicated factor, not pointwise division. Use \(\ell=1\). The only possible contributions are the main pair \(j\to i\), at most two head-internal \(j\to o\) for \(j<o\le h\), and at most two tail-internal \(s\to i\) for \(h<s<i\).

**Main pair.** When \(N\ge3\), the regular factors number \(p-l_0-4\). Pair the last two head zeros at \(h-1,h\), when present after \(j\), with the first two tail ones at \(h+1,h+2\), respectively. If \(l_0=1\) use the second pair only. Each paired product supplies a factor at most \(S\delta\) by (10); any unpaired slow factor is at most \(T\). This gives \(p-4\) factors of \(\delta\). If \(N=2\), \(h\ge3\); the regular head factors number \(p-5\). With enlarged zero deviations \(X,Y\) and one deviations \(S_1,T_1\), the remaining factor product is at most \(XY(S_1+T_1)\le2ST\delta\), since \(XS_1,YT_1\le S\delta\). If \(N=1\), the prefix contributes \(p-4\) regular factors, and two enlarged zero deviations are bounded by \(T\). The constant \(G\) in (12) dominates all these bounds.

**Head-internal terms.** For \(l_0=0\) there are none. For \(l_0=1\), let \(x=c_{j+1}\). The contribution is the isolated moment \(\mathbf b^T D(C)A F(\mathbf c)\) times \((c_j-x)/(x-c_i)\), of magnitude at most \(4B\eta_0\). The denominator is a cross-endpoint difference with magnitude at least \(1-2\eta_0\ge1/2\).

For \(l_0=2\), put \(x=c_{j+1},y=c_{j+2}\) and consider two moments
\[
 \begin{aligned}
 K_0&=\mathbf b^T D(C)A(C-xI)F(\mathbf c),\\
 K_1&=\mathbf b^T D(C)(C-yI)A F(\mathbf c).
 \end{aligned}
\]
They are bounded by \(B\) from (3). The first contains only pairs \(j\to j+1,j+2\), and the second only the pair \(j\to j+1\). Write
\(H_z=b_oD(z)a_{o,j}F(c_j)(c_j-x)\) for \(o=j+1,j+2\), \(z=x,y\). Then \(K_0=H_x+H_y\) and \(H_x(x-y)=(c_j-x)K_1\). Hence the sum of the original two contributions is exactly
\[
 \begin{aligned}
 (c_j-y)\left(\frac{H_x}{x-c_i}+\frac{H_y}{y-c_i}\right)
 = (c_j-y)\left[\frac{K_0}{y-c_i}-
      \frac{(c_j-x)K_1}{(x-c_i)(y-c_i)}\right].
 \end{aligned}
\]
All divisions are by cross-endpoint differences (at least \(1/2\) in magnitude). The total head contribution is bounded by \(2\eta_0(2B+8\eta_0 B)\le8B\eta_0\). This includes repeated abscissae \(x=y\).

**Tail-internal terms.** The reverse calculation does not require nonzero weights or a weighted transpose. If \(l_1=1\), with \(u=c_{i-1}\), the contribution is \(\mathbf b^T L(C)A H(\mathbf c)\) times \((c_i-u)/(u-c_j)\), bounded by \(4B\eta_0\). If \(l_1=2\), put \(u=c_{i-2},w=c_{i-1}\) and take
\[
 \begin{aligned}
 K'_0&=\mathbf b^T L(C)(C-wI)A H(\mathbf c),\\
 K'_1&=\mathbf b^T L(C)A(C-uI)H(\mathbf c).
 \end{aligned}
\]
For \(s=i-2,i-1\), \(z=u,w\), write \(Z_z=b_iL(c_i)(c_i-w)a_{i,s}H(z)\). Again \(K'_0=Z_u+Z_w\) and \(Z_w(w-u)=(c_i-w)K'_1\). The two contributions sum to
\[
 \begin{aligned}
 (c_i-u)\left(\frac{Z_u}{u-c_j}+\frac{Z_w}{w-c_j}\right)
 = (c_i-u)\left[\frac{K'_0}{u-c_j}-
      \frac{(c_i-w)K'_1}{(w-c_j)(u-c_j)}\right].
 \end{aligned}
\]
The same bound \(8B\eta_0\) follows. Thus the combined head and tail contributions are at most \(16B\eta_0\le1/(8p!)\).

## 5. Conclusion of the lower bound

All clock strings have been covered. By (11) the selected moment has magnitude at least \(1/p!-1/(1024p!)\), while the side terms have total magnitude at most \(1/(8p!)\). The distinguished term therefore has magnitude at least \(1/(2p!)\). From (5) and (12) it is at most \(W G\delta^{p-4}\). Thus the constant in (1) may be taken as the positive rational
\[
 K_p=\min\left(\delta_0^{p-4},\,\frac1{2p!\,G}\right).
 \tag{13}
\]
This proof is entirely finite over ordered fields. The deliberately conservative constants are not meant as practical numerical estimates.

## 6. Matching upper bound from the balanced Hermite construction

Use the previously established balanced Hermite near-order families, with positive rational parameter \(t\to0\) and bounded transformed coefficients:
\[
 A=T\widehat A T^{-1},\qquad
 \mathbf b^T=\widehat{\mathbf b}^T T^{-1}.
 \tag{14}
\]
Here \(T\) is the lower triangular, block diagonal Newton evaluation matrix, and the transformed \(\widehat A\) is strictly lower triangular. We bound each absolute product along a physical dependency path (including its terminal output weight) before summing; the number of paths is finite for fixed \(p\).

For **even** \(p=2r+2\), the construction has two endpoint blocks of \(r\) nodes with uniform \(t\)-separation, and two fixed singleton interior stages. Put \(d=r-1\). Within an endpoint block, \(T=L\,\operatorname{diag}(1,t,\ldots,t^d)\), with \(L,L^{-1}\) uniformly bounded since the normalized nodes are distinct constants. The physical intra-block entries are bounded: the diagonal conjugation of a strictly lower matrix has factors \(t^{u-v}\) for \(u>v\). A cross-block entry out of an endpoint block has pole at most \(d\) (only its source inverse contributes negative powers); a singleton source is bounded. Output weights in an endpoint block have pole at most \(d\). Every directed path is chronologically block-nondecreasing, so at most one initial endpoint exit and one final tail weight contribute poles. Consequently \(W=O_p(t^{-2d})\). The proved family's full residual is \(\Theta_p(t)\), so \(W\delta_{\mathrm{full}}^{p-4}=O_p(1)\).

For **odd** \(p=2r+1\), put \(d=2r-3\). Its head nodes are
\[
 0,t^2,\ldots,(r-2)t^2,-t,
\]
followed by one fixed singleton and tail nodes \(1+t,1,1+t^2,\ldots,1+(r-2)t^2\). The first \(r-1\) head nodes have Newton column exponents \(2j\), and their normalized lower evaluation block and its inverse are bounded. Physical internal entries within that fast head are bounded. At the final slow head node \(-t\), Newton column \(u\) is \(O(t^u)\), and a fast-source inverse row \(v\) is \(O(t^{-2v})\). Since \(v<u\) by strict lower triangularity, an entry into the slow row is \(O(t^{3-r})\). The inverse column for the slow evaluation node has only its final component nonzero and pole at most \(r-1\): every Lagrange denominator gap there is order \(t\). Other inverse columns have pole at most \(d\), with one gap of order \(t\) and at most \(r-2\) of order \(t^2\), by cardinal polynomial conversion to the Newton basis.

A physical path that stays in the fast head until exit/output costs at most \(t^{-d}\) from that head. Passing through the slow head uses at most the pole \((r-3)+(r-1)=2r-4\le d\). There can be no second visit to that stage or to the head after exiting. In the tail the factorization is \(T=L\,\operatorname{diag}(1,t,t^3,\ldots,t^{2r-3})\), again with bounded \(L,L^{-1}\): one gap is order \(t\), the other gaps order \(t^2\), and the normalized diagonal is nonzero. Strict triangularity bounds its internal entries, and its output weights have pole at most \(d\). The singleton costs no negative pole. Thus \(W=O_p(t^{-2d})\), including \(r=2\), while the family's full residual is \(\Theta_p(t^2)\). Again \(W\delta_{\mathrm{full}}^{p-4}=O_p(1)\).

These two estimates and (1), with \(\delta_{\mathrm{sp}}\le\delta_{\mathrm{full}}\), prove both sharp real envelopes. The upper estimates are algebraic rational-function bounds and hold for sufficiently small positive rational-parameter specializations in any ordered coefficient field. The all-cap fractional-power envelope is asserted over the reals; an arbitrary ordered field need not contain the relevant root scales.

## 7. An exact corollary over every nonzero commutative unital ring

Suppose the two families (2) hold exactly for a \(p\)-stage explicit tableau over a nonzero commutative unital ring. The complete chain forces \(p!\) to be a unit. Pass to any residue field at a maximal ideal; its characteristic is zero or greater than \(p\), and all the order conditions survive. The raw, unnormalized distance-two and distance-three moment identities of Section 2 apply algebraically. Their defects are respectively \(p a(d-1)\) and \(-p(d-1)[2(p-1)ab-i(a+b)]\). Distance two therefore gives \(b(d-1)=0\) for the middle clock in the distance-three identity. The latter reduces to \(pi a(d-1)=0\). Cancel the units \(p,i\) to obtain \(a(d-1)=0\). Longer gaps propagate using \(1=c_k+(1-c_k)\).

Thus in this field the clocks themselves, not just approximately, have the contiguous strings of Section 3, with 0 and 1 denoting literal endpoint values and middle denoting values different from both. All the polynomial support calculations in Section 4 remain exact. The distinguished mask product vanishes: the regular-difference factors are zero, and \(p-4\ge1\). Every side term also vanishes by its correction identity with equal endpoint clocks; the only denominators are cross-endpoint or middle-to-endpoint differences, which are nonzero in the field. But the selected moment has exact ideal value (4), a nonzero signed factorial ratio because all factorial indices are at most \(p\). This contradiction rules out \(p\) stages. Fewer stages are excluded by the complete chain.

This exact argument requires neither ordering nor any approximation estimates. It may also be a simpler route to a native Lean theorem than formalizing the full quantitative coefficient-cap analysis.

## Verification and scope

The analytical proof, including the finite arbitrary-ordered-field refinement, the exact ring corollary, and every pole estimate, was independently audited by the benchmark research lane with no gap identified. The accompanying exact SymPy/rational replay checks both tree factorial families, all moment/support index budgets for \(5\le p\le30\), the two-term correction identity, the raw normalized chronology identities, the pole budgets, and every rational constant/margin used in the finite proof. The finite check is supplementary to the all-\(p\) proof, not a replacement for it. No Lean verification claim is made.

The path sum is a conventional-model tableau quantity, not a universal floating-point error bound or an implementation-invariant ranking of real ODE computations. In particular, the result demonstrates a conditioning obstruction for *ordinary* \(p\)-stage tableaux approaching order \(p\), not an obstruction to evaluating a lifted polynomial/jet formulation without subtraction of coalescing physical stage samples.
