# No order twelve in the nonresonant rank-four exterior F5 Jacobi sheets

**Result and scope.** The real nineteen-stage \(5+14\) exterior F5 chart cannot reach order twelve on its nonresonant rank-four Jacobi sheets. The proof uses the ordinary order conditions, the literal first three honest rows, and scalar quadrature, not a numerical late fit. It concerns the five-row classical RK4 derivative decoder (four stages plus its evaluation row), an initial rough site \(a\ne0,1\), eleven distinct honest nonendpoint reflected clocks, its signed mirror just before the retained reflected-zero endpoint, a nonzero terminal score, and the previously stated actual rank-one grade-five honesty and canonical \(D_0=-\nu,D_1=-a\nu,D_2=-(2av/3)\nu\) with the actual \(N\) relation. Old head outputs other than the scalar origin have zero weight. All honest scores are nonzero, but need not be positive.

The cofactor hypotheses below identify the rank-four common-real-factor and the coprime degree-drop sheets of that chart. This packet excludes **every honest-node coincidence with a root of \(k_5\)**, including an honest node at the common root. It treats the two endpoint roots \(\zeta=0,1\) separately. It is not an unrestricted result about all explicit nineteen-stage tableaux.

## The actual spaces and required adjoints

Use \(T=1-c\), \(K=T(T-1)\), \(Q=K^2\), and \(Jg(T)=\int_T^1 g(s)\,ds\). Let \(E\) evaluate a polynomial on the thirteen base coordinates, the rough site, eleven honest clocks and the retained endpoint. For an original tree \(t\), use its normalized profile \(\mathbf F_t=(t!/|t|)\boldsymbol\Phi_t(A)\), and let \(z(\mathbf F_t)\) be its base profile minus evaluation of the quadratic decoder applied to its five head values. Let \(S_m\) be the span of these compensated sources from actual trees of size at most \(m\). The base matrix is \(B\), the rough vector is \(e_r\), and \(L=Be_r\). Write \(\Delta\) for mirror minus rough profile; \(\nu\) is supported on the eleven honest clock coordinates. The scalar scores \(\lambda\) used for \(B\) have zero rough entry because the two rough scalar contributions cancel; include the separate scalar-origin score when taking scalar moments.

Suppose order twelve holds. For \(j\ge1\) and \(n=|t|\le11-j\), the actual marked root and scalar moment identities give
\[
 0=\mathbf b^{\mathsf T}T^jA\mathbf F_t
  -\mathbf b^{\mathsf T}\frac{T^{j+1}}{j+1}\mathbf F_t
  = D_j z(\mathbf F_t)+a^j\nu z(\mathbf F_t)
    +\frac{a^{j+1}}{j+1}\Delta(\mathbf F_t).
\]
Here \(D_{j,i}=\sum_k\lambda_k T_k^j B_{ki}-\lambda_i T_i^{j+1}/(j+1)\) is the literal pure base adjoint. For the first equality, expand reflected marks in ordinary leaf marks and use integration by parts on the scalar ideal profile \((1-T)^{n-1}\). The same integration by parts cancels the decoded quadratic in the second equality. The signed score at the mirror supplies the two indicated terms; the retained endpoint's extra transmission is multiplied by \(T_w^j=0\). The scalar-origin contribution agrees with the decoder at the origin. These are not inferred from a fitted output row.

Taking \(j=1\) and using \(D_1=-a\nu\) gives \(\Delta=0\) through size ten. Literal extension satisfies \(\Delta(\mathbf F_{[t]})=-n\nu z(\mathbf F_t)\), so \(\nu S_9=0\). In particular **\(D_j S_6=0\) for every \(j=1,\ldots,5\)**: even \(j=5,n=6\) uses only order twelve. Also \(D_j S_5=0\) for \(j\le6\), including \(j=0\) by the canonical identity. The literal third adjoint kills \(S_8\), and leaf marks give that \(\nu,T\nu,T^2\nu,D_3,TD_3\) all kill \(S_7\).

The four true short profiles in the fifth-tail proof span \(E(KP_3)\) in \(S_6\): after dividing by \(K\), they are \(1/2-T,\ T^2-3T+5/4,\ T^2-3T+9/8,\ -T^3+4T^2-6T+17/8\). Extending the first puts \(e_r\) in \(S_5\) by \(BEQ'=-EQ+Q(a)e_r\). Thus \(L=Be_r\) belongs to \(S_6\), and extending \(EK\) gives \(EJK\in S_6\) from \(BEK=EJK+\kappa L-JK(a)e_r\). Since \(JK(0)=-1/6\), this adds the missing constant term after dividing by \(1-T\); thus
\[
                         E((1-T)P_4)\subset S_6.
\]
The decoder correction from literal extension is cubic, with both endpoints zero: its integrated value at the old endpoint equals the actual classical RK4 output row. Such corrections are already in the short polynomial source space. Mirror differences are zero at the relevant grades. Consequently \(BS_6\subset S_7\). Leaf marking gives \(TL\in S_7\).

The moments \(\sum_i\lambda_i T_i^j L_i=0\) for \(j\le6\) follow by applying these \(D_j\) to \(e_r\). The two square identities \(\sum_i\lambda_i L_i^2=\sum_i\lambda_i T_i L_i^2=0\) are also actual order conditions. For this, choose a formal combination of original normalized profiles of sizes at most five whose compensated source is \(e_r\). On the honest stages every such profile is its scalar ideal value, since its immediate children have sizes at most four and the rank-one honesty pays every size-four primitive on the honest and retained stages. The decoded quadratic for the combination therefore equals its scalar ideal polynomial on the eleven honest nodes, and hence identically. Its primitive error there is precisely \(Be_r=L\). The signed primitive errors coincide at the two rough sites because \(\nu\) kills their source, and the old origin primitive error is zero. Squaring the primitive error and marking once uses only roots with two children of sizes at most five and at most one added leaf. Each cross term with a scalar ideal is the corresponding leaf-marked root, also of size at most twelve. This proves both displayed identities without a sign restriction on \(\lambda\).

## The rank-four room

Let \(P=\prod_i(T-T_i)\) on the eleven honest clock labels. In the common-real-factor branch the four annihilator rows on honest coordinates have span
\[
                 \frac{T(T-\zeta)P_3}{K P'}.
\]
For the coprime simultaneous degree-drop branch their span is \(T P_3/(KP')\). These are the actual cofactor spaces of the preceding grade-seven filter; the affine \(D_3/\nu\) case is outside the assumptions and already has its separate distinct-tail veto. In either case the rows vanish at the rough coordinate and retained endpoint. Thus every \(X\in S_7\), restricted just to honest clocks, is of the form
\[
 X_i=\frac{1-T_i}{R(T_i)}V(T_i),\qquad V\in P_6,\qquad
 R(T)=
 \begin{cases}
 T-\zeta,&\text{common-root sheet},\\
 1,&\text{degree-drop sheet}.
 \end{cases}
\]
Indeed the vector \(R(T_i)X_i/(1-T_i)\) is perpendicular to the four independent cofactor rows of degrees zero through three. The evaluations of \(P_6\) have dimension seven and are perpendicular by the degree-nine barycentric identity, so they are the entire perpendicular space.

Applying this to \(L,TL\) lowers the quotient degree by one (both \(V\) and \(TV\) have degree at most six because there are eleven distinct nodes). Thus \(R(T_i)L_i=p_*(T_i)\) with \(p_*(1)=0,\ \deg p_*\le6\). Take its discrepancy at the retained endpoint. The two square identities and the \(L\) moments on \(p_*\) give
\[
                   \lambda_w L_w(R(0)L_w-p_*(0))=0 .
\]
If \(L_w\ne0\), the polynomial relation extends to that endpoint and to the origin. The \(L\) moments tested on \(p_* /(1-T)\) now give \(\int_0^1(1-T)(p_* /(1-T))^2=0\). This forces \(p_*=0\), contrary to the nonzero first honest \(L_b\) and nonresonance. Thus \(L_w=0\). Testing \(R(T)L=p_*\) against \(T P_4\) gives Jacobi orthogonality for weight \(T(1-T)\). In particular
\[
 p_*=A_*p,\quad p=(1-T)k_5,\quad
 k_5=(2T-1)(66T^4-132T^3+84T^2-18T+1),\quad A_*\ne0.
\]
The five Jacobi zeros are distinct in \((0,1)\). The same zeroth identity for \(R(T)L\) fixes the terminal score to \(1/42\) (equivalently use the exact seven-node Lobatto rule on \(p\), where all other values are zero). The five interior Lobatto weights, denoted \(m_\sigma\), are nonzero. This is a scalar comparison rule, not a positivity assumption on the tableau weights.

## Eliminating every late column

Take **any** \(g\in(1-T)P_4\) and form \(X=B(Eg-g(a)e_r)\); this is an actual \(S_7\) vector. On the eleven honest nodes write \(X=(1-T)V/R\) as above. By the five distinct adjoint indices \(j=1,\ldots,5\),
\[
  \sum_{\rm honest}\lambda_i T_i^j X_i
  =\int_0^1\frac{T^{j+1}}{j+1}g(T)\,dT
  =\int_0^1 T^j Jg(T)\,dT.
\]
The left comes from \(D_j(Eg-g(a)e_r)=0\); the rough score is zero and the terminal term vanishes. The scalar RHS has degree at most eleven and \(g(1)=0\), so there is no omitted origin term. The last equality is ordinary polynomial integration by parts. The five RHS integrals can be evaluated by the seven-node Lobatto rule, with **only interior weights** contributing, since \(j\ge1\) and \(Jg(1)=0\).

The **LHS uses the same five interior weights** and the predicted values \((1-\sigma)V(\sigma)/R(\sigma)\). Here is why in each nonresonant case.
1. If \(R=T-\zeta\), \(\zeta\notin\{0,1\}\), \(\zeta\) is not a Jacobi root and does not coincide with any honest clock. The actual scalar rule and Lobatto agree on \(1/(T-\zeta)\): apply the first \(L\) moment to \(T(1-T)k_5(T)/(T-\zeta)\), whose pole residue at \(\zeta\) is nonzero. The two rules give zero on this function (for Lobatto it vanishes at all seven nodes), and agree on its polynomial part. Dividing \(T^j(1-T)V(T)/(T-\zeta)\) by \(T-\zeta\) gives a polynomial of degree at most \(j+6\le11\) plus this same simple pole. Both endpoints have zero value for \(j\ge1\).
2. If \(\zeta=0\), \(T^j(1-T)V/T\) is a polynomial of degree at most eleven and vanishes at the origin \(T=1\). Its potentially omitted value at \(T=0\) is multiplied by \(1/42\) in both scalar rules, so it cancels.
3. If \(\zeta=1\), the quotient is \(-T^jV\), degree at most eleven, and vanishes at \(T=0\). The actual origin score equals \(1/42\): \(L_i=-A_* k_5(T_i)\) on honest nodes, and the zeroth \(L\) moment, combined with \(\int k_5=0,\ k_5(0)=-1,\ k_5(1)=1\), equates the endpoint scores. Hence the potentially omitted origin value cancels. The double root of the signed quartic at this endpoint is **not** assumed.
4. In the degree drop, the polynomial \(T^j(1-T)V\) can have degree twelve. The earlier quadratic degree-drop result earns degree-twelve Lobatto agreement from the unmarked square, since \(p^2\) has degree twelve with nonzero leading coefficient. Both endpoint terms for \(j\ge1\) are zero.

Thus the five equations at \(j=1,\ldots,5\) say that at the five fixed Jacobi roots
\[
                         \frac{(1-\sigma)V(\sigma)}{R(\sigma)}=Jg(\sigma).
\]
The \(5\times5\) moment matrix for the difference is \((m_\sigma \sigma^j)_{j=1}^5\); it is a Vandermonde matrix times a diagonal with entries \(m_\sigma\sigma\ne0\). Since \(Jg(1)=0\) and \(\deg Jg\le6\), the polynomial \(V-RJg/(1-T)\) has degree at most six, is divisible by \(k_5\), and therefore has an affine quotient. This proves the full honest-row transfer
\[
                          X_i=Jg(T_i)+(u_g+v_g T_i)L_i
                    \qquad\text{for all eleven honest clocks}.
\]
For the single input \(g=(T-1)P_4\), where \(P_4\) is on the first four honest clocks, strict chronology gives the five-point affine gate: \((T-\zeta)Jg(T)/[(T-1)k_5(T)]\) at the first five honest clocks lies on one affine line. The next argument needs only the first three clocks but uses a family of inputs.

## The first three honest rows are impossible over the reals

Write the first three honest clocks in **chronological** order as \(b,x,y\). They are distinct from each other and from \(1\); no numerical ordering is imposed. Use
\[
                     g(T)=(T-1)(T-b)(T-x)h(T),\qquad h\in P_2 .
\]
These are in the actual \(S_6\) polynomial subspace. By construction the rough input of \(Eg-g(a)e_r\) is zero, and so are the inputs at the first two honest coordinates. The mirror is much later. Strict causality therefore makes \(X_b=X_x=X_y=0\). The transfer identity just proved forces the three scalar integrals \(Jg(b),Jg(x),Jg(y)\), as \(h\) varies, into the span of \((L_b,L_x,L_y)\) and \((bL_b,xL_x,yL_y)\), dimension at most two.

In fact those three integrals define independent functionals on \(P_2\). If a nontrivial linear combination were zero, combine the three oriented intervals \([b,1],[x,1],[y,1]\) into a piecewise constant signed density, negative when orientation is reversed. It is nonzero on an open interval because there is a nonzero jump at any of the three distinct starting clocks with nonzero coefficient. The four distinct endpoints \(b,x,y,1\), sorted by their real values, cut its support into at most three open intervals. On each, \((T-1)(T-b)(T-x)\) has constant sign. Their product density therefore has at most two sign changes, ignoring zero intervals. Choose \(h\) with one simple root at a divider for each sign change (any point in a separating zero interval will do) and choose its overall sign to match the first nonzero interval. This has degree at most two, makes the integrand nonnegative everywhere, and makes it strictly positive on an open subinterval. The combined integral is strictly positive, contradiction. This covers every ordering of the three real clocks relative to \(1\), including exterior clocks beyond \(1\), without any positivity of the original Runge–Kutta weights.

The affine gate and the contradiction use only stage-profile orders through seven, the original scalar weights and pure adjoints with total orders through twelve, and causal information from the first three honest stages. They do not depend on any particular last-six scalar fit, a rational approximation, or a bounded search.
