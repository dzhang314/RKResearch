# Resonant extension of the exterior F5 Jacobi obstruction

This is a separate extension of the three-row real no-go. It does **not** remove any of the canonical architecture hypotheses. It addresses exactly the honest/Jacobi coincidences omitted from that packet, then explains why the cofactor rank dispatcher leaves no additional branch under the same canonical architecture. In particular, it is not a global nineteen-stage exclusion.

## Common root or degree drop

The actual grade-seven filter has \(\dim S_7\ge9\): \(E((1-T)P_5),e_r,L,TL\) are independent. For the polynomial part, \(E(KP_4)\) comes from the short profile basis through size five plus the new leading coefficient of each successive bush; \(EJK\) adds the missing constant after division by \(1-T\). If a linear combination of \(L,TL\) agreed with an evaluated polynomial \(u\) of degree at most six vanishing at 1, modulo the rough coordinate, test their equality with \(u/(1-T)\). The \(L\) moments and exact scalar degree eleven give \(\int_0^1 (1-T)(u/(1-T))^2=0\). Thus \(u=0\); the nonzero first honest \(L\) and its zeroth moment on distinct clocks require at least two nonzero \(L\) values, proving the claimed independence. The isolated rough coordinate is independent of the polynomial subspace.

By the original pure marks through order twelve, \(\nu,T\nu,T^2\nu,D_3,TD_3\) all kill \(S_7\). In the same notation as the grade-seven filter their honest numerators over \((T-1)P'\) are \(q,Tq,T^2q,r,Tr\), with \(\deg q\le2,\ \deg r\le3\). Indeed \(\nu S_9=D_3 S_8=0\) and the actual short polynomials in those spaces give the numerator bounds three and four over \(K P'\); the \(EJK\) identities give a factor \(T\), reducing both bounds by one. Their rank is at most four. The true last \(v\) column gives nonzero \(\nu\), and the distinct-tail affine veto applies whenever \(r/q\) is affine: then \(D_3=\ell(T)\nu\) with \(\ell(v)=\rho_v=-av^2/2\), so the stated \(N\) relation collapses to \(N=\eta(T-v)\nu\), which the three literal distinct nonzero last honest clocks forbid.

If \(q,r\) are coprime, a dependence between the five rows gives \(Aq+Br=0\) with \(\deg A\le2,\deg B\le1\). The only surviving degrees are \(\deg q\le1,\deg r\le2\). If they have a common divisor of degree two, \(q\mid r\) and \(r/q\) is affine, excluded. Every other common divisor has degree one and a real root \(\zeta\). In either surviving branch divide out the gcd: the reduced pair is coprime and has degrees at most one and two. If the first has degree one, its first three multiples have dimension three and the second is independent. If the first is constant, the second must have degree two (else affine veto); its first \(T\)-multiple adds the fourth direction. Thus the rank is **exactly four**, with span either \(T(T-\zeta)P_3/(KP')\) or \(T P_3/(KP')\), including at any honest clock equal to \(\zeta\). A common real factor may give a zero row entry at that coincident clock, but does not change row rank: polynomial evaluation at eleven distinct honest nodes is injective for the degrees involved.

## Jacobi data without division at the coincident clock

As in the nonresonant proof, the four orthogonality rows imply that \((T_i-\zeta)X_i/(1-T_i)\) is the evaluation of some \(V_X\in P_6\) for every \(X\in S_7\). This statement is still valid **when \(T_i=\zeta\)**; the relevant interpolating polynomial then has \(V_X(\zeta)=0\). In the degree drop substitute the constant 1 for \(T_i-\zeta\). Applying the relation to \(L,TL\) gives \(R(T_i)L_i=A_*p(T_i)\) with \(p=(1-T)k_5\) and \(R=T-\zeta\) or \(1\), as follows. Before knowing the Jacobi polynomial, call the interpolated degree-six polynomial \(p_*\), which vanishes at 1. The two actual square moments and the six-marked \(L\) moments force the relation to extend to the retained endpoint if \(L_w\ne0\). The positive integral on \(p_* /(1-T)\) then makes \(p_*=0\); now \(L\) can be nonzero at at most one scored clock, and its zeroth moment makes it zero. Hence \(L_w=0\). Testing against \(T P_4\) gives the Jacobi polynomial, and it is nonzero by the same one-clock argument. Neither step divides by \(R\) at any honest clock. The zeroth moment of \(RL\) gives \(\lambda_w=1/42\) also here.

If a common-root clock \(\zeta\) is an honest node at all, then it must be a Jacobi root: the equality \(0=A_*p(\zeta)\) and the nonendpoint rule force this. Conversely if \(\zeta\) is a Jacobi root it must occur as an honest node. To see this, write
\[
             p_0(T)\coloneqq(1-T)\frac{k_5(T)}{T-\zeta}.
\]
Then \(L_i=A_*p_0(T_i)\) away from \(\zeta\). If this equality held at all honest clocks, testing \(T L p_0/(1-T)\) using the \(L\) moments and the scalar degree-eleven rule would give a strictly positive \(\int_0^1 T(1-T)(p_0/(1-T))^2\), a contradiction. Both endpoint terms in this test are zero. Hence \(\zeta\) occurs as an honest clock and its \(L_\zeta\) cannot equal \(A_*p_0(\zeta)\).

The unmarked square and the \(L\) moments applied to \(p_0\) show
\[
      \lambda_\zeta L_\zeta(L_\zeta-A_*p_0(\zeta))=0,
\]
because the possible retained and origin discrepancies have \(L=0\). Nonzero score and the previous paragraph force \(L_\zeta=0\). Next the first \(L\) moment and the literal scalar rule for \(T p_0(T)\) imply
\[
      \lambda_\zeta\,\zeta\,p_0(\zeta)
       =\int_0^1 T p_0(T)\,dT
       =m_\zeta\,\zeta\,p_0(\zeta).
\]
The exact seven-node Lobatto evaluation on the right has only the interior term at \(\zeta\), by the four other Jacobi zeros and the endpoint factors. Since the Jacobi root is simple and lies in \((0,1)\), the factor \(\zeta p_0(\zeta)\) is nonzero. Thus the physical honest weight at this coincident clock equals the corresponding Lobatto weight exactly.

## The five-node comparison at resonance

Let \(g\in(1-T)P_4\) and \(X=B(Eg-g(a)e_r)\in S_7\). Use the already proved five actual equalities
\[
             \sum_{\rm honest}\lambda_i T_i^j X_i
             =\int_0^1 T^j Jg(T)\,dT,\qquad j=1,\ldots,5 .
\]
If \(\zeta\) is not a Jacobi root, honest/Jacobi coincidences elsewhere make no difference: the polynomial-division comparison uses only a pole at \(\zeta\), and no division by \(k_5(T_i)\) at an honest node. The endpoint seams and the coprime degree drop likewise use no such division. Thus the proof in the nonresonant packet already works for those coincidences unchanged. The degree-drop twelve-degree comparison follows directly from the exact unmarked square on \(p^2\), including when some \(p(T_i)=0\).

If \(\zeta\) is a Jacobi root, the interpolating \(V_X\) vanishes there. Away from \(\zeta\), define the polynomial \(\widehat X=(1-T)V_X/(T-\zeta)\), of degree at most six. It matches \(X\) at all other honest nodes, and the old-origin \(T=1\) polynomial value is zero. For the five moments the retained \(T=0\) value is also irrelevant. Actual scalar precision gives
\[
       \sum_{\rm honest}\lambda_i T_i^j X_i
          =\int_0^1 T^j\widehat X(T)\,dT
              +\lambda_\zeta\zeta^j(X_\zeta-\widehat X(\zeta)).
\]
Compare by Lobatto: since \(\lambda_\zeta=m_\zeta\), this is the five-node Lobatto evaluation with \(X_\zeta\) used at the exceptional root and \(\widehat X(\sigma)\) used at the other four. The same invertible matrix \((m_\sigma\sigma^j)_{j=1}^5\) now gives \(X_\zeta=Jg(\zeta)\) and \(\widehat X(\sigma)=Jg(\sigma)\) at the other four roots. As \(\widehat X(1)=Jg(1)=0\), the polynomial \((\widehat X-Jg)/(1-T)\) has degree at most five and is divisible by \(k_5/(T-\zeta)\), with affine quotient. Therefore on noncoincident honest clocks \(X_i=Jg(T_i)+(u_g+v_g T_i)L_i\). At the coincident clock this holds as well, because \(L_\zeta=0\) and the actual \(X_\zeta=Jg(\zeta)\) was just established.

The three-row test \(g=(T-1)(T-b)(T-x)h\), \(h\in P_2\), is unchanged. It uses only that the three chronological clocks \(b,x,y\) and \(1\) are distinct, not that their \(L\) values are nonzero and not their real ordering. The same signed-density argument contradicts a two-dimensional span. Thus the indicated resonance cannot evade the previously proved nonresonant obstruction.
