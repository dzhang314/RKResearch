# A division-free order-twelve rank test for the last three singleton clocks

**Claim and scope.** Keep the real 20→13 fold, the original nine-row forward block and its three literal decoder/primitive contacts \(0,a=1/4,\rho=1/2\), with output weights allowed only at the first two forward contacts. Keep the surviving physical suffix order, raws 10–14 at their original clocks, and both raws 16 and 17 at the original repeat clock \(\gamma\). Let \(u,v,r\) be the clocks of raws 15, 18 and 19, with no bounds or distinctness assumptions. Retain truthful suffix profiles through size five at the current clocks. Strict suffix taps, compatible stacked forward release, actual weights and repeat split are otherwise free. Whenever \(r\ne1\), an order-twelve tableau in this family forces the single fixed determinant \(\Delta=0\) below. Thus one separated nonzero sign would exclude the entire family with \(r\ne1\), not just particular two-clock moves. Two-clock families with movers among raws 15,18,19 have \(r\ne1\) automatically. The possible \(r=1\) three-clock exception is isolated below. No determinant sign is claimed in this written proof.

## Original true hosts, with exactly the erasure they support

Write \(B\) for the strictly lower triangular suffix block, \(w\) for the physical suffix output row, \(C\) for its diagonal of current clocks, \(q_j=wC^jB\), and \(\sigma=q_0-w(I-C)\). Write \(D(X)\) for the literal quartic forward decoder, \(Jf(X)=\int_0^X f(t)\,dt\), and \(K=X(X-a)(X-\rho)\). Decompose the actual forward-to-suffix attachment rowwise into \(JD(c)-BD(c)+L\), as in the pinned host-only proof. The original truthful size-five premise gives \(L V_{\le4}=0\). For every genuine size-five child \(\eta\), put \(y^\eta=\eta! L\Phi_{\eta,F}\). In the normalized source \([\eta]\) its extra suffix vector is exactly \(y^\eta\). The original \([\eta,\bullet^k]\), \(0\le k\le6\), and scalar quadrature cancel the nominal powered clock term, since the weighted forward sites are literal truthful contacts. Hence \(wC^k y^\eta=0\). The rank-nine genuine \(V_{\le5}\) and \(L V_{\le4}=0\) imply \(wC^kL=0\) in this range.

For a genuine tree \(\theta\) of size \(N\), set \(F_\theta=(\theta!/N)\Phi_\theta\). Start with the literal \([\eta]\) minus same-size bush contrast, whose suffix is \(y^\eta\). Its decoded front polynomial vanishes at all three literal contacts and has degree at most four; subtract the two original unmarked contrasts spanning \(K\mathbb P_1\), whose suffixes are zero. This gives a linear combination of equal-size true tree differences (each source size at most seven) with front \(f\) satisfying \(Df=0\) and suffix \(y^\eta\). For each \(k\le3\), append **\(k\) actual leaves at the root of each constituent tree**. The tree factorial gains exactly \((N+k)/N\) and the normalization divides by \(N+k\), so the resulting normalized contrast multiplies by the full stage-diagonal power. The new front still vanishes at the three literal coordinates, so decode and subtract the same unmarked two-contrast bank once more. Its decoded front is again zero and its suffix is \(C^k y^\eta\). Source sizes are at most \(7+k\le10\), and their genuine unary hosts have order at most eleven. The normalized exact unary value \(1/[N(N+1)]\) cancels within every equal-size pair. The weighted forward primitive is zero by \(Df=0\); the weighted suffix primitive is \(q_0 C^k y^\eta+wLf=q_0 C^k y^\eta\). Rank gives \(q_0 C^k L=0\) through \(k=3\). None of these steps uses a stage weight or clock-gap division.

Erase \(L\) to \(A'\) only for the tests now specified, not as an equivalence of tableaux. Since \(L\) kills the leaf, the clocks do not change. Unmarked sources (all root children have size at most four) are unchanged. True first hosts \([\theta,\bullet^j]\) through \(j=4\) are unchanged in the weighted read by \(w C^jL=0\). True second hosts \([[\theta,\bullet^j]]\) through \(j=3\) are unchanged in the weighted read: for \(E=A-A'\), the two terms of \(A C_{\rm all}^j A-A' C_{\rm all}^j A'=E C_{\rm all}^j A+A' C_{\rm all}^j E\) give respectively \(wL(C_{\rm all}^j A F_\theta)_F=0\) and \(q_0 C^j L F_{\theta,F}=0\). Only actual hosts of total order at most twelve will be used.

For unmarked \(\theta\) put \(h=X^{N-1}-D F_{\theta,F}\), so \(h\in K\mathbb P_{N-4}\) for the sizes \(N\ge6\) used here. The suffix vector is \(X^{N-1}\) at its actual clocks. The first-host equation is
\[
q_j h(c)=\int_0^1 X^j J h(X)\,dX,\qquad N+j+1\le12 ,
\]
by substituting \((A'F_\theta)_S=JD(F_{\theta,F})(c)+B h(c)\), the literal primitive at the weighted forward sites and exact scalar quadrature. The two documented genuine size-six/seven contrasts span \(K\mathbb P_1\). The unmarked normalized bushes of sizes \(6,\ldots,d+4\) have consecutive monic discrepancy degrees \(5,\ldots,d+3\), adding exactly the cofactor degrees \(2,\ldots,d\). Thus for \(d=3,4,5\) the sources through size \(d+4\) span \(K\mathbb P_d\); in particular \(q_0\) already pays \(K\mathbb P_5\).

To check the sign and normalization of the second-host equation, set \(\theta_j=[\theta,\bullet^j]\), \(h_j=X^{N+j}-D F_{\theta_j,F}\). The actual normalized vector on \(A'\) is \(F_{\theta_j}=N C_{\rm all}^j A' F_\theta\). The exact counterterm
\[
\ell=h_j-N X^j Jh=N X^j J(D F_{\theta,F})-D F_{\theta_j,F}
\]
vanishes at all three literal contacts by the original primitive map and has degree at most \(5+j\). Hence \(\ell\in K\mathbb P_{2+j}\subseteq K\mathbb P_5\) when \(j\le3\). The preserved genuine second host has normalized target \(1/[N(N+j+1)(N+j+2)]\). Equivalently the unary read of \(F_{\theta_j}\) has target \(\int JX^{N+j}\); its suffix discrepancy against the decoded front is \(\ell(c)+N C^j B h(c)\). Subtract \(q_0\ell(c)=\int J\ell\) to give
\[
q_0 C^j B h(c)=\int_0^1 (1-X)X^j Jh(X)\,dX .
\]
The two first hosts with exponents \(j,j+1\) give this same read for \(w(I-C)C^j B\). Therefore \(\sigma C^j B h(c)=0\) if \(N+j+2\le12\) and \(j\le3\). This proof erases only the stated first and second hosts of unmarked sources, not any other tree conditions.

## Three masks, two actual receiver coordinates, one rank

For \(d=3,4,5\) let \(h_d=K\prod_{j=10}^{9+d}(X-c_j)\), and define the projector polynomials
\[
P_3=(X-s)(X-u)(X-\gamma),\quad P_4=(X-u)(X-\gamma),\quad P_5=X-\gamma,
\qquad s=c_{14}.
\]
Their degrees are \(6-d\). A row of \(B h_d(c)\) is zero through physical raw \(10+d\) because it only has earlier donor columns, on which \(h_d\) vanishes. For \(d=3\) the other early possibilities are actual raws 14,15,16,17; for \(d=4\) they are 15,16,17; for \(d=5\) only 16,17. \(P_d(C)\) kills all the listed preceding response coordinates by their actual clocks; it may kill a late coordinate too on a collision. In particular it kills both repeat rows, including their true internal tap, without requiring their responses to satisfy a separate identity. Hence \(\beta_d=P_d(C)B h_d(c)\) is supported on the two actual raws 18,19. This physical support holds even if clocks collide or any output weight vanishes. For the highest power in the first moments \(P_d, XP_d\), the largest host order is \((d+4)+(7-d)+1=12\). For powers of \(P_d\) in the second host it is \((d+4)+(6-d)+2=12\).

Set \(A_d=\int P_d\,Jh_d\), \(B_d=\int X P_d\,Jh_d\). The original first and second host identities yield
\[
 (A_d,B_d)
 =\bigl(w_{18}\beta_{d,18}+w_{19}\beta_{d,19},\;
           v w_{18}\beta_{d,18}+r w_{19}\beta_{d,19}\bigr),
 \qquad \sigma_{18}\beta_{d,18}+\sigma_{19}\beta_{d,19}=0 .
\]
The first displayed map is the **same linear map for all three masks**, with no distinct clock requirement. If \(w_{19}=0\), it has rank at most one immediately. If \(w_{19}\ne0\) and \(r\ne1\), actual strictness gives \(q_{0,19}=0\) and \(\sigma_{19}=-w_{19}(1-r)\ne0\); all three input vectors lie in the same one-dimensional kernel. Thus in either case all three output pairs are collinear. This argument uses neither a grouped adjoint nor a quotient by a mass, \(K\), a site gap or a split.

**Clock-one branch.** At \(r=1\) the same conclusion still follows if \(v=r\), if either late weight is zero, or if \(\sigma_{18}\ne0\). The only branch not covered by this reasoning has \(r=1,\ v\ne1,\ w_{18}w_{19}\ne0\), and the actual tap equality \(w_{19}B_{19,18}=w_{18}(1-v)\) (that is \(\sigma_{18}=0\)). This is a possible three-clock label collision, not silently excluded. For any two choices among 15,18,19 the other nine labelled old sites are fixed, including raw13 at one. For the two old live mover sites \(d_0,e_0\), write \(P=N_{\rm old}/[(X-d_0)(X-e_0)]\), \(C_s=\int P\), \(V_s=\int XP\). Exact scalar quadrature forces the finite monic \(L_t=(X-d_0)(X-e_0)+t(C_sX-V_s)\) on the actual two labels, since the linear alteration has zero \(P\)-integral and the old live masses imply \((C_s,V_s)\ne(0,0)\). For its actual roots \(x,y\), write \(S_t=x+y=d_0+e_0-C_st\) and \(Q_t=xy=d_0e_0-V_st\). The cardinal numerators are \(V_s-C_s y\) and \(V_s-C_s x\); their product \(V_s^2-C_sV_s S_t+C_s^2 Q_t\) has cancelling \(t\)-terms, so equals \((V_s-C_s e_0)(V_s-C_s d_0)\ne0\) by the old live weights and old distinct support. At any mover collision, the corresponding degree-ten quotient \(P L_t/(X-\text{mover})\) still vanishes at all weighted sites, contradicting its nonzero integral. This applies with either fixed dead group or either repeat splitting endpoint. Hence raw19 cannot move onto fixed raw13 at one, and if raw19 is itself fixed its old clock is not one. This is the sole use of scalar distinctness to cover all three two-clock choices, and is not an extra hypothesis for \(r\ne1\) in the three-clock statement.

## A single fixed determinant using two paid coefficients

The two common-root equations are \(Z_d(u)=A_5B_d-B_5A_d=0\) for \(d=3,4\). The old \(A_5,B_5\) are exactly the archived \(A_h,B_h\); \(Z_4(u)\) is exactly the archived affine wedge, with constant and linear coefficients already enclosed and pinned. Only
\[
j_k=\int_0^1 X^k(X-s)(X-\gamma)Jh_3(X)\,dX,\quad k=0,1,2
\]
are new (degrees at most eleven). They give
\[
Z_3(u)=(A_5j_2-B_5j_1)+u(B_5j_0-A_5j_1).
\]
Thus \(\Delta=Z_4(0)[u]Z_3-Z_3(0)[u]Z_4\) must be zero: a simultaneous affine root gives the nonzero vector \((1,u)\) in this coefficient matrix's kernel, with no coefficient division. Independently check the three integrals by old quadrature on \(m_i=\int X^i h_3\), \(0\le i\le5\), degree at most eleven. Only old scalar sites 13,14,15,16/17,18,19 can contribute, because the two forward sites and the first three suffix labels are explicit factors. Fubini gives
\[
j_k=\frac{m_0-m_{k+3}}{k+3}-(s+\gamma)\frac{m_0-m_{k+2}}{k+2}
   +s\gamma\frac{m_0-m_{k+1}}{k+1}.
\]
These are two outward routes for the same exact fixed coefficient determinant. No prior moving-clock parameter, candidate support, or \(Z_4\) computation is replayed. If the determinant sign separates, the stated \(r\ne1\) family and all its two-clock subfamilies are excluded (as are the individually guarded clock-one cases listed above). Otherwise this check is inconclusive, not a tableau or even a scalar fit. No moving-donor conclusion, order-preservation of the erased tableau, numerical run or unrestricted ERK12 stage result is asserted.
