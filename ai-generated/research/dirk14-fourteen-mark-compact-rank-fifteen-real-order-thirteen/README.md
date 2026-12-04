# A real twenty-stage DIRK with fourteen rough marks, size-eight rank fifteen, and seven complete adjoints

The [previous fourteen-mark tableau](../dirk14-tilted-fourteen-marks-seven-complete-order-thirteen/README.md) has seven complete adjoint rows, but its size-eight weight vectors span sixteen dimensions. The [earlier rank-fifteen tableau](../dirk14-rank-fifteen-spectral-real-order-thirteen/README.md) has a smaller stage space but only five complete adjoints. Here we achieve **both** properties on one real lower-triangular tableau, with all eleven prescribed forward moments. It has exactly order thirteen, not fourteen; no unrestricted stage bound changes.

## Move the scalar quadrature and terminal geometry together

Use the tilted low model of the first link: \(\mathbf f=(C-\eta I)\mathbf g\) is the size-five defect, \(\mathbf g=P(\mathbf c)/Q(\mathbf c)\) on the fourteen rough clocks, and \(\mathbf g=0\) at the five genuinely measured sites \(0,s,n,m,1\). There is one additional hidden zero-weight stage. The same vector \(\mathbf g\) has the indicated hidden adjustment. Choose monic quartic \(P\) by
\[
   T=x(x-s)(x-m)(x-n)(x-1)P\ \perp\ P_4[0,1].
\]
Four orthogonalities determine the lower coefficients of \(P\); the fifth is an equation on the three measured parameters. The known three nonzero Lobatto defects at \((1-u)s,us,s\), \(u=(5-\sqrt5)/10\), determine affine \(Q\) and \(\eta\) by the three equations \(Q(c)f_i=(c-\eta)P(c)\). The nine virtual quadrature nodes are simple and real and have nonzero weights.

To retain seven complete adjoints while the scalar parameters move, replace the former uniform reverse law by beta moments
\[
 \mu_0=1,\qquad (\theta+j)\mu_j=j\mu_{j-1}\quad(1\le j\le5).
\]
Let \(t=(1-m)(1+\rho)\), \(x=(1-c)/t\), \(v=(1-m)/t\). After the unmarked \(m\) in forward order, the four rough sites have reverse clocks \(x_1,x_2,x_3,1\), followed in forward order by the unmarked terminal \(c=1\). The fourth rough clock and \(m\) now **differ**: \(\rho=1/v-1\ne0\). Require \(\mu[xP(1-tx)]=0\). With \(P_b=P(1-tx),Q_b=Q(1-tx)\), solve as before
\[
  (z-1)V(z)H_3(z)\equiv -zQ_b(z)\pmod{P_b},\qquad
  V(z)=\mu\!\left[x\frac{P_b(x)-P_b(z)}{x-z}\right],
\]
then monic-normalize \(H_3\). Its three real roots supply the remaining reverse sites. The moment condition for \(P_b\), together with cardinal interpolation on its four roots, proves that the reverse sums \(\sum_i x_i^j/[g_iH_4'(x_i)]\) are one common nonzero multiple of \(\mu_j\) for \(1\le j\le5\), where \(H_4=(x-1)H_3\).

At the next unmarked column the necessary scalar compatibility in the [four-terminal analysis](../dirk14-rank-fifteen-four-terminal-seven-adjoints/README.md) becomes
\[
  240\rho^4-240\theta\rho^3+(96\theta^2+24\theta)\rho^2+
  (-16\theta^3+16\theta)\rho+\theta^4-\theta^2=0.              \tag{1}
\]
It is sufficient here as well. A scalar test that vanishes on the two unmarked reverse sites \(0,v\) is \(K=x(x-v)L\), \(\deg L\le2\). On the roughs its agreement with a marked test \(gP_1(x)\) is equivalent to \(\mu[K]=\mu[xK]=0\). These two forms on \(L\) are independent in this solution (a two-column minor is nonzero). Equation (1) is their determinant with \(L\mapsto\int_0^v K\), up to nonzero factors. Thus the latter form vanishes whenever the first two vanish: all dependencies of the seven scalar and marked tests on these six columns have compatible targets. A local causal solution exists. On the last four roughs themselves the ordinary beta recurrence and its shifted recurrence after deletion of \(x=1\) give the local compatibility, exactly as in the four-terminal proof.

## Impose the rank drop without solving a doubled equation

Write \(B_j\) for the monic hull of the first \(j\) rough clocks. The six roughs through physical stage nine are \((1-u)s,us,s,as,bs,z\), chronologically. Set
\[
 M_j(w)\coloneqq\sum_{B_j(y)=0}\frac{w(y)}{g(y) B_j'(y)}.
\]
Rather than impose the eighth-row determinant and two rank minors directly, use the regular system
\[
  M_6(Jp)=\lambda(Jp)(s)+\beta M_5(p),\quad
  p\in x(x-s)P_4,\qquad Jp(x)=\int_0^x p.                     \tag{2}
\]
These are five scalar equations with two new unknowns. The change matters: the direct residuals vanish to second order along the final approximate crossing; shrinking numerical residuals alone would not certify a root.

For a missing size-seven input \(E=p(c)+q(C)g+d h\) vanishing through row nine, \(\deg q\le3\). On its first five rough sites \(p=-qg\), so \(M_5(p)=0\). It follows that \(M_6(Jp)=\lambda(Jp)(s)\). The same cardinal argument as in the [rank criterion](../dirk14-fifteen-mark-rank-drop-two-control-criterion/README.md) applies to a quartic \(P\) with five measured and four virtual sites. In detail, the fourteen known dimensions are \(V^0=P_7(c)+gP_4(c)+\mathbb Rh\); independence uses \(Qv+Pw=0\) on fourteen rough sites and five remaining measured values. If \((Jp)(s)=M_6(Jp)=0\), the cubic primitive numerator \(U\) vanishes at the pole of \(Q\), by its cardinal formula and the residues of \(QJp/(B_6P)\). The scalar polynomial \(Jp\) then interpolates the nine measured or virtual target values (the \(\chi Jp(s)\) correction is zero). Therefore \(w=(B_6U/Q-QJp)/P\) is a polynomial of degree at most four. The primitive belongs to \(V^0\), including the freely adjusted hidden coordinate. All missing images modulo \(V^0\) consequently contribute at most one direction. Conversely a measured physical \(15\times15\) minor below proves the rank is exactly fifteen.

The tilted promotion does not invalidate the eighth-row argument. Let \(E\) be a linear combination of the old size-six null inputs also vanishing at stages seven and eight, and let \(p\) be its scalar polynomial. The old inlet moments give \((Jp)(s)=0\). The input \((C-zI)E\) vanishes through nine, so the previous paragraph applies to its scalar polynomial \((x-z)p\). Apply (2) separately to \(Jp\), and use \(J[(x-z)p]=(x-z)Jp-J^2p\) and \(M_6((x-z)w)=M_5(w)\). This gives \((1-\beta)M_5(Jp)=0\). Since \(\beta\ne1\), the five values \(-Jp/g\) are interpolable by a cubic. Its values were already prescribed at the three inlet roughs and the seventh stage. All low target corrections on the roughs are \(g\) times cubics: the old ones are \(f\) times quadratics with \(f=(c-\eta)g\), and the new one is \(gK_3(c/s)\). The remaining value therefore makes stage eight causal. Independent prefix pivots complete the physical low realization; one nonzero promotion coefficient and \(K_3(\eta/s)\ne0\) give the full \(V_7=P_6(c)+gP_3(c)+\mathbb Rh\).

## Certified chronology and the actual order

The remaining equations are the three primitive causality constraints at stages ten and eleven, and scalar redistribution (the candidate interpolated compensating polynomial must have zero cubic coefficient). These are exactly the four physical equations of the preceding fourteen-mark construction, with the new terminal hull. For the two missing inputs \(R=1,x\) use the degree-five scalar interpolant with values \(0,0\) at \(0,s\) and \(B_6R/Q\) at the four roots of \(P\); for the third use \(p_*=x(x-s)P\). For each, the marked target is \(B_6U/Q^2\), where the cubic \(U\) takes values \(Q^2(Jp-\chi Jp(s))/B_6\) at those virtual roots. Seven scalar and four marked tests on each primitive follow exactly from the same partial-fraction proof. These are not inferred from enclosing numerical residuals near zero.

We certify simultaneously the two scalar equations, (1), four primitive/redistribution equations, the five equations (2), and the four virtual-root equations: sixteen equations in sixteen unknowns. On an interval box of radius \(10^{-185}\) the preconditioned center displacement is below \(2.11\cdot10^{-406}\), the derivative norm below \(2.17\cdot10^{-152}\), and the center derivative determinant exceeds \(4.65\cdot10^{21}\). Some parameters are
\[
 (s,m,n,\rho,\theta)\simeq(.53632924,.44314848,.06615485,.02581551,.92814910),
 \qquad \eta\simeq-.02906244,\quad \beta\simeq2.10000266 .
\]
The three intermediate early rough clocks are approximately \(-1.314425,.861571,.911030\); abscissae outside \([0,1]\) are permitted for real DIRK. Two further simple real nodes at stages thirteen and fourteen complete the fourteen rough sites. Every required division is regular on the certified box.

The seven adjoint rows on physical stages fourteen through twenty have nonzero determinant exceeding \(3.0482\cdot10^{-24}\). By the local compatibility proved above and this nonsingularity, the correction in the late seven rows is lower triangular; it preserves \(A|_{V_7}\) by the eleven primitive identities. With \(Y=I-C,\ \ell=\mathbf b^\top\operatorname{diag}(\mathbf g),\ d_j=\mathbf b^\top\!Y^j A-\mathbf b^\top Y^{j+1}/(j+1)\), it realizes the complete identities \(d_0=d_1=0,\ d_2=\gamma\ell,\ d_3,\ell A\in\ell P_1(Y),\ d_4,\ell YA\in\ell P_2(Y)\). The low terms, zero-model bounds and adjoint induction of the previous fourteen-mark construction now give ordinary order thirteen. The observed size-eight minor has absolute determinant greater than \(2.69\cdot10^{-38}\).

Independently all 20,299 original rooted-tree residuals through order thirteen enclose zero below \(6.99\cdot10^{-121}\). The original size-fourteen residual \(\mathbf b^\top\! C^5A\mathbf c^{\odot7}-1/112\) lies in \((2.32511,2.32512)10^{-6}\); this realization has exactly order thirteen. There are thirteen positive and six negative output weights, and one zero. Run `python -B replay.py` with python-flint and the hash-pinned predecessor. `axistableau.tableau()` exports the actual clocks, weights, defects, hidden vector, matrix and finite stage spaces. This is a real existence proof with outward arithmetic, not Lean-native verification.
