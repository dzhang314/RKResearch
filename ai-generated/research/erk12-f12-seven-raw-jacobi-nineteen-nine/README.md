# A strict real 19/9 F12 plus seven-raw method with a genuine rank-two early discrepancy

This is a literal real nineteen-stage tableau of **exact ordinary order nine** in a new allocation. Its old interpolation has degree five on six sites; its seven strict raw rows use degree-six cardinals, and its first adjoint is a genuine polynomial of degree three. Two independent original size-seven discrepancies, not just a two-dimensional allowed subspace, are earned. The first size-ten failure is the chain, so no order-ten or order-twelve upper bound is claimed.

## 1. A Jacobi choice forces and then pays the actual lower source plane

Let \(J_5\) be the monic Jacobi polynomial for the positive weight \(X(1-X)\) on \([0,1]\). Its five simple roots are approximately
\[
 0.0848881,\quad0.265576,\quad 1/2,\quad0.734424,\quad0.915112 .
\]
Use the exact roots specified in build.py, and let \(Q_2\) be the monic polynomial of the first and fourth listed roots. Put \(P_3=J_5/Q_2\) and \(E=(1-X)Q_2\). The three common roots in \(P_3\) are used at the actual old labels \(h=0.265576\ldots,\ x_0=1/2,\ y_0=0.915112\ldots\), with their original chronology \(x_0,y_0,h\), not their numerical order. The two active early labels are \(\rho,u_0\). Take
\[
 K_5=X(X-\rho)(X-u_0)(X-x_0)(X-y_0),\quad K_6=(X-h)K_5,\qquad
 L_0=XP_3,\quad L_1=X^2P_3 .
\]
The exact \(E X^j\) moments of both desired lower corrections vanish for \(j=0,\ldots,3\), by \(XT\) Jacobi orthogonality on an ordinary polynomial of degree at most four multiplying \(J_5\). The same identity gives \(I(E X^j K_6)=0\) for \(j=0,1,2\), and
\(I(E X^3 K_6)=I(XTJ_5^2)>0\). In the seven raw cardinals no reduction is needed for \(E X^j,\ j\le3\). This establishes the intended plane on the **actual actuator**, once the raw covector and lower decoder are constructed. Two genuine source columns, not the dimension of any guessed moment space, are the target.

Here are the exact original low comparisons used to realize that plane. On the old scale \(Y=X/\rho\), the source polynomial has degree at most five and roots \(0,1,s=u_0/\rho\). Its primitive takes the printed original lower target at \(\rho,u_0,x_0\). Since \(x_0\) is common and both \(\rho,u_0\) are active, the two source polynomials span precisely
\[
 \left\{G(X)p(X):\deg p\le2,\ \int_0^{x_0}G(X)p(X)\,dX=0\right\},\qquad
                      G(X)=X(X-\rho)(X-u_0)
\]
in the physical derivative scale. The derivative/source scale is unchanged by multiplying the normalized primitive by \(\rho\). The three primitive values specify a unique source: a difference of primitives has double roots at \(0,\rho,u_0\) and the additional root \(x_0\), of total multiplicity seven for degree at most six. The two active target values of \(L_0,L_1\) are independent because their ratios are \(\rho,u_0\), both genuine noncommon labels and distinct.

For the variable-F8 opening use the original normalized rational functions
\[
 F=\frac{12\theta^2-45\theta+40}{15(\theta-2)^2},\quad B=2/\theta,\quad
 q=\theta F,\quad \omega=q^3(3q^2-15q+20)/16
\]
and the original contact functional \(p(F)-\omega p(B)\); thus on the physical derivative polynomial it reads the sites \(f=\rho F,\ b=\rho B\). Write \(m_j=\int_0^{x_0}GX^j\) and \(n_j=\int_0^{y_0}GX^j,\ j=0,1,2\). The first two exact equations in eqs.py are
\[
  m_2-(f+b)m_1+fbm_0=0,\qquad
       G(f)(m_1-fm_0)-\omega G(b)(m_1-bm_0)=0 .
\]
With the audited live \(m_0\), these make the actual contact functional on \(G\mathbb R[X]_{\le2}\) proportional to its primitive at \(x_0\): the two functionals agree up to a multiplier on \(1,X\), and both kill \((X-f)(X-b)\). Thus both original source pulls are paid, not just one weighted combination. The third exact equation is \(\det(m,n,(1,x_0,x_0^2))=0\) on the same physical plane. Since \(G(x_0)\ne0\), the primitive at \(y_0\) is then a single actual \(x_0\) tap on that plane. Both \(L_i(y_0)=0\), so the shared fourth primitive condition is exactly the original one. The separate determinant \(\det(m,(1,x_0,x_0^2),(1,y_0,y_0^2))\) is live, verifying that the two original \(x/y\) donor evaluations are truly independent.

The exact fibre uses a rational-preconditioned radius-\(10^{-99}\) box in \((\rho,u_0,\theta)\) around center.json. This center is not a stand-in for a root. The outward bound gives center move \(<10^{-128}\) and \( \|I-MDF\|_\infty<10^{-80}\); the exact simple Jacobi roots are separately reduced to signed rational brackets. Banach's theorem supplies a simultaneous real zero of the three original equations. The actual \(\rho,u_0,\theta\) are about \(0.7911684505,\ 1.3748191680,\ 1.1939857702\). The F9 primitive/contact pivot and its normalization at \(s\), and all eight original variable-opening pivots, are separately live on this box. In particular this actual \(x_0\)-common layout does not inherit the failed F9 pivot of layouts where the common node is \(\rho\) or \(u_0\).

## 2. Actual row assembly and first adjoint

The first eight rows are reconstructed from the pinned [variable opening proof](../erk11-fourteen-joint-positive-shifts/head.py). Its true evaluated last row and its degree-four decoder are scaled by \(\rho\). The strict ninth row integrates that decoder at \(s\), and the actual derivative cardinal with its live original contact absorbs the new \(s\) evaluation. The next two rows use the strict old integrator and the shared \(x\) tap at \(y\). The two actual source polys are converted to \(x,y\) unit cardinals by their proved inverse; the corresponding lower primitive columns are converted by the very same inverse. This gives the original early eleven-row degree-five decoder. Its six evaluated labels are obtained by attaching the strict twelfth old row at \(h\); both lower targets vanish there, so its physical row is the uncorrected old integration. Add the old \(h\) cardinal \(C_h=K_5/K_5(h)\) to decode the true new value, with high correction \(L_h=\operatorname{rem}_{K_6} I_X C_h\). The explicit verification binds each of the six unit evaluation rows and the original primitive correction on its whole twelve-entry row, including the true x/y contrast basis.

There are thirteen distinct scalar labels. Let \(W_{13}\) be their monic nodal polynomial, and for each true scalar cardinal \(J_i\) define the actual weight
\[
             b_i=I(J_i)+\epsilon_{12}[X^{12}]J_i,\qquad
                \epsilon_{12}=I(XTJ_5^2).
\]
All other old weights are zero. Thus the actual rule is exactly degree-eleven-exact, with the stated degree-twelve error. Since \(E X^3K_6\) has top coefficient \(-1\), the actual \(E X^jK_6\) moments are zero for all four \(j=0,1,2,3\), including the highest one. The body of each raw row is literal: it integrates the old decoder, subtracts the old evaluation baseline for earlier raw taps, and adds the three original primitive contrasts with coefficient \(V_i(L)-L(c_i)\), where \(V_i(L)=I(\kappa_i L)/\lambda_i\) for the actual seven raw cardinals.

Choose the first five nonterminal raw donors to feed the sixth \(d\), and no other nonterminal raw edges. For \(\chi=-(1-d)^2/(2E(d))\), the actual incoming coefficients on that row are \(N_{d,i}=\lambda_i((1-c_i)^2/2+\chi E(c_i))/(\lambda_d(1-d))\). The terminal taps complete the exact \(d_0=0\) relation, \(\lambda N=\lambda T\). The resulting literal first-adjoint entries are **exactly** \(\eta_i=\chi\lambda_i E(c_i)\) for all six nonterminal rows, including the sixth column whose only later clock is \(1\). The scalar/cardinal guards are all live; the minimum scalar separation is \(0.01\). The outward row proof checks strict lengths \(0,\ldots,18\), pairwise physically distinct rows, all thirteen assigned weights nonzero, and these exact weighted adjoint identities.

## 3. Exact order and actual early rank

For true inputs through size five the variable opening recovers the nominal polynomial and all actual lower/higher contrasts vanish. The raw row formula therefore reproduces the truthful evaluated profiles through size six by strict induction. An actual size-seven tree is either safe (all children of size at most five) and its discrepancy is a scalar multiple of \(K_6\) at the six nonterminal raw clocks, or a unary of a size-six input. On the latter, its true discrepancy is \(V(L_t)+p_{t,5}K_6|_{\rm raw}/6\), with \(L_t\) in the two **actual** reconstructed lower correction columns. Hence every true size-seven discrepancy lies in \(\ker(\eta,\eta C,\eta C^2,\eta C^3)\). This uses the four proven scalar \(K_6\) masks and the four original \(E X^j\) actuator moments on both columns. The literal rooted audit earns the actual rank: the size-six \(q_x,q_y\) source determinant is approximately \(-1.24960879177\cdot10^{-4}\); a size-seven minor on two original trees and raw slots \(0,1\) is approximately \(-2.53259724288\cdot10^{-8}\). Both are outward separated from zero. The upper rank bound is the nonzero six-site \(\eta\) Vandermonde, not a fit.

For ordinary order nine, use induction on base tree size with any extra root leaves, keeping total size at most nine. If all children are small (through size five) their true evaluated profiles are nominal, and the scalar rule pays the tree. Otherwise at most one child has size at least six, and the other factors are nominal clock powers. Expanding those powers in \(T\), the original covariance on a large child \(t\) is exactly \(d_j f_t\); pure cardinals integrate the needed powers, and continuous scalar primitive terms cancel by Fubini in degrees at most eleven. The needed \(d\) reads are \(d_0=0\), \(d_1 f_t=0\) through seven and \(d_2 f_t=0\) through six. They are all proven above, including actual \(f_t=0\) through six. Each covariance reduces the unary to a marked comparison on a smaller base tree, where the ideal values satisfy the same identity. This proves exact equality on all rooted trees through nine, independent of the finite interval comparison. No degree-twelve scalar exactness and no higher projected equality is claimed.

Two independent original rooted enumerations and recursions check 486 trees through nine, all 48 actual four-mark profiles and the two nonzero physical rank minors. They visit all 719 size-ten trees and find 240 separated failures. The first lexicographic failure is the ten-vertex chain \(\texttt{[[[[[[[[[[]]]]]]]]]]}\), whose actual elementary-weight defect is \(-7.144355767076143149714\cdot10^{-5}\) in an outward interval excluding zero.

## Replay

Python 3, python-flint and SymPy. For out-of-tree use set RK_RESEARCH_DIR to the canonical repository's ai-generated/research. The pinned variable opening contains its own exact rational profile proof. This packet adds the three uneliminated real equations with a rational-preconditioned contraction, the actual physical 19 rows, the low Jacobi identity, and the two full literal rooted replays.

    set -o pipefail
    sha256sum -c MANIFEST.sha256
    python3 -B symbolic.py | cmp - symbolic.log
    python3 -B build.py | cmp - build.log
    python3 -B trees.py | cmp - trees.log
