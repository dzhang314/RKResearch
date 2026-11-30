# Two paid size-six modes: exact first-Beta-nine / ordinary-ten at width 20

This is a strict 20-row real algebraic tableau with **all 486 first-Beta conditions through size nine** and **all 1,205 ordinary conditions through size ten**. It also pays all 572 first-Beta flat conditions through size eleven and all 913 ordinary flat conditions through size twelve, with flat meaning that every child at the root has size at most five. Two explicit first-Beta size-ten defects and an ordinary size-eleven defect are nonzero. The tableau does **not** establish an upper bound for ordinary order twelve.

It uses the verified grade-six rational pencil \(H,K=H/(X-\zeta)\), its genuinely joined signed family and the physically used unpaid \(x=3/20\) from [the low entrance](../erk12-beta-virtual-five-two-paid-phase/README.md). It does not assume honest incoming grade-six primitives. All leaf and full-tree checks use actual strictly earlier columns.

## Exactly solvable quadrature for five later receivers

Hold six ordinary clock sites
\[
 y,\quad 73390129/10^8,\quad 45609043/(5\cdot10^7),\quad
 6/25,\quad 49/50,\quad 19/20
\]
where \(y\) remains the same oriented cubic as before. Its five required gates are
\[
  \Lambda(X^jN)=0\quad(0\le j\le4),\qquad
  \Lambda=R-\frac{p_0}{\zeta^2}\operatorname{ev}_0
              -\frac{p_e}{(e-\zeta)^2(1-e)}\operatorname{ev}_e .
\]
Solve the monic cubic \(V_3\) by imposing the three reserve-independent tests \(R(X(X-e)X^jN)=0\) for \(j=0,1,2\). Then solve \(p_e\) from \(\Lambda(XN)=0\) and \(p_0\) from \(\Lambda(N)=0\); the three first equations supply the remaining tests. The guarded orientation has \(p_0\) about \(0.011903474\), \(p_e\) about \(0.064734206\); both are strictly between zero and their original Radau masses. The three intervening donor clocks are about \(0.008661049,0.090570198,0.499996407\); disjoint outward rational brackets, ordinary-node nonzero weights, and separation from \(e,\zeta,x,0,1\) are checked.

The old family phase remains \(q_e\operatorname{ev}_{u=0}+(p_e-q_e)\operatorname{ev}_{u=\delta}\) where \(\delta=H(e)/(e-\zeta)\). The full linear and quadratic paid \(H/K\) moment identities are checked again, not carried forward from the previous quadrature. The true three cubic clock rows follow all of the original first eleven rows and precede the five retained latter receivers. Their coefficients read only the first eleven. The five receiver rows can read these three clocks. The final endpoint row has the exact adjusted read \(A_{20}=(p-\sum_{i<20}b_iA_i)/(1/42)\), so \(bA=p\) literally, with \(c_{20}=1\) and \(p_i=(1-c_i)b_i\) before the endpoint.

## Actual high adjoints and causal lift

Let \(T_j(X)=\int_X^1(1-t)t^{j-1}dt/(1-X)\). On the twelve raw scalar sites (0, the family clock, the unpaid \(x\), and the nine live ordinary clocks), use the barycentric row
\[
       S_i=\frac{(c_i-\zeta)Q_2(c_i)}{N_{\mathrm{raw}}'(c_i)} .
\]
Its family entry is the physical Lagrange evaluation at \(\delta\) (not the virtual pure \(B\) phase). It is zero on the five rough old rows. If \(t,b,a\) denote the last, penultimate and third-last clock, choose \(S_t/p_t=-T_1(t)\) and \(S_b/p_b=2S_t/p_t\). The last two columns give the target affine polynomials \(L,P\), and the third-last column determines the remaining ratio \(S_a/p_a\) by a linear equation with nonzero coefficient. These values determine \(Q_2\). The first three **full physical** row equations are
\[
                pA=pT_1+S,\qquad
                pCA=pT_2+SL,\qquad SA=SP .
\]
The applicable one-, two-, and three-receiver systems in the last three rows are solved column by column, preserving strict chronology. Then impose the two actual graded equations
\[
       (p C^2)A=pT_3,\qquad (SC)A=0
                        \quad\text{on }\mathcal{V}_6 .
\]
The donors here are the first eleven original and the three actual cubic rows. A tap function on the cubic nodes is represented in their evaluation algebra, and its action is the trace of its product with the actual input profile. With three real simple nodes the trace pairing is nonsingular. The solver verifies rank thirteen on these physical donors and exactly checks every projected target, then uses all five later receivers to pay the two graded residuals without changing the first three full rows. It explicitly checks each individual row change vanishes on the complete actual through-five input set. The five-receiver matrix and every denominator are used only through exact nonzero pivots; the two chosen cubics and outward signs specify their real values.

All 200 actual \(S\) null conditions through size eight and all 85 actual \(SC\) null conditions through size seven are independently checked. Combining the adjoint and moment identities supplies all high-root first-Beta through nine. In ordinary order ten, each nonflat tree has just one child of size at least six; its other children have total size at most three and have honest incoming values. The \(bA=p\) row and \(b C^j A=p-\sum_{i<j}(p C^i)A\) thus supply the lower ordinary adjoints. The supplied verifier does not assume this sufficient argument: it re-enumerates and checks every actual rooted equality.

The real first-Beta residual for the root with a six-vertex bush and three leaves is about \(-2.24440666\cdot10^{-6}\). Its ordinary unary parent has residual ten times that, separating the literal from ordinary eleven. The first-Beta unary parent of the nine-vertex bush has residual \(-3.76682879\cdot10^{-7}\), exactly nine times the quadratic coefficient of \(Q_2\). These signs are outward certified separately from the exact zero checks.

## Replay

Dependencies are the sibling two-paid-phase packet and its listed exact field dependencies. Run with Python 3, SymPy and python-flint:

~~~sh
python3 -B shift9phase.py
python3 -B emit9.py
python3 -B replay9.py
sha256sum -c MANIFEST.sha256
~~~

The compressed literal explicitly separates fixed physical rows, the three common-function cubic rows, taps from each of five receivers to those rows, and the terminal taps. Every permitted tap has an exact coefficient. The replay does not invoke the builder's quadrature, pivots or target equations. It uses independently generated leaf-graft trees, the original row recurrence and Newton traces in the literal coefficient ring.
