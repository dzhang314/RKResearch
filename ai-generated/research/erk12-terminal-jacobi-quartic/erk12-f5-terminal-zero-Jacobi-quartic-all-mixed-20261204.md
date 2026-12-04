# Quartic Jacobi continuation pays every \(5+6\) double-error product

This is a **strict real nineteen-stage order-ten tableau** within the terminal-zero exterior F5 architecture, not order eleven or twelve. It preserves actual canonical \(D_0,\ldots,D_4,N\), the live terminal score \(1/42\), \(L_w=0\) and the physical signed-mirror tap \(-42a\). Unlike the previous fixed-mesh witness, its actual weighted double-error products are zero for **all 180 original size-five by size-six pairs**. That difference is entirely a genuine moving scalar-mesh effect. These are not all full \(5+6\) rooted conditions: their single-error terms are not all paid.

The standalone outward-rounded replay is `erk12-f5-terminal-zero-Jacobi-quartic-all-mixed-20261204.py`, using mpmath 1.3.0. It verifies all 1,205 original weights through order ten in both normalized and original unscaled recursions. Its first actual order-eleven failure has three leaves and a unary extension of the size-six bush, with normalized residual \(+0.00144790179669070177\ldots\).

## A real quartic scalar shape, not a tap retune

Keep \(a=6/25,\ b=1/5,\ x=-1/12,\ \zeta=20381/105220\) and the exact early cubic root \(y\) from the early Jacobi packet. Apart from an amplitude coming from monic interpolation, take
\[
                 f(T)=(T-\zeta)^2(T-\kappa)(1+2T).
\]
Its degree-four term is genuine. Compared to the seven-node Lobatto functional, the new twelfth scalar moment uses the precisely prescribed \(-f_4/132\) correction after amplitude scaling, while moments through degree eleven are unchanged. There are again eleven distinct real nonendpoint honest labels and the two scalar endpoints.

Hold \(v=0.93,\ t=0.722\). The five contraction variables are \(\kappa,s,r,z,u\), where \(s\) is fourth-latest honest, \(r\) fifth-latest and \(u\) sixth-latest. Their approximate values are
\[
 (0.74458957674248715,\ 0.08486652134546959,\ 0.26639986063421920,
   0.75385772086865482,\ 0.78628448416391657).
\]
The five exact equations are the fourth literal \(D_3,N\) compatibility, the fifth literal \(D_4\) compatibility, the scalar quartic interpolation at \(r\) and \(u\), and the mixed invariant on the six actual tail columns. The other two roots of the scalar quartic are isolated by disjoint real intervals. The fixed-derivative contraction has box radius \(10^{-108}\), derivative norm below \(1.28\cdot 10^{-87}\), and center correction below \(2.07\cdot10^{-151}\). All scalar scores and relevant physical pivots are guarded.

## Exact zero identity for the moved mixed gate

Use \(p=(1-T)k_5\) and \(L_i=A_*p(T_i)/(T_i-\zeta)\) on interior honest receivers, zero at the retained endpoint; \(A_*\) is fixed by the first true rough-to-honest tap. Let \(P_5,P_6\) be the monic polynomials on the first five and last six honest donor clocks, respectively, so \(P_{11}=P_5P_6\). Choose \(V=L+c_1ET^3K+c_2EJK\) and \(h\in KP_2\) agreeing at those first five sites as in the fixed-mesh packet. Dividing by \(K\) and multiplying by \(T(T-\zeta)\) turns \(V-Eh\) into a polynomial of degree at most five vanishing at those five points. Thus, with a nonzero scalar \(C_*\),
\[
            V_j-h(T_j)=C_*(T_j-1)P_5(T_j)/(T_j-\zeta).
\]
The rough-column discrepancy contributes zero because the initial signed square is already paid. The stage-rank-one equations and the exact \(L\) moments also give \(L^\mathsf T W Eh=0\). Therefore the entire mixed invariant uses only the **last six immutable donor columns**.

Let \(\omega_{ij}=W_{ij}/\lambda_j\) in those columns. The true scalar relation \(\lambda_j p(T_j)P_{11}'(T_j)=\varepsilon f(T_j)\) then gives the exact identity
\[
 \frac{L^\mathsf T W V}{C_*A_*\varepsilon}
 =-\sum_{j\text{ in last six}}
   \frac{f(T_j)}{k_5(T_j)(T_j-\zeta)P_6'(T_j)}
      \sum_{\substack{i>j\\i\ne w}}
            \omega_{ij}\frac{p(T_i)}{T_i-\zeta}.
\]
Every \(\omega_{ij}\) in this sum comes from the actual independent pure-word/\(N\) equations at that donor, not from later row fitting. The joint root sets this expression exactly to zero. Once the finite scalar mesh is fixed at that root, two remaining weighted taps set \(L^\mathsf TW(ET^3K)=L^\mathsf TW(EJK)=0\). The third read \(L^\mathsf TWL=0\) follows from the exact invariant identity, and is checked separately. Thus all three true inputs through size six are paid; no tolerance-based identification of their residuals is used.

The strictness proof and the paired-error test are separate. The replay uses actual original normalized and unscaled weight recursions, and also directly evaluates \(\sum_i b_i\epsilon_t(i)\epsilon_u(i)\) for all 180 rooted pairs, where \(\epsilon_t=A\mathbf F_t-\mathbf c^{|t|}/|t|\). A nonzero ordinary size-eleven residual prevents any order-twelve or stage-bound claim.