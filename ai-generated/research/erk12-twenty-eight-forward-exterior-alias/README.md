# A forward fold outside the integration interval, and its endpoint obstruction

This is a scoped real order-twelve result for the signed splice, **not** a new stage upper bound or a general exclusion of 20. The established explicit real bound is [21 stages](../erk12-twenty-one-real/README.md). The previous eight-site 20-stage exit used nine forward rows and five reverse donors; the geometry here instead uses eight forward rows and six reverse donors.

## A genuine alternate forward fold

Leave the first seven rows of the [sharp eight-row grade-five chart](../erk-signed-reverse/SHARP-PAID-ERK-GRADE-FIVE.md) in place. Write \(x_*=1/3\), let \(D_4\) be its original cubic decoder, and set \(\ell=E_7-\operatorname{ev}_{x_*}D_4\). Use the movable compensated eighth row from the [grade-six continuation](../erk-single-quadratic-defect/REPAIRED-ELEVEN-ROW-DENSE-SIX.md):
\[
 A_8=I_dD_4+\frac{I_d H}{H(x_*)}\ell ,
\]
where \(H,S\) are the exact polynomials there and \(S(x_*)/H(x_*)=120\). The quartic decoder \(D=D_5\) uses the literal reads at \(0,1,x_*,d\), and the old mixed read at \(1/2\). Require these nodes distinct.

On arbitrary raw data \(D-D_4\) satisfies the homogeneous endpoint conditions and the homogeneous old mixed condition. Its polynomial lies in the two-dimensional space spanned by \(H,S\). Evaluation at \(x_*\) leaves
\[
 D-D_4=\ell H/H(x_*)+\alpha(S-120H)
\]
for a linear form \(\alpha\). That form is nonzero, since the new raw coordinate occurs only in \(D\). Thus the actual equality of incoming rows \(A_8=I_dD\), including the zero tap of the new coordinate in \(I_dD\), holds if and only if
\[
 I_d(S-120H)=-d^2(24d^3-55d^2+40d-10)=0.
\]
The only admissible real zero is \(1.175<d<1.176\), outside \([0,1]\). Indeed the derivative in \(d\) is \(-20d(d-1)(2d-1)(3d-1)\); the values at \(d=0,1/2,1\) are \(0,3/16,1\), and the signs on the monotonicity intervals give the assertion. The eighth row is a true derivative read through size six at this clock. The old physical row at clock one is not such a read.

The scalar mesh itself is possible. Start with monic orthogonal polynomials \(P_4,P_5\) for the positive measure \(X(1-X)(d-X)\,dX\) on \([0,1]\). The eight nodes \(0,1,d\) and the five distinct zeros of \(Q=P_5+\theta P_4\) give an interpolatory quadrature exact through degree eleven. Indeed the nodal polynomial is the weight polynomial times \(Q\) and annihilates the polynomials of degree at most three by integration. For small \(\theta\), the five zeros stay simple in \((0,1)\). At \(\theta=0\), exactness through twelve shows the five inside masses are positive by testing the weight polynomial times the squared product of the other four factors. For each fixed node, test \(Q^2\) times the two other fixed-node factors: the two endpoint masses are positive, and the exterior mass is negative. All eight stay nonzero for sufficiently small \(\theta\). If \(\theta\ne0\), degree twelve already fails, by testing the nodal polynomial times \(X^4\). This last statement concerns scalar quadrature only.

With six conventional signed reverse donors and their six copy fusions, the two forward fusions would now be the origin and \(d\), instead of the origin and one: \(8+6+8-2=20\). In this proposed fusion the scalar site \(d\) cannot transmit its reverse innovation into a later scalar site. Such a tap leaves a nonzero later-scalar coefficient in its weighted-transposed row, inconsistent with the displayed literal forward eighth row. The reciprocal signed adjustments only affect old donor columns. There is no cancellation with the forward terms in that scalar predecessor coordinate, as all masses are nonzero and the corresponding earlier scalar row is distinct after the prescribed fusions. The same statement holds for the origin. These are conditions on the prescribed literal fusion, not restrictions on arbitrary explicit tableaux.

## Exact obstruction when the clock-one site does not receive

Suppose the scalar mesh has eight distinct live sites including \(0,1,d\) and pays degree eleven. Use the six-row degree-three reverse donor class of the 21-stage construction (or any donor class with the following stated identities): through reverse word length three its decoder \(D_R\) gives the nominal polynomial in \(Y\); at length four the discrepancy is in
\[
 V=\left\langle \sigma_1=Y^2(Y-1)^2,\;\sigma_2=Y(Y-1)(Y-\tfrac12)(Y-r)\right\rangle .
\]
Assume \(r\ne0,1\). Its mean read at length four is the original first-four RK4 output \(\mu_R\), with the fourth clock one. The two signed copies of each old donor have the same incoming row. At each scalar row the reverse primitive is \(I_yD_R\) plus arbitrary strict causal linear combinations of earlier scalar innovations; signed copy differences have no effect on actual words. The scalar sites of primal clock \(0,d\) do not transmit, as described above. **Assume the site of primal clock one receives no innovation.** The weighted transpose and lower-left attachment are \(T\) and \((I-TE)D\) as in the exact 21-stage construction.

Write \(\rho_t=|t|X^{|t|-1}/t!-D\Phi_{t,F}\). The exact finite replay gives rank three for the size-six discrepancies, and
\[
 U=\operatorname{span}\{\rho_t:\ |t|=6\text{ or }(|t|=7,\ t\text{ nonunary})\}
       =X(X-d)\mathbb R[X]_{\le4}.
\]
This uses the actual first eight rows, not formal samples. All these polynomials vanish at \(0,d\): at a nonunary size-seven root all children have size at most five, and at size six the new row is already truthful. The replay proves the required rank to obtain equality rather than inclusion.

At length four an actual reverse word \(W\) has its honest scalar values. If its old decoder discrepancy is \(\sigma\), its scalar reverse primitive discrepancy is
\[
 \delta_i(\sigma)=-I_{y_i}\sigma+\sum_{j<i}\Gamma_{ij}\sigma(y_j),\qquad y_i=1-x_i .
\]
The order-eleven and order-twelve conditions force
\(\sum_i\lambda_i h(x_i)\delta_i(\sigma)=0\) for every \(h\in U\) and every actual length-four discrepancy \(\sigma\). To see necessity, start with the unary parent of a chosen size-six or nonunary size-seven source and add four path operations, each a unary wrap or a leaf added at the current root. These realize words in \(L,X\); \(Y=1-X\) is obtained by linear combinations and shorter tests. Ancestor sources have shorter words, where the actual primitive and value are both honest, and vanish by degree-eleven scalar Fubini. The nonunary size-seven source has no size-six child; two erroneous branches anywhere would require size at least thirteen. Substitution of \((I-TE)D\), weighted transposition along the single path, and cancellation of the duplicate signed donors give the displayed sum, as in the full [rooted source test](../erk12-twenty-one-single-defect-lobatto-exit/README.md).

The whole two-dimensional space \(V\) is actual. Take \(W=Y L^3\mathbf1-4L^4\mathbf1\), whose nominal polynomial is zero. On the first four old rows \(L^4\mathbf1=0\), and \(L^3\mathbf1\) is supported on the fourth clock, which is one. Thus \(\mu_R W=1/24\) by ordinary order four. A nominal-zero discrepancy in \(V\) must be a multiple of \(\sigma_1-\sigma_2\), since it has degree at most three. Its integral is \(-\mu_R W\); since \(\int(\sigma_1-\sigma_2)=1/24\), it is exactly \(-(\sigma_1-\sigma_2)\). The bush word \(Y^4\) has leading coefficient one in its discrepancy; together the two span \(V\), in particular \(\sigma_1\).

Because the clock-one site has \(y=0\) and receives no innovations, its \(\delta\) is zero. The sites of clocks \(0,d\) give zero for every \(h\in U\); the remaining five active sites have nonzero weights and \(X(X-d)\ne0\). Their evaluation of \(U\) is invertible by five-point interpolation. This forces \(\delta_i(\sigma_1)=0\) at each of the five. At the first of these sites in reverse chronology, neither \(0\) nor \(d\) can supply a tap, and a clock-one observation would have \(\sigma_1(0)=0\). Thus its defect is \(-I_{y_i}\sigma_1\ne0\), since the integrand is nonnegative on the real line and positive off \(0,1\), and \(y_i\ne0\). Contradiction. This proof allows additional exterior scalar clocks and signed masses.

## Remaining receiving case

Allowing the clock-one row to receive innovations can give a genuine sixth active coordinate, so the argument just given no longer applies. For this larger chart the same necessary length-four tests instead fix a one-dimensional defect profile across the six sites \(B=\{i:x_i\ne0,d\}\):
\[
 \delta_i(\sigma)=\frac{s_\sigma}{\lambda_i x_i(x_i-d)N_B'(x_i)},\qquad
 N_B(X)=\prod_{j\in B}(X-x_j).
\]
This is the highest-coefficient identity for ordinary interpolation of degree at most four on six nodes. The receiving site \(y=0\) cannot come first among these active sites; otherwise \(s_{\sigma_1}=0\), and the earliest later nonzero reverse clock still has a nonzero uncorrected primitive. The earliest active nonzero \(y=a\) fixes \(s_\sigma\) by \(-I_a\sigma\). The next active site must meet a two-entry proportionality of primitives with the observation at \(a\); if \(a=r\), the identity
\[
 I_y(\sigma_1+4\sigma_2)=y^2(y-r)(y-1)^2
\]
gives a particularly small scalar gate and also prohibits \(y=0\) from being second. No exclusion or completed tableau is claimed for a later receiving clock-one row.

Run **python3 -B check.py** with SymPy. It checks the exact cubic orientation, literal incoming-row equality, every low rooted read, all leading discrepancy ranks and the exterior unary primitive relation over the cubic number field. The quadrature and causal contradiction above are mathematical implications, not floating-point screens.
