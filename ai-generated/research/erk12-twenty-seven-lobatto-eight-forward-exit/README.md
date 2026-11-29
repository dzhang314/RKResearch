# The twenty-row seven-node splice with the movable eight-row front cannot close

This excludes a different route to a real 20-stage order-twelve tableau: eight forward rows, six reverse donors, and seven Lobatto scalar sites with only an origin forward fold. The established exact ordinary real upper is [21](../erk12-twenty-one-real/README.md). This is not a general lower bound. The proof uses necessary ordinary rooted equations and allows the formerly restricted primal clock-one site to **receive and transmit** reverse innovations. It uses no requirement that all high reverse values be separately exact.

## Scope and the actual forward pencil

Retain the first seven rows and cubic decoder \(D_4\) of the [sharp grade-five chart](../erk-signed-reverse/SHARP-PAID-ERK-GRADE-FIVE.md). The eighth row is the [movable compensated row](../erk-single-quadratic-defect/REPAIRED-ELEVEN-ROW-DENSE-SIX.md), with clock \(d\):
\[
 A_8=I_dD_4+\frac{I_dH}{H(1/3)}(E_7-\operatorname{ev}_{1/3}D_4).
\]
Let \(D\) be the quartic interpolant with actual reads at \(0,1,1/3,d\) and the original mixed read at \(1/2\). Any real \(d\notin\{0,1/3,1/2,1\}\) is allowed, including exterior or other scalar mesh sites. The replay recomputes this physical head and every rooted coefficient through seven over \(\mathbb Q(d)\), not by evaluating nominal values on the rough rows.

Use seven distinct scalar sites including both endpoints, exact through scalar degree eleven, with live masses. In this geometry the sites are necessarily the seven Lobatto nodes: after extracting \(X(X-1)\), their monic degree-five nodal factor is orthogonal to all polynomials of degree at most four for the positive measure \(X(1-X)dX\), so is unique. The scalar masses \(\lambda_i\) are Lagrange integrals, nonzero as independently checked. Define \(y_i=1-x_i\). Take the regular six-row reverse donor class from the [22-stage construction](../erk12-twenty-two-real-lobatto/README.md) with a rough clock at any nonzero scalar \(y_i\) and its sixth mixed clock \(r\) at any of the four nonmidpoint interior \(y_i\). Thus both signed copies of each old donor use identical incoming rows, and the same six negative-copy fusions apply. The old decoder \(D_R\) is degree three. At any scalar site the reverse incoming row is \(I_yD_R\) plus arbitrary strict causal linear combinations of earlier scalar innovations, with signed-copy offsets to preserve those six fusions. The scalar site \(x=0\) is not allowed to transmit, as required for the proposed literal origin fold. It may receive: both a forward discrepancy and its primitive vanish there. Other sites, including \(x=1\), may both receive and transmit what their chronology permits. Use the signed weighted transpose \(T\) and forward attachment \((I-TE)D\).

The exact arithmetic replay checks every one of these 24 original reverse banks, before any choice of scalar tap:
* through reverse word length three all actual old profiles decode to the nominal polynomial;
* the space of actual old length-four discrepancies \(w-D_RW_{\rm old}\) is
\[
 V=\left\langle Y^2(Y-1)^2,\quad Y(Y-1)(Y-1/2)(Y-r)\right\rangle;
\]
* combining that space with the actual discrepancies for the length-five words \((1-Y)W\) gives exactly \(B=Y(Y-1)\mathbb R[Y]_{\le3}\).

## Necessary rooted tests

Write \(\rho_t=|t|X^{|t|-1}/t!-D\Phi_{t,F}\). Let \(U_6\) be the span of the size-six discrepancies, and \(U\) their span together with the nonunary size-seven discrepancies. Direct exact replay of the first eight rows shows that both spaces vanish at zero, with dimensions three and five, respectively. The two named pivot minors are
\[
 -\frac{d}{2592(2d-1)},\qquad
 \frac{d(125d^2-152d+50)}{1866240(2d-1)}.
\]
The quadratic discriminant is \(-1896\), so these ranks hold at **every** allowed real \(d\), not just generically. All replayed denominators are guarded by the indicated distinct clocks. The degree-at-most-six space \(U\) is exactly the kernel in \(X\mathbb R[X]_{\le5}\) of the nonzero polynomial-coefficient functional \(L_d\) listed in the source. The three literal basis rows of \(U_6\), after nonzero rescalings, are also generated there. Here \(X\mathbb R[X]_{\le5}\) is the six-dimensional space of polynomials of degree at most six vanishing at zero.

For an actual reverse word of length four the scalar word value is still true, and its scalar primitive discrepancy is
\[
 \delta_i(\sigma)=-I_{y_i}\sigma+
           \sum_{j\ {\rm earlier}}\Gamma_{ij}\sigma(y_j), \qquad \sigma\in V.
\]
Starting with a unary parent over the source and adding four path operations (each a unary wrap or an added leaf at the current root) gives the necessary order-eleven or order-twelve tests
\[
                  \sum_i\lambda_i h(x_i)\delta_i(\sigma)=0
                  \quad(h\in U,\ \sigma\in V).
\]
The source can be size six or nonunary size seven; the latter has no size-six child. Sources on later ancestors pay shorter words and vanish by polynomial Fubini and the scalar degree-eleven moments. Other branches on these particular tests are leaves. More generally, two erroneous children through size twelve are impossible because each erroneous child would have size at least six. To obtain exactly the displayed sum, substitute the forward attachment into the source error and move its single ancestral path to the reverse side by the signed weighted transpose. The old signed copies cancel. The nominal source contribution
\(\sum_i\lambda_i [h(x_i)I_{y_i}w-(I_{x_i}h)w(y_i)]\)
is zero by exact quadrature and Fubini. This is the same rooted argument as the [three contextual tests](../erk12-twenty-one-single-defect-lobatto-exit/README.md).

For \(h\in U_6\), running also the length-five \((1-Y)W\) context tests is necessary: add a leaf at the first source parent so it is nonunary and there is no intervening unary size-seven source. The scalar value of this word is still true. The actual span \(B\) above and polynomial Fubini therefore give, with the effective column functional \(C_{h,j}=\sum_i\lambda_i h(x_i)\Gamma_{ij}\),
\[
     \sum_j C_{h,j} f(y_j)
       =\sum_i\lambda_i (I_{x_i}h) f(y_i)
       \quad \bigl(h\in U_6,\ f\in B\bigr).
\]
No tests about unary size-seven sources or distinct vanishing of coupled high terms are assumed. The two displayed constraints already suffice to contradict this chart.

## First active pair and final active triple

Call all sites other than \(x=0\) active; there are six. Evaluating \(X\mathbb R[X]_{\le5}\) on the six active clocks is invertible. Let \(P_i\) be its corresponding cardinal polynomials. Define \(D_i(d)=L_d(P_i)/\lambda_i\). The first displayed rooted tests force
\[
 \delta_i(\sigma)=s_\sigma D_i(d)
\]
for each \(\sigma\in V\), with one shared \(s_\sigma\) across the six sites. The \(D_i(d)\) are explicit cubics over the Lobatto field. Given the first two active sites \(a,b\), the first row sets \(\delta_a=-I_{y_a}\), and the second row has at most one preceding active probe. If \(y_a\ne0\), eliminating its coefficient gives the necessary restriction
\[
 \det\!\left(D_a I_{y_b}-D_b I_{y_a},\ \operatorname{ev}_{y_a}\right)\big|_V=0 .
\]
This holds even if either \(D_i(d)\) vanishes. If \(y_b=0\), its primitive is zero and the same equation is tested directly. If \(y_a=0\), this endpoint has both zero primitive and zero evaluation on \(V\); the first later nonzero \(y_b\) has an uncorrected nonzero primitive for \(Y^2(Y-1)^2\). So necessarily \(D_a(d)=0\) in that case. Nothing is divided by a candidate \(D_i(d)\).

For the terminal condition let \(l,p,k\) be the last, penultimate, and third-last active sites. Then \(C_{h,l}=0\). If neither \(l\) nor \(p\) has \(y=0\), take the factored \(B\)-cardinal \(f\in B\) at \(p\) among the four nonzero reverse clocks other than \(l\). The right side of the second displayed rooted formula is now the known functional \(G_f(h)\); the left side is \(C_{h,p}\) (a zero-clock term is invisible and \(C_{h,l}=0\)). Only \(l\) can read that column, so \(G_f\) is proportional to \(h\mapsto h(x_l)\). The two relevant two-by-two minors on the three named basis rows must vanish. The third basis evaluation at every active \(x\) is nonzero; using it for both minors in particular imposes no additional assumption.

If \(y_p=0\), use the same four-site \(B\)-cardinals, this time at \(k\) and excluding \(l\). The unknown column \(C_{h,k}\) lies in the span of evaluation at \(x_p,x_l\), so the corresponding three-by-three determinant of \(G_f,E_{x_l},E_{x_p}\) must vanish. If \(y_l=0\), instead use the four nonzero reverse clocks other than \(p\), with the cardinal at \(k\). Now \(G_f=C_{h,k}+f(y_p)C_{h,p}\), but both terms still lie in the span of evaluation at \(x_p,x_l\), so the same determinant applies. These are necessary without any assumption of independence between those terminal evaluations.

## Exact census

All of these terminal gates and first-pair gates are polynomial in \(d\) over the real Lobatto field. The replay strips only the four inadmissible forward clock factors \(d,d-1,d-1/3,d-1/2\). Among the 20 possible ordered terminal pairs with neither at the endpoint, the gcd of the two minors is already a unit in each case. For the 20 triples of each remaining endpoint type the terminal test alone leaves four linear and 16 quadratic polynomials. Across all \(6!=720\) active chronologies and every one of the four mixed reverse clocks, the gcd with the appropriate first-pair gate is a unit: **2,880 of 2,880**. The six rough reverse clocks make no difference after the stated actual word-space replay. Thus no real \(d\) and no choice of causal scalar taps satisfy the necessary ordinary rooted conditions.

Run **python3 -B check.py** with SymPy, next to the published 22-stage packet. Symbolic forward replay is in **forward.py**. The reverse replay and small polynomial gcds use exact arithmetic in the published positive Lobatto radical field; there are no interval or optimizer calls. Degenerate forward clocks, a different reverse bank, and the [eight-site receiver case](../erk12-twenty-eight-forward-exterior-alias/README.md) are outside this proof.
