# A twenty-stage eight-forward/five-reverse splice needs an exterior exception

This is a **scoped necessary theorem**, not a general lower bound or a new construction. It concerns the width arithmetic \(8+5+8-1=20\) with the usual five signed donor fusions and a single forward origin fold. Unlike the earlier eight-site result, the forward head is the sharp movable eight-row head, and the primal clock-one scalar site can both receive and transmit reverse innovations. The known exact real ordinary upper is [21 stages](../erk12-twenty-one-real/README.md).

Let \(d\) be the movable forward clock; require \(d\notin\{0,1/3,1/2,1\}\). Define
\[
 P(X)=24X^3-55X^2+40X-10,\qquad
 Q(X)=48X^3-123X^2+100X-29 .
\]
The unique real roots \(d_*\) of \(P\) and \(d_\#\) of \(Q\) satisfy \(1.175<d_*<1.176\) and \(1.35<d_\#<1.36\). If the specified splice has ordinary order twelve and \(d\ne d_*\), then its **last active scalar stage in reverse chronology must be exterior**. Its primal clock \(x_l\) must satisfy one of
\[
 x_l=d_* \quad\text{or}\quad x_l=d=d_\# .
\]
In particular the entire family with all scalar clocks in \([0,1]\) and \(d\ne d_*\) is excluded. The case \(d=d_*\) and the two displayed exterior subcases are not closed by this proof.

## Exact scope

The eight-row forward bank is the same as in the [seven-site eight-forward result](../erk12-twenty-seven-lobatto-eight-forward-exit/README.md): seven fixed rows followed by the movable compensated stage, and its genuine degree-four decoder \(D\). The reverse bank is the [five-row regular truthful bank](../erk12-twenty-eight-site-five-reverse-exit/README.md): an actual three-stage RK3 seed with distinct \(0,a_R,b_R\), its actual order-three output row at reverse clock one, and the truthful fifth reverse row at \(r\in(0,1)\). Its nonzero-clock taps are \(\kappa\mu_1,\kappa\mu_2,r^2(r-1)\) into the corresponding original two nonzero stages and the output row, where \(\kappa=r^2(3-2r)\) and \(\mu\) is the original order-three readout. The reverse decoder \(D_R\) is quadratic interpolation of its true old observations at \(0,1,r\). Those observations are true through word length three, so the decoder is true through length two.

The scalar sites are eight distinct real clocks containing \(0,1\), with live masses \(\lambda_i\), exact through degree eleven. They can otherwise be arbitrary and their weights may be signed. Each scalar row at reverse clock \(y_i=1-x_i\) reads \(I_{y_i}D_R\) plus any strict causal linear combination of scalar innovations, with the usual old signed offsets having no effect on actual words. The primal origin \(x=0\) cannot transmit backwards (it is to fold literally in the weighted transpose), but it may receive. The primal endpoint \(x=1\) has no further restrictions. The forward attachment is the signed-transpose block \((I-TE)D\).

Here \(I_x\) denotes the polynomial primitive from zero, \(L\) is the actual reverse primitive, \(Y\) the reverse clock multiplier, and \(X=1-Y\) on reverse profiles. The source discrepancy for an actual forward rooted shape is \(\rho_t=g_t-D\Phi_{t,F}\), \(g_t=|t|X^{|t|-1}/t!\). The shifted moment/source method used below is the [literal subtree expansion and path transposition](../erk12-twenty-one-single-defect-lobatto-exit/README.md); specifically, for a word \(W\) the contribution of a source \(h\) is
\[
 {\cal R}_h(W)=\sum_i\lambda_i\{h(x_i)(LW)_i-(I_{x_i}h)W_i\}.
\]
The signed old copies cancel. The nominal terms cancel by scalar degree eleven and polynomial Fubini. Two simultaneous erroneous child terms cannot occur through size twelve since their sizes are at least six. Root wrapping and adding a leaf realize the two path operations; \(Y=1-X\) is obtained by linear combinations including shorter contexts.

## First exactness forced on scalar reverse values

Let \(U_6\) be the span of size-six discrepancies, \(U\) its sum with nonunary size-seven discrepancies, and \(U_8\) the latter enlarged by all size-eight trees with all immediate children of size at most five. On the **actual** eight forward rows, the exact replay gives the ranks
\[
 \dim U_6=3,\qquad \dim U=5,\qquad
 U_8=X\mathbb R[X]_{\le6}\quad(d\ne d_*).
\]
In the degree-seven coefficient basis the indicated physical seven-by-seven determinant is
\[
 -\frac{17d\,P(d)}{1119744000(2d-1)} .
\]
All profiles vanish at zero. This last rank uses 47 size-eight shapes with no high child, not nominal data or an assumption of general grade-eight exactness. From the prior symbolic replay, \(U\) is the kernel of a nonzero explicit \(L_d\) on \(X\mathbb R[X]_{\le5}\).

Write \(q_3(Y)=Y(Y-1)(Y-r)\), and let
\[
 S_i(f)=-I_{y_i}f+\sum_{j\ {\rm earlier}}\Gamma_{ij}f(y_j).
\]
Any actual reverse word of length three is honest on the scalar sites. Its old discrepancy lies in \(\mathbb Rq_3\), with \(q_3\) itself obtained from the word \(Y^3\). Every source defining \(U_8\) gives the necessary term \(\sum_i\lambda_i h(x_i)S_i(q_3)=0\) at length three. The specified size-seven and size-eight shapes have no internal high child, and any later source gets a shorter honest test. The seven sites other than \(x=0\) are called **active**. Because evaluation of \(X\mathbb R[X]_{\le6}\) is invertible there, \(S(q_3)\) vanishes on the active sites. Thus all actual length-four scalar word values are honest on the active sites. An unpaid value at the primal origin cannot affect another site, and its own source or primitive contribution vanishes.

Consequently the first nonzero \(y=a\) in active chronology satisfies \(I_aq_3=0\): a preceding active site can only have \(y=0\), where \(q_3=0\). Explicitly \(r=a(4-3a)/(6-4a)\), and the denominator cannot vanish in this equation. This entrance condition is not needed to prove the terminal obstruction.

## The actual next defect map has rank two

The old length-four discrepancies, together with \(q_3\), span \(Y\mathbb R[Y]_{\le3}\). Here are four actual directions. The pure word \(Y^4\) gives degree four. The cubic \(q_3\) has degree three. A nominal-zero length-three combination \(v\) can be chosen with \(\mu v\ne0\): if \(\mu Y^3\ne0\), use \(L^2Y-Y^3/6\), since \(L^2Y=0\) on the original three rows; otherwise use \(L(Y^2)-Y^3/3\), whose original readout is \(a_R/6\). The old decoder \(D_R Lv\) has values \(0,m,\kappa m\) at \(0,1,r\), with \(m=\mu v\), so is \(mY(2r+(1-2r)Y)\). This is the first nonzero degree-at-most-two direction. For the other, use \(L(Y^3)-Y^4/4\). Its old values at \(1,r\) are \(\mu Y^3-1/4,\ \kappa\mu Y^3+r^2(r-1)-r^4/4\). Subtract \(\kappa\) times the first from the second to obtain \(-r^2(1-r)^2/4\ne0\). It is therefore independent of the previous quadratic direction.

For \(h\in U\) the length-four source test now forces \(\sum_i\lambda_i h(x_i)S_i(f)=0\) on that entire space; all interfering size-eight or larger sources have length at most three, which is already paid. The case \(f=q_3\) is paid as above. Thus the image of \(S\) on \(Y\mathbb R[Y]_{\le3}\) is contained in a two-dimensional space \(N\): the signed orthogonal complement of the actual five-dimensional \(U\) on the seven active sites.

The image is actually **all** of \(N\). At the first two nonzero active reverse clocks \(a,b\), the two functional rows are \(-I_a\) and \(-I_b+\Gamma_{ba}\operatorname{ev}_a\) (an earlier active zero clock cannot contribute). If these were proportional, evaluate on \(Y(Y-a)^2\) and \(Y^2(Y-a)^2\), whose observations at \(a\) vanish. The ratios of their primitives at \(a\) and \(b\) would agree. For any nonzero real \(t\), that ratio is the mean of \(Y\) for the strictly positive-off-finitely-many-points density \(|Y|(Y-a)^2\) on the interval between \(0\) and \(t\). It is strictly increasing with \(t\) for either common sign, and has different signs across zero. The clocks \(a,b\) are distinct, so this is a contradiction. No assumptions about signs of quadrature masses or about a nonzero \(\Gamma\) were needed.

## The coupled unary condition fixes the last clock

For \(h\in U_6\), define \(C_{h,j}=\sum_i\lambda_i h(x_i)\Gamma_{ij}\) and
\[
 {\cal E}_h(f)=\sum_j C_{h,j}f(y_j)-\sum_i\lambda_i h(x_i)I_{y_i}f.
\]
The same five **necessary** rooted conditions used for the [earlier five-row reverse proof](../erk12-twenty-eight-site-five-reverse-exit/README.md) give \({\cal E}_h=0\) on \(Y\mathbb R[Y]_{\le4}\). In brief, use \(Y^3,XY^3,X^2Y^3\) to pay \(q_3\mathbb R[Y]_{\le2}\). The extra leaves are at the source parent, skipping the interfering lower unary parents. Use also \(Lv,XLv\) for the nominal-zero length-three word \(v\) above: their actual scalar values vanish, as does the lower source context at \(v\), and their original decoders are two independent quadratics vanishing at zero (the second vanishes at \(y=1\) and does not vanish at \(r\)). These five directions are independent by their leading degrees and the two quadratic endpoint values. This step does not assume that the two contributions in the final unary test vanish separately.

Take a size-six source tree with discrepancy \(h\), and write \(h'\) for its unary parent's discrepancy. For an old length-four discrepancy \(f=w-D_RW_{\rm old}\), the length-five term and its unary parent appear **together** as \({\cal R}_h(LW)+{\cal R}_{h'}(W)\). The old length-five discrepancy has degree at most five and vanishes at zero, so its standalone \({\cal E}_h\) term has just been paid. All later possible ancestor sources vanish at length three or shorter. Expanding the scalar primitive and value differences leaves the exact necessary pair
\[
 \sum_i\bigl(C_{h,i}-\lambda_i I_{x_i}h+\lambda_i h'(x_i)\bigr)S_i(f)=0 .
\]
It extends to all \(f\in Y\mathbb R[Y]_{\le3}\) because \(S(q_3)=0\) on the active sites. As their image is \(N\), the coefficient row annihilates \(N\).

Let \(J\) be the six sites other than the two endpoints (they need not lie inside \([0,1]\)), and \(M(Y)=\prod_{i\in J}(Y-y_i)\). Write \(e\) for \(x=1\). From \({\cal E}_h=0\) and scalar Fubini, the difference \(C_{h,i}-\lambda_i I_{x_i}h\) annihilates \(Y\mathbb R[Y]_{\le4}\) on these six sites, vanishes at the origin, and is unconstrained by those moments at \(e\). Thus it equals \(\theta_h/(y_iM'(y_i))\) on \(J\), and a value \(a_h\) at \(e\). Write \(\chi(\delta)=\sum_{i\in J}\delta_i/(y_iM'(y_i))\), \(c_e(\delta)=\delta_e\), and let \(b\) be the nonzero covector on \(N\) defined by
\[
 \sum_i\lambda_i h_*(x_i)\delta_i=L_d(h_*)b(\delta)
   \quad\text{for } h_*\in X\mathbb R[X]_{\le5},\quad \delta\in N .
\]
This is valid since \(U=\ker L_d\) and the whole space has rank six on the active sites. Put \(\ell'(h)=L_d(h')\) for the three chosen physical source combinations. The coupled row identity is
\[
               \ell'(h)b+\theta_h\chi+a_h c_e=0\quad\text{on }N .
\]

Use the barycentric element \(B_i=1/(\lambda_i x_i F'(x_i))\) on the active sites, where \(F(X)=\prod_{i\ {\rm active}}(X-x_i)\). It annihilates all \(X\mathbb R[X]_{\le5}\), so \(b(B)=0\); also \(c_e(B)\ne0\). Finally,
\[
 \chi(B)=\sum_{i\in J}\frac1{\lambda_i x_i y_i^2 M'(y_i)^2}\ne0 .
\]
To verify this even for signed rules and exterior clocks, form the Vandermonde Gram matrix of the six \(y_i\) with weights \(\lambda_i x_i y_i^2\). It is nonsingular by the distinct live sites. The displayed scalar is its bottom inverse diagonal entry by ordinary top-coefficient interpolation. Its cofactor is the leading five-by-five determinant, which equals the strictly positive continuous polynomial Gram determinant for density \(x(1-x)^2\) by degree-eleven exactness. The endpoint contributions vanish. Hence the two covectors \(\chi,c_e\) are both nonzero on \(\ker b\).

Let \(l\) be the last active scalar site; its \(C_{h,l}=0\) by chronology. If \(l\in J\), then \(\theta_h=-\lambda_l I_{x_l}h\,y_l M'(y_l)\) is specified. Eliminating \(a_h\) by evaluating at \(B\) shows that \(\ell'(h)\) is a fixed scalar times \(I_{x_l}h\) on the three source rows. If \(l=e\), then \(a_h=-\lambda_e I_1h\); eliminate \(\theta_h\) at \(B\) instead to get the same conclusion. In both cases the remaining covector after elimination is a multiple of \(b\) because it vanishes on the one-dimensional \(\ker b\). This proves a genuine last-clock requirement without solving for the taps.

## Exact last-clock classification

On the three exact scaled source rows \(H_0,H_1,H_2\) in the symbolic forward replay, the unary functional has values
\[
 \ell'_0=d(d^2+3d-3),\qquad
 \ell'_1=-d(2d-1)(44d^2-89d+38),\qquad
 \ell'_2=-20d(d^2+3d-3).
\]
The first two have only the excluded common root \(d=0\); in particular the scalar of proportionality cannot be zero. Writing \(J_i(x)=I_x H_i\), exact polynomial identities give
\[
 J_2(x)+20J_0(x)=x^2(x-d)P(x),\qquad
 \left.(J_0\ell'_1-J_1\ell'_0)\right|_{d=x}
     =x^4P(x)Q(x)/60 .
\]
The active clock \(x_l\ne0\). The first equality implies \(x_l=d\) or \(P(x_l)=0\). If \(x_l=d\), the rank guard \(P(d)\ne0\) makes the second equality imply \(Q(x_l)=0\). The exact replay verifies the bracketed unique real roots of both cubics; for example the Bernstein coefficients of \(Q\) on each half of \([0,1]\) are all strictly negative. This yields the stated classification.

Run **python3 -B check.py** with SymPy next to the preceding symbolic eight-forward packet. It replays the actual forward generators, the 47 extra rooted shapes, the determinant, the unary polynomial values, the two factorizations, and the real root guards. The Gram and path computations above are mathematical implications. This proof neither asserts a candidate in either exterior branch nor excludes the boundary \(d=d_*\).
