# Exact ordinary order twelve in 21 strictly explicit real stages

There is a strict 21-stage real tableau with **ordinary order exactly twelve**: all **7,813** rooted conditions through twelve hold by equality, and the size-thirteen bush has normalized defect in \((7.873\times10^{-7},7.874\times10^{-7})\). This improves the separately verified [22-stage real upper](../erk12-twenty-two-real-lobatto/README.md). It does not establish minimality, or a method over every field or even over the rationals. Unlike the excluded [ten-forward/seven-node chart](../erk12-twenty-one-single-defect-lobatto-exit/README.md), this uses nine forward rows and eight scalar nodes, including neither a scalar midpoint nor a zero-weight midpoint node.

## Algebraic tableau and real root

The centered scalar mesh is \(0,1\) together with \(x=(1+z)/2\) for
\[
 z\in\{-t,-v,-s,s,v,t\},\qquad 0<s<v<t<1.
\]
If \(\alpha=s^2+v^2+t^2\), the three squares are roots of
\[
 Z^3-\alpha Z^2+(2\alpha/3-5/11)Z-\alpha/21+10/231 .
\]
The two formulas
\(\alpha=(231v^6-105v^2+10)/(231v^4-154v^2+11)\),
\(s^2+t^2=\alpha-v^2\),
and \(s^2t^2=(11\alpha-10)/(231v^2)\)
present a small rational-function radical tower. The reproducible exact program [identity8.py](identity8.py) forms the scalar compatibility \(H(v,s,t)=0\) below; the denominator of its inverse gives an irreducible degree-28 polynomial \(P(v)\). The [specialization](specialize8.py) proves a linear gcd of the \(t\) quartic and the compatibility polynomial over \(\mathbb Q[v]/(P)\), recovering \(t=t(v)\) and \(s^2=\alpha-v^2-t(v)^2\). It checks \(H=0\) exactly. The arithmetic is done in the quadratic quotient over \(\mathbb Q[v]/(P)\); choosing the oriented real evaluation does not require asserting that this second quotient is a field.

[real_embedding.py](real_embedding.py) gives exact opposite rational signs for \(P\) on a width \(10^{-80}\) bracket, certifies its derivative does not vanish there, and selects the orientation by outward square-root bounds. The resulting values are approximately
\[
 (s,v,t)=(0.158849143805499,\ 0.523935766895673,\ 0.844436597174637).
\]
The polynomial, rational expression for \(t\), and rational expression for \(s^2\) are emitted as part of the literal. All arithmetic equalities and linear-system pivots are checked in the exact quotient; evaluations in the real embedding preserve these equalities and inverses. The real interval separately determines the orientation, node separation, and the strict sign of the next-order defect.

## Forward and reverse blocks

The nine forward rows and their degree-four decoder \(D_F\) are the same initial rational block as in the 22-stage construction. They are exact through rooted size five in the normalization
\[
 g_\tau(X)=|\tau|X^{|\tau|-1}/\tau!,\qquad
 \rho_\tau=g_\tau-D_F\boldsymbol{\Phi}_{\tau,F},
\]
where \(\boldsymbol{\Phi}_{\tau,F}\) is the restriction of the Butcher weight vector for \(\tau\) to the nine forward stages, and \(\tau!\) is the rooted tree factorial. The size-six discrepancy space is
\[
 U_6=\langle h_0,h_1\rangle,\qquad
 h_0=X(X-1)(2X-1),\quad h_1=h_0(2X-1)^2.
\]
Together with the nonunary size-seven discrepancies this gives the four-dimensional space \(U=X(X-1)(2X-1)\mathbb R[X]_{\le3}\). These finite statements can be checked on the original nine rows, as in the [previous exact low-profile replay](../erk12-twenty-one-single-defect-lobatto-exit/check.py). All these discrepancies and the unary size-seven discrepancies vanish at both endpoints. At \(1/2\) the unary discrepancy satisfies \(\rho_{[\tau]}(1/2)=I_{1/2}\rho_\tau\) for \(|\tau|=6\), where \(I_c f=\int_0^c f\). This uses the actual midpoint input \(I_{1/2}D_F\): the difference between the old degree-three decoder used to append it and \(D_F\) lies in the degree-four kernel of both endpoints and the zeroth/first moments, spanned by the symmetric zero-mean \(X(X-1)(X^2-X+1/5)\).

For the six reverse donors, use a four-stage RK4 seed with clocks \(0,a_R,b_R,1\) and its physical endpoint, where \(a_R=(1+t)/2\) and \(b_R=(1+s)/2\), and append the strict mixed row at \(r=(1+v)/2\). The five chronological taps of this last donor are recovered by a nonsingular five-row system. The actual degree-three reverse decoder \(D_R\) reproduces every word through length three in primitive \(L\) and reverse clock multiplication \(Y\). The exact stage replay checks that the length-four decoder discrepancies lie in
\[
 V=\langle Y^2(Y-1)^2,\ Y(Y-1)(Y-1/2)(Y-r)\rangle.
\]
For a length-four word \(W\) with nominal polynomial \(w\), the stored reverse rows also check that the discrepancies for \((1-Y)W\) vanish at both endpoints, and those for \(LW\) have values \(0,\int_0^1(w-D_RW)\) at the two endpoints. These are literal word evaluations, not rank or minimality conjectures.

The scalar quadrature uses all eight nodes and is exact for polynomials of degree at most eleven. For their six interiors the reverse chronological order of primal centered clocks is
\[
 (-v,\ t,\ s,\ -s,\ -t,\ v).
\]
Each scalar reverse row uses \(I_yD_R\) at \(y=1-x\) and can include a linear combination of discrepancies at earlier interior stages (the stage values minus \(D_R\) at that site), with lower-triangular coefficients \(\Gamma_{ij}\). Neither endpoint transmits. Five original positive donor clocks plus the repeated reverse endpoint are all on the scalar mesh. Each original donor has a negative copy of equal incoming row. The reciprocal signed-coefficient normalization in the generator makes each negative copy fold with the corresponding scalar row after the weighted transpose. The forward attachment in primal chronology is \(B=(I-TE)D_F\), where \(T\) is the signed weighted transpose of the reverse matrix and \(I,E\) are primal integration and evaluation. Its 29 raw rows fold by actual row equality to 21, including both forward endpoints.

## Exact order proof and the coupled conditions

For a rooted child \(\tau\), its incoming suffix error is \((TE-I)\rho_\tau+T e_\tau\), where \(e_\tau\) is the suffix derivative error; this follows immediately from \(B=(I-TE)D_F\). No child of size at most five has any error, so two erroneous children cannot occur through size twelve. Expand each product in a rooted tree using just one source, and move its path to the signed reverse side. Nominal factors from a sibling subtree \(u\) are \(X^{|u|}/u!\). For reverse word \(W\) of length \(d\) encountered on a source path, the signed original donors cancel and the exact scalar contribution is
\[
 \mathcal R_\rho(W)=\sum_i\lambda_i\bigl[\rho(x_i)(LW)_i-(I_{x_i}\rho)W_i\bigr].
\]
Across these trees \(d\le11-|\tau|\). The nominal formula is zero by scalar quadrature and Fubini: \(\int_0^1\rho(x) I_{1-x}w\,dx=\int_0^1 I_x\rho\, w(1-x)\,dx\). Both polynomial products have degree at most eleven. Reverse words through length three and their one-step primitives at the scalar sites are honest, so they pay all the shorter cases.

At length four write \(\sigma=w-D_RW\in V\), and let \(\delta_i(\sigma)=-I_{y_i}\sigma+\sum_j\Gamma_{ij}\sigma(y_j)\) be the scalar primitive defect. The scalar *value* of the word is still honest. For each \(h\in U_6\) put
\[
 C_{h,j}=\sum_i\lambda_i h(x_i)\Gamma_{ij},\qquad
 \mathcal E_h(f)=\sum_j C_{h,j}f(y_j)-\sum_i\lambda_i h(x_i)I_{y_i}f .
\]
The construction imposes eight linear identities \(\mathcal E_h=0\) on the four-dimensional space \(B_5=Y(Y-1)\mathbb R[Y]_{\le3}\) for the two basis rows of \(U_6\). It imposes four more, extending the honest reverse length-four payout to \(U\times V\). This covers all size-six length-four and nonunary size-seven length-four sources, and every size-six length-five source whose innermost operation multiplies by \(1-Y\). The latter reads a true scalar value and its old reverse discrepancy lies in \(B_5\).

The terms with an innermost primitive at length five are different. The attached size-six source and its unary size-seven parent occur together with the same sibling factors. Their sum is \(\mathcal R_{h}(LW)+\mathcal R_{\rho_{[\tau]}}(W)\), not two separate zero tests. Put \(K_*(X)=4X(1-X)\). Modulo \(U\) the parent discrepancy is \((I_{1/2}h)K_*(X)\). Since the old length-five primitive discrepancy vanishes at 0 and has value \(\int\sigma\) at 1, its \(\mathcal E_h\) test reduces to \(Y\int\sigma\) modulo \(B_5\). The four remaining coupled conditions are therefore exactly
\[
 \mathcal E_h(Y)\int_0^1\sigma+
 \sum_i\bigl[C_{h,i}+\lambda_i((I_{1/2}h)K_*(x_i)-I_{x_i}h)\bigr]\delta_i(\sigma)=0
 \quad(h=h_0,h_1;\ \sigma\text{ in the two-element basis of }V).
\]
This exhausts all possible sources through twelve. The following gives an exact simultaneous solution, not extrapolation from numerical fits.

For this chronology, the second reverse basis polynomial vanishes at the first sensor \(r\). The four \(U\)-orthogonalities leave each \(\delta\) uniquely determined by its first two coordinates. Equivalently, the six numbers \(\lambda_i h_0(x_i)\delta_i\), in centered coordinates \(z_i=2x_i-1\), are \((a+b z_i)/\prod_{j\ne i}(z_i-z_j)\) for two scalars \(a,b\); this follows by comparing highest coefficients in degree-five Lagrange interpolation. Similarly \(C_h\) is fixed by its \(B_5\) moments and its penultimate coordinate \(C_{h,4}=\lambda_5h(x_5)\Gamma_{5,4}\), last coordinate zero. Taking \(g=\Gamma_{5,4}\) and \(k=\Gamma_{1,0}\), the second-basis column of the coupled equations is affine in \(g\) alone; subtract \(v^2\) times the first row from the second to eliminate \(g\) and define \(H\). Solve the first second-column equation for \(g\), and the first first-column equation for \(k\). The exact function-field identity verifies that the remaining eliminant is divisible by \(H\) with an invertible denominator at this specialization. The literal builder also checks all four coupled equalities *directly* in the quotient, independently of that divisibility simplification, along with all 12 chronological linear constraints. The unused tap \(\Gamma_{4,0}\) is fixed to zero.

## Independent exact replay

Run `./replay.sh` with Python 3 and [python-flint](https://pypi.org/project/python-flint/) (checked with 0.9.0). The emitter creates exact compressed JSON in scratch, then verifies the pinned uncompressed literal SHA-256. The literal is regenerated from source rather than checked in as a multimegabyte coefficient dump.

[replay_sources21.py](replay_sources21.py) imports neither the builder nor the reduced systems. From separately emitted raw/literal data it checks every strict transposed entry, the actual forward primitive attachment, and all fusions. It then enumerates all rooted shapes by leaf graft at every vertex, computes actual original reverse words through the needed lookahead, and evaluates each high-source contribution using the raw tableau. It checks all **7,813 exact identities**, with **1,400 individually nonzero terms paired in 700 ordinary trees**, plus the exact nonzero next bush. The two checks use exact rational polynomial arithmetic and do not test a rounded tableau. No Lean theorem is claimed here.

A separate [finite-place cross-check](independent_modular.py) evaluates the literal Butcher recursion at two simple split places (137 and 139), testing all 7,813 conditions and a unit next-bush defect at each. It does not replace the exact real-embedding construction or characteristic-zero replay.
