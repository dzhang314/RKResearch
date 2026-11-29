# The real 20-stage eight-node splice with a truthful five-row reverse block cannot close

This is a second **scoped obstruction**, not a global real stage lower bound. It covers the nine-forward, five-reverse signed splice with eight weighted scalar nodes, including **arbitrary asymmetric meshes and signed scalar weights**. Without asking the endpoints to transmit, the order equations fail before any physical folding. Even allowing endpoint transmissions, width at most 20 forces the same failure if the five prescribed signed fusions are retained. The verified [21-stage real upper](../erk12-twenty-one-real/README.md) uses six reverse donors and is not in this chart.

## Scope and genuine forward data

Take the unchanged first nine rational rows and decoder \(D_F\) of that exact 21-stage method. The forward decoder is exact on all genuine rooted derivatives through size five. With \(z=2X-1\), put \(h_0=X(X-1)z,\ h_1=X(X-1)z^3\). The ordinary grade-six discrepancy polynomials \(\rho_\tau=g_\tau-D_F\Phi_{\tau,F}\) span \(\langle h_0,h_1\rangle\), and together with the nonunary size-seven discrepancies they span
\[
 U=h_0\,\mathbb R[z]_{\le3}.
\]
The grade-seven discrepancies vanish at both endpoints. For a size-six tree with discrepancy \(h\), its unary parent has discrepancy \(I_{1/2}h\) at \(1/2\), so modulo \(U\) its size-seven discrepancy is \((I_{1/2}h)K_*(X)\) with \(K_*(X)=4X(1-X)\). These are exact original-tree identities, replayed on the actual nine rows.

The eight distinct scalar sites are the endpoints \(0,1\) and six interior \(x_i\) with nonzero weights \(\lambda_i\), exact through scalar degree eleven. They are not assumed symmetric or positive-weighted. Set \(y_i=1-x_i\). No interior site is the midpoint: see the independent mesh argument below. Both before and after endpoint fusions, reverse reads use \(I_yD_R\) plus arbitrary strictly earlier scalar innovations, a site's true row value minus its original decoder evaluation. The forward attachment is \(B=(I-TE)D_F\) with \(T\) the signed weighted transpose, as in the positive construction.

Use the same five reverse rows as in the [seven-site obstruction](../erk12-twenty-real-five-reverse-lobatto-exit/README.md): a genuine RK3 seed at distinct \(0,a_R,b_R\), its output row at reverse clock one, and a truthful fifth row at an interior \(r\) formed by integrating the exact length-two word data. The old three receiver weights are \(\mu=(\mu_0,\mu_1,\mu_2)\), and the tap from \(a_R\) into \(b_R\) is \(1/(6a_R\mu_2)\). The fifth row can equivalently be written with taps \(\kappa\mu_1,\kappa\mu_2,r^2(r-1)\) into the two nonzero original stages and the output stage, and with the origin tap fixed by its row sum, where \(\kappa=r^2(3-2r)\). These coefficients give the required \(r^2/2,r^3/3,r^3/6\) readings on \(c,c^2,Ac\) by the exact original RK3 identities. The decoder \(D_R\) is degree two through the physical observations \(0,1,r\), honest through length two. Those three physical observations themselves are truthful through length three.

## What the true order equations force

Identify \(X=1-Y\) as a reverse clock multiplier and \(L\) as its primitive. The same literal source identity applies:
\[
 \mathcal R_\rho(W)=\sum_i\lambda_i\bigl[\rho(x_i)(LW)_i-(I_{x_i}\rho)W_i\bigr].
\]
It follows by expanding each rooted product and moving its unique error source along the true weighted transpose. There are no double sources through order twelve (each erroneous child has size at least six). Sibling factors are nominal and constant apart from their clock powers. At source size \(m\) the reverse path length is at most \(11-m\); all terms at length at most two cancel by exact scalar quadrature and Fubini. Every reverse context is obtained by root wrapping and leaf addition. Linear combinations of shorter contexts also let one use the clock \(Y=1-X\).

Define \(q_3=Y(Y-1)(Y-r)\). The three pure clock contexts \(Y^3, XY^3, X^2Y^3\) have honest scalar values and old decoder discrepancy polynomials spanning \(q_3\mathbb R[Y]_{\le2}\): all three are differences from interpolation at \(0,1,r\), of respective degrees three, four and five. For a size-six source the two leading clock multiplications are realized by adding one or two leaves at the first host; these skip the potentially interfering unary grade-seven and grade-eight parents. Later sources have length at most two. Hence the effective correction row \(C_h\), for either \(h=h_0,h_1\), must pay the primitive on this space exactly.

We also need the genuine nominal-zero word directions. Take a linear combination \(d\) of reverse length-three words with zero nominal polynomial, and with \(\mu d_{\rm old}\ne0\). Such a combination exists: if the old readout of \(c^3\) is nonzero, use \(A^2c-c^3/6\), since \(A^2c=0\) on the original three rows; otherwise use \(Ac^2-c^3/3\), whose old readout is \(a_R/6\ne0\). Here each primitive and multiplier acts in the original strict reverse seed, with zero-based stage chronology. The scalar states of both \(d\) and \(Ld\) are identically zero, because the three honest old observations vanish and shorter gradients do not reach the scalar probes.

In the **old decoder**, \(Ld\) has values \(0,m,\kappa m\) at \(0,1,r\), with \(m=\mu d_{\rm old}\). The last equality follows directly from the explicit fifth row; the \(d\)-values at the old origin and output are zero. Dividing by \(m\) shows \(D_R Ld\) is a nonzero multiple of
\[
 p_r(Y)=Y\,[\,2r+(1-2r)Y\,],
\]
which is strictly positive in the open interval. The decoder of \(XLd\) is a nonzero multiple of \(Y(Y-1)\), since its three old observations have values \(0,0,(1-r)\kappa m\). Both \(Ld\) and \(XLd\) still have zero scalar values. In using \(Ld\) as a length-four context, the otherwise intervening size-seven parent is tested at \(d\), with zero source contribution. In using \(XLd\) as a length-five context, the first host gains a leaf and skips size seven, and the only possible size-eight parent has the same zero \(d\) context. These conditions therefore independently force the two corresponding quadratic primitive payouts for \(h\).

Precisely, in definitions
\[
 C_{h,j}=\sum_i\lambda_i h(x_i)\Gamma_{ij},\qquad
 \mathcal E_h(f)=\sum_j C_{h,j}f(y_j)-\sum_i\lambda_i h(x_i)I_{y_i}f,
\]
the five polynomials just found span \(Y\mathbb R[Y]_{\le4}\). The two quadratic ones are independent by evaluation at \(Y=1\), and the other three have leading degrees \(3,4,5\). Thus \(\mathcal E_h=0\) on the **entire** five-dimensional space for each \(h\).

## The remaining coupled test and a nonsingular Gram entry

Normalize the sign/scale of the nominal-zero \(d\) so that the old decoder discrepancy for \(Ld\) is \(p_r\). Write \(\delta_i=-I_{y_i}p_r+\sum_j\Gamma_{ij}p_r(y_j)\), the scalar value of \(L^2d\). Both size-six sources and **nonunary** size-seven sources can be tested at \(Ld\) by actual order eleven or twelve. In either case the potential intervening unary source at the lower \(d\) context is zero; any later ancestor has length at most two. Hence \(\sum_i\lambda_i \rho(x_i)\delta_i=0\) for every \(\rho\in U\). Writing \(z_i=2x_i-1\) and \(N(z)=\prod_{i\ {\rm interior}}(z-z_i)\), Lagrange interpolation gives real scalars \(a,b\) such that
\[
 \delta_i=\frac{a+bz_i}{\lambda_i h_0(x_i) N'(z_i)}
 \quad\text{on the six interiors}.
\]

Now use \(L^2d\) as a length-five context for the chosen size-six source. The true size-seven unary source contributes at \(Ld\), and the size-eight source at \(d\) contributes zero. The surviving condition is the *coupled* pair \(\mathcal R_h(L^2d)+\mathcal R_{\rho_{[\tau]}}(Ld)=0\), not two separate zeros. The old decoder discrepancy of \(L^2d\) has degree at most two and vanishes at zero, so \(\mathcal E_h\) kills it. The size-seven discrepancy modulo \(U\) is as above. This gives
\[
 \sum_i\bigl[C_{h,i}+\lambda_i((I_{1/2}h)K_*(x_i)-I_{x_i}h)\bigr]\delta_i=0
 \quad (h=h_0,h_1).
\]

Assume first that neither reverse endpoint transmits to the interiors, and set \(H_h(X)=I_Xh\). Both \(h\)'s are odd about the midpoint and \(H_h\) is even about it and vanishes at both endpoints. Scalar quadrature and Fubini give
\[
 \sum_i\lambda_i h(x_i)I_{y_i}f=\int_0^1 H_h(y)f(y)\,dy
 =\sum_i\lambda_i H_h(x_i)f(y_i)
 \qquad (f\in Y\mathbb R[Y]_{\le4});
\]
all integrated polynomials use degree at most eleven. There is just one null row for evaluation of this five-dimensional space on the six interiors. Consequently
\[
 C_{h,i}=\lambda_i H_h(x_i)+\theta_h\,\frac{1}{y_i N'(z_i)} .
\]
For the latest interior row \(L_*\) in reverse chronology, \(C_{h,L_*}=0\), so \(\theta_h=-\lambda_{L_*}H_h(x_{L_*})y_{L_*}N'(z_{L_*})\). In centered coordinates
\[
 H_{h_0}=(1-z^2)^2/32,\qquad H_{h_1}=(1-z^2)^2(2z^2+1)/96.
\]
The two coefficients \((\theta_h,I_{1/2}h)\) are independent since \(z_{L_*}\ne0\) and all ordinary masses are live. The true coupled tests thus force both \(\sum_i\delta_i/(y_iN'(z_i))=0\) and \(\sum_i\lambda_i K_*(x_i)\delta_i=0\).

Since \(K_*/h_0=-4/z\), the latter equality gives \(a=0\), by \(\sum_i1/N'(z_i)=0\) and \(\sum_i 1/(z_iN'(z_i))=-1/N(0)\). The first now gives
\[
 b\sum_i\frac{1}{\lambda_i y_i(1-z_i^2)N'(z_i)^2}=0 .
\]
This sum is **nonzero even with signed masses**. Let \(V\) be the six-by-six Vandermonde in the \(z_i\) and \(G=V^\top\operatorname{diag}(\lambda_i y_i(1-z_i^2))V\). The displayed sum is \((G^{-1})_{5,5}\) (zero-based), since the top-coefficient row of \(V^{-1}\) is \(1/N'(z_i)\). The leading five-by-five block of \(G\) is a positive definite continuous Gram matrix: all its entries are exact integrals of \(y(1-z^2)z^{j+k}\) over centered uniform measure, with \(j,k\le4\), total degree at most eleven. The omitted endpoint contributions are zero. Its determinant is strictly positive, while \(G\) is nonsingular from the live coefficients and distinct sites. The cofactor formula for the inverse gives the required nonzero entry. Therefore \(b=0\) and all \(\delta_i=0\), contrary to the first interior site, whose defect is \(-I_{y_i}p_r<0\).

## Midpoint and endpoint transmission guards

An endpoint-inclusive eight-node degree-11 rule with distinct nodes and nonzero weights cannot contain the midpoint. Its centered nodal polynomial in that case is divisible by \((z^2-1)z\) and is orthogonal to powers \(0,1,2,3\). Let \(L_7=(z^2-1)z(z^4-10z^2/11+5/33)\), the monic seven-node Lobatto polynomial. Subtract \(zL_7\). The remaining polynomial is \((z^2-1)zP_4(z)\) and satisfies the same four constraints. Separate odd and even parts of \(P_4\). The odd part \(z(a+bz^2)\) is forced zero by positive definiteness for the two even constraints with density \((1-z^2)z^2\); the even part is the one-dimensional null of the same two moment reads, spanned by the displayed quartic in \(L_7\). Therefore the original nodal polynomial is \((z+\gamma)L_7\). Ordinary masses on eight distinct sites are already uniquely fixed by degrees zero through seven. The seven-node rule backed by \(L_7\), with weight zero on the extra site, pays them, contradicting the live-mass assumption.

For the scope permitting endpoint transmissions, maintain the five original signed fusions prescribed by the positive splice: the negative original donor at clock \(y_i\) has all its reverse column entries normalized by its signed mass equal to the scalar column at \(y_i\) normalized by \(\lambda_i\). The following width argument uses no arbitrary unproved alias.

* The nine fixed forward rows are distinct. Each interior scalar row is true through size six since the forward decoder is true through size five and the primal attachment is \(B=(I-TE)D_F\). Therefore none can merge into the earlier rough forward rows at \(1/3,2/3\). Those literal rows fail even incoming degrees two or three (checked in the replay). The old forward midpoint is not a live scalar clock by the preceding argument, and any other different clock cannot be a literal merge. The six interior scalar rows consequently survive.
* In the original reverse decoder, the coefficient of its fifth physical observation is \(Y(Y-1)/(r(r-1))\), which has nonzero primitive at every interior clock. It vanishes at both endpoints, so no prior endpoint probes alter this column at the **first** interior reverse row. The matching negative column is zero there by the prescribed alignment, since the fifth clock is interior. Hence the last positive reverse donor receives a nonzero primal coefficient from the first interior reverse scalar stage. It cannot fold with the forward rows or with its scalar twin (that site is no earlier in reverse chronology and cannot depend on this stage in primal chronology). No other raw donor copy sees that old last reverse column.
* The original positive \(b_R\) row and the positive output row see this already distinct last positive donor in primal chronology, via the nonzero \(\kappa\mu_2\) and \(r^2(r-1)\). The positive \(a_R\) row sees the distinct \(b_R\) row by the nonzero original strict tap, even if \(\mu_1=0\). The positive origin row sees the distinct \(a_R\) row via its nonzero first coefficient. These supports cannot cancel with a negative copy already merged into a scalar row. The only repeats among the positive clocks are with 1 or \(r\), since \(a_R,b_R\) are distinct nonzero and \(r\) is interior. If \(b_R=1\) or \(r\), the direct \(\mu_2\) or \(\kappa\mu_2\) distinguishes it. If \(a_R=1\) or \(r\), use its incoming coefficient from the distinct \(b_R\) row, later in primal chronology than the output and last positive donor and earlier than \(a_R\). Thus all five positive donor rows survive.

After the five prescribed signed fusions, these give \(9+6+5=20\) distinct rows before counting the two scalar endpoints. To have width at most 20, both endpoint scalar rows must fold with earlier forward rows. An endpoint reverse column transmitting a nonzero tap into an interior scalar row would leave a genuine incoming primal coefficient on that interior stage; it cannot equal a forward row. The matched signed copies have no additional taps into the scalar columns. Hence no endpoint may transmit to the interiors at width 20, reducing to the contradiction already proved. This conclusion assumes the precise signed alignments and seed families above; unrelated 20-stage constructions remain open.

## Replay

Run `python3 -B check.py` alongside the 22-stage exact arithmetic packet. The small replay checks the original forward spaces and midpoint derivative, literal rough-clock aliases, the rational primitive constants and the centered Lobatto moments. The Gram step and width argument are exact general proofs, not numerical sign or chart scans.
