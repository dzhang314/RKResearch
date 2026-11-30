# Seven real old stages cannot be pure-child flat through seven at distinct nonzero clocks

Let A be strict on seven real rows, let c be its row sums, and let b have ordinary order six. Assume the six nonorigin abscissae are distinct and nonzero. Then it is impossible that **every original size-seven shape with root children of sizes at most four has the same normalized b read as its six-leaf bush**. In the subcase \(b_2=0\), only the active nonorigin sites need be distinct and nonzero; the rough second clock must be nonzero, but it may coincide with another clock. This is an exclusion for an old-bank ingredient in the real ERK12 construction, not a general new ERK12 stage bound.

Our normalization is \(U_\tau=|\tau|A\Phi_\tau\), where \(\Phi\) is the product of the child U vectors. Ordinary order means \(b\Phi_\tau=1/|\tau|\). Write C for componentwise multiplication by c. The pure-child flat hypothesis permits subtracting any two such original size-seven shapes at the root. The physical clock at the origin is zero and all nontrivial U vectors vanish there.

## First moment reductions and the live second row

Set \(\delta=U_2-C^2\). The real normalized stage-two value is \(\delta_2=-c_2^2\). One or two size-two children and the remaining leaves give
\[
 bC^j\delta=0\ (0\le j\le4),\qquad bC^j\delta^2=0\ (0\le j\le2)
\]
from ordinary order six and the size-seven flat hypothesis. On at most five distinct active sites the first five moments force all \(b_i\delta_i=0\). Otherwise the six nonorigin entries are a nonzero barycentric vector. The next three equations remove the top three coefficients of the degree-at-most-five interpolant G of \(\delta\) at those six sites, so \(\deg G\le2\). For j=1,2,3, ordinary B(6) turns the first moment equations into \(\int_0^1 X^jG=0\), as the origin contribution is killed by X. Hence \(\int_0^1 XG^2=0\), inconsistent with \(\delta_2\ne0\) on this live support. Thus \(b_2=0\) and the actual size-two states on every live site are pure. This step permits either sign of each weight.

The argument for dead \(b_2\) directly starts with at most five live nonorigin sites, so it does not require the rough clock to be distinct. Ordinary B(6) forces at least three distinct live nonorigin sites: with at most two, the nonnegative polynomial \(X\prod_{a}(X-a)^2\) has degree at most five, has zero discrete read, and has positive ordinary integral. There are therefore exactly five, four, or three live nonorigin sites to consider.

## Five late live sites: an unconditional 1/900 discrepancy

Here \(b_3,\ldots,b_7\) are all nonzero, with distinct nonzero clocks. Set \(\mu=c_2\ne0\). The actual size-three chain defect \(D=U_{\mathrm{chain}_3}-C^3\) has four zero signed moments \(b C^j D\), \(0\le j\le3\), and nonzero value \(-c_3^3\) at stage 3. Hence bD is barycentric on the five live nonorigin sites. The actual flat square of two size-three children gives \(bD^2=0\), so the degree-four interpolant G of D on those five sites drops to degree at most three. If \(G(0)=0\), three ordinary moment zeros \(bC^jD=0\) for j=0,1,2 give \(\int X(G/X)^2=0\), impossible. The pure powers through degree four, the actual dead second axis \(U_2-C^2\), and \(D-G(C)\) now span all seven columns in genuine V5: the last direction differs from a pure polynomial only at origin and the dead second stage, with genuine origin component. Thus the original unary and leaf-added order-six identities force the **literal** equality \(bA=p=b(1-C)\). For live \(b_7\), strictness gives \(c_7=1\).

Put \(x=c_3,y=c_4,z=c_5,t=c_6\), and let \(r=\mu A_{\bullet2}\) be the actual received rough column. The difference of the actual size-three chain and bush states is \(-3\mu r\); hence \(b C^j r=0\) through j=3. Both those defect rows and r must give the same barycentric response up to scale, so D equals \(-2x r\) on live sites (use \(r_3=x^2/2\)). Ordinary stage U2 and actual chain U3 at the next row therefore give
\[
 r_4=\frac{y^2(3x/2-y)}x.
\]
Moreover \(u=pA\) has \(u(r)=0\) by the original two-unary size-six contrasts; \(v=pCA\) has \(v(r)=0\) by the two ordinary and flat original parents of the size-four response with one or two leaves. Because p is zero in the last row and \(c_6=t\), \(v-tu\) is supported on columns 1 through 4. Its rough second-column entry vanishes by \(bC^j r=0\). Ignoring the origin, its only possible columns are at x and y, with moments
\[
 (v-tu)C=1/40-t/24,\qquad (v-tu)C^2=1/90-t/60.
\]
These follow from actual C2 at live rows and ordinary size-three bush parents at weights \(b,bC,bC^2\). Taking its zero r read with the two displayed physical values gives
\[
 xy(1/40-t/24)=(y-x/2)(1/90-t/60).
\]

For clarity, no published family restriction is assumed on c4. It follows directly from three original order-six identities. Define
\[
 R_{70}=1/120-(x+y)/60+xy/24,\quad
 R_{71}=-1/90+x/40+t/60-xt/24,\quad
 R_{72}=1/360-x/120.
\]
They are respectively the reads of \(pA[C(C-x)(C-y)]\), \(p(t-C)A[C(C-x)]\), and \(pA^2[C(C-x)]\), by adding one/two unary parents or the indicated leaves to pure bushes. Chronology, \(p r=pCr=pAr=0\), and the explicit zero factors at x and y reduce them respectively to
\[
 p_6 a_{65}z(z-x)(z-y),\quad p_5(t-z)a_{54}y(y-x),\quad p_6a_{65}a_{54}y(y-x).
\]
Their product identity, without dividing by any of the three roots, gives
\[
 R_{70}R_{71}+R_{72}\int_0^1 X(1-X)(X-x)(X-y)(X-t)\,dX=0
\]
by degree-five exactness and the z read. Exact expansion gives \((1-t)[2y-(1+10y)x+15yx^2]/43200=0\). Since t differs from one, \(y=x/(15x^2-10x+2)\); that denominator is strictly positive over the reals.

Let \(P_4=(X-x)(X-y)(X-z)(X-t)\). The three p moments of r force \(p_i r_i=\chi/P_4'(c_i)\) on stages 3 through 6. For these sites let \(T_i=\int_0^1 X(1-X)P_4(X)/(X-c_i)\,dX\), exactly \(p_i c_i P_4'(c_i)\). The stage-four relation on r then gives \(x^2 T_x=y(3x-2y)T_y\). Combining it with the other displayed moment relation alongside the forced y yields
\[
 t=\frac{30x-11}{15(3x-1)},\qquad z=\frac{2-3x}{3(15x^2-10x+2)}.
\]
The exceptional x=1/3 contradicts the t equation directly; the only cancelled factors otherwise are x and \(15x^2-10x+1\), allowed since x is nonzero and x,y are distinct. The coefficient of z is strictly positive.

Finally, degree-five exactness computes the ordinary bush moment \(q_6=bC^6=1/7+\int_0^1 X(1-X)P_4(X)\,dX\). The quantity \(v(C^3)\) is \((x+y)/90-xy/40+tR_{70}\) because its remaining z cardinal moment reads only row 6 and hence is t times the corresponding u moment. Thus the **actual** size-seven root with one size-four bush and two leaves reads \(4 b C^2 A C^3=4(1/24-v(C^3))\). Substitution of the forced y,z,t makes the bush minus this true read exactly \(1/900\ne0\). This is the claimed contradiction, not a generic approximation or a fitted residual.

## Four late live sites

Four actual moments through j=3 force all genuine order-three stage states pure at every live site. In particular stage 3 cannot be live, as its original size-three chain state is zero before the clock subtraction (its preceding U2 states are zero). Hence the four live sites are precisely stages 4 through 7. Three actual moments force each size-four defect to be a constant times a common nonzero profile K on those sites. Nonzero follows from the size-four chain at the first live stage.

The difference of the two original size-three chain/bush states, on the old rows, is supported at stage 3 only: it is nonzero because truthful size-three chain at stage 4 forces \(a_{32}\ne0\). Applying A to this difference through the two size-four unary parents proves that the actual third receiving column is proportional to K on the live sites. Likewise \(C(U_2-C^2)\) is supported on the two old dead rows with live second entry \(-\mu^3\); applying A through the genuine size-four root containing a size-two child and a leaf makes the second receiving column proportional to K too.

Write x and y for the first two live clocks (stages 4 and 5). With both old columns proportional to K, actual U2 and U3 truth at x,y give \(K(y)/K(x)=y^2(3x-2y)/x^3\), by eliminating the single extra tap from y to x. The actual size-four bush defects are also proportional to K; eliminating that same tap using U2 gives \(x^4 K(y)/K(x)=y^2(2x^2-y^2)\). Combining the two forces \((x-y)^2=0\), excluded by the genuine distinct clocks.

## Three late live sites, and the truthful B4 collision

The four grade-three moment and three grade-four moment equations force both U3 and U4 truthful on all three live sites. The earliest nonzero size-three and size-four chain states have chronological indices 4 and 5 if one demands true nonzero clock and all derivatives through those sizes; respectively at stages 3 and 4 the chains themselves are zero. Thus \(b_3=b_4=0\) and stages 5,6,7 are the three live sites, truthful through four.

Let the truthful fifth row have clock x. Its own row on the first four physical stages is a scaled genuine four-stage B4 read. The size-four chain condition has a single chronological path and forces its old first and second nonorigin transfer entries and its last weight nonzero. The original same-grade contrasts \(U_2-C^2\) and \(U_{\mathrm{chain}_3}-U_{\mathrm{bush}_3}\) on the first four stages are independent: one has nonzero second entry, the other first appears nontrivially in the third position. Both are zero at the origin and killed by the truthful fifth read, so they span the two-dimensional origin-zero old kernel. Take \(P=X^2(X-x)^2\). Its derivative has zero origin and zero old B4 read by degree-three quadrature and \(P(x)=0\). Subtract a true same-grade contrast combination to make the corresponding profile zero on the first four stages while preserving nominal primitive P. At the truthful fifth its value is \(P'(x)=0\) as well. Therefore any truthful sixth row with clock y must have \(P(y)=0\), forcing y to be zero or x. Both are excluded for the new live site.

Together the possibilities for distinct nonzero live sites are exhausted. A replacement old bank in the endpoint-corrected width-twenty search must change the live scalar geometry (or another structural premise), not simply adjust distinct old nodes or signed weights. No general claim is made for repeated live sites.

~~~sh
SYMPY_GROUND_TYPES=flint python3 -B check.py
sha256sum -c MANIFEST.sha256
~~~
