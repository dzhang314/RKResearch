# Sharp first-order relative coefficient sensitivity at orders five and six

Let \(H_1\) be the first-order relative sensitivity of the coefficients of the scalar stability polynomial, as defined in the sibling derivative-conditioning theorem. Let \(\delta_{\mathrm{sp}}\) and \(\delta_{\mathrm{full}}\) be its spine and complete factorial-cleared residuals, respectively.

**Theorem.** For a \(p\)-stage explicit tableau, at \(p=5\) and \(p=6\) there is a positive rational constant \(K_p\) such that
\[
                         H_1\delta_{\mathrm{sp}}\ge K_p .
 \tag{1}
\]
This holds over any ordered field. Over the reals both orders attain the sharp rate
\[
 \inf_{H_1\le B}\delta_{\mathrm{sp}}
   =\Theta_p(B^{-1}),\qquad
 \inf_{H_1\le B}\delta_{\mathrm{full}}
   =\Theta_p(B^{-1}).
\]
At order six the optimal sensitivity exponent (growth as the residual tends to zero) is one for \(H_1\), but two for \(H_2\).

More generally, for every \(p\ge6\), a rational two-singleton Hermite near-order family has
\[
        \delta_{\mathrm{full}}=\Theta_p(h),\qquad
        H_1=O_p(h^{-(p-5)}).
 \tag{2}
\]
The exponent \(p-5\) improves the old first-order constructive exponent by one. We do not assert its sharpness beyond \(p=6\).

## 1. Lower bound at order five

Retain the small-residual clock classification and rational constants of the finite absolute-output-path proof. Write \(K\) for its normalized chronology constant, \(R_0\) for its regular endpoint-deviation constant, and \(\eta_0\) for its initial endpoint-gap threshold. In particular
\[
 |c_i(c_j-1)|\le K\delta(1+|c_i|)(1+|c_j|)
 \quad(j-i\ge2), \qquad \delta=\delta_{\mathrm{sp}}.
\]
Its selected short-path term has magnitude at least \(1/(2p!)\), and mask product at most \(G_p\delta^{p-4}\). A length-one path is bounded by \(H_1\) directly from the coefficient of \(z^2\) in an edge derivative.

A consecutive path from \(j\) to \(i\) of length two or three has weighted product \(\kappa G_i(0)F_j(0)\) with the monic normalized polynomial factors of the derivative-conditioning proof. If \(j=1\), then \(F_1(0)=1\), and the last adjacent edge derivative bounds the product by \(L_pH_1\), where \(L_p\) is the coefficient-norm factorization constant. If \(i=p\), then \(G_p(0)=1\), and the first adjacent edge derivative gives the same bound.

For \(p=5\) these observations cover all the selected clock geometries in the absolute-path proof except the string \(00a11\) with a single middle clock \(a\): the all-zero case and the two-special-clock cases have a consecutive path touching either the first or last stage; the boundary one-middle cases do too; the monotone endpoint-only cases use a length-one path. Since \(p-4=1\), each already gives (1).

For the remaining geometry write the actual clocks as \((0,u,a,w,x)\). The endpoint deviations are at most \(\eta_0\), and \(x\) is a regular one-like clock since it is two stages after the middle clock \(a\). Therefore
\[
                    |u(w-x)|\le (3K+R_0)\delta .
 \tag{3}
\]

We use a bivariate polynomial in the output and input abscissae. For a monomial \(X^vY^u\), the available one-\(A\) moment is \(\mathbf b^TC^v A\mathbf c^u\), with ideal value
\[
 \int_0^1\int_0^X X^vY^u\,dY\,dX
       =\frac1{(u+1)(u+v+2)}.
\]
All polynomials of total degree at most three are permitted by the fifth-order spine conditions, with error at most \(\delta\) times their coefficient L1 mass.

Define
\[
 P(X,Y)\coloneqq
 \frac{Y(X-x)\big[(a-u)(X-a)-(w-a)(Y-u)\big]}{(1+|a|)^2}.
 \tag{4}
\]
At every one-edge stage pair \((c_i,c_j)\), \(i>j\), except \((w,u)\), this polynomial is zero. Indeed its first factor kills input stage one, its second factor kills output stage five, and its linear factor kills the two remaining undesired pairs \((a,u),(w,a)\). Thus its actual tableau moment is exactly
\[
     b_4a_{42}\,\frac{u(w-x)(a-u)(w-a)}{(1+|a|)^2}.
 \tag{5}
\]
These identities hold also for repeated abscissae.

The linear factor before normalization is
\((a-u)X+(a-w)Y-a^2+uw\). Replace the endpoint clocks by their labels \(0,1,1\), retaining the actual (possibly unbounded) \(a\), to obtain
\[
 P_0(X,Y)=\frac{Y(X-1)\big[a(X-a)-(1-a)Y\big]}{(1+|a|)^2}.
\]
Its ideal moment is
\[
        \frac{5a^2-5a+2}{120(1+|a|)^2}\ge\frac1{480}.
 \tag{6}
\]
For \(a\ge0\), four times the numerator minus \((1+|a|)^2\) is \(19(a-11/19)^2+12/19>0\); for \(a<0\) it is \(19a^2-18a+7>0\). Thus the bound is valid in every ordered field.

The normalized linear factor of \(P_0\) has coefficient mass at most one. Its change on perturbing the endpoint clocks has mass at most \(4\eta_0\). Multiplying by \(Y(X-x)\), of mass at most 3, and accounting for the change of \(x\), bounds the mass of \(P-P_0\) by \(13\eta_0\), and the mass of \(P\) by 6. Since \(\delta\le\eta_0\), the actual moment differs from (6) by at most \(19\eta_0\le1/960\) with the preceding rational threshold. Therefore the magnitude of (5) is at least \(1/960\).

But \(|(a-u)(w-a)|/(1+|a|)^2\le2\), so (3) and \(H_1\ge|b_4a_{42}|\) give
\[
                    H_1\delta\ge \frac1{1920(3K+R_0)} .
\]
This completes the small-residual fifth-order lower bound. Larger residuals follow from \(H_1\ge1\). The existing sharp fifth-order path family and \(H_1\le W\) attain the matching real upper rate.

## 2. Cancel the highest direct cross coupling at even orders

Use the published exact lifted algebra with an origin block of length \(r\), two singletons, and a final block of length \(r\) at one. Choose the rational clocks
\[
             a=\frac{r^2}{2r^2+r-1},\qquad d=\frac12 .
 \tag{7}
\]
Here \(0<a<1/2\). The zero output weight at \(a\) is allowed, as proved in the half-singleton packet: the necessary nonzero weights are the one at \(d\) and the highest final-block coefficient. Both are nonzero, by the beta integral guards. In particular the exact modified simplifying-condition construction is regular at (7).

In the separated algebra basis we show that the entry of \(\widehat A\) from the highest head coefficient to the constant tail coefficient vanishes. This is the unique entry responsible for the largest direct head-to-tail pole after splitting the nodes.

Define the quadratic polynomial
\[
 \begin{aligned}
 L(X,Y)\coloneqq{}&
   ad(X-a)(X-d)-d(1-a)XY+(1-a)(1-d)Y^2\\
   &+(1-a)(d^2-a+ad)Y .
 \end{aligned}
\]
It vanishes at the five pairs \((a,0),(d,0),(d,a),(1,a),(1,d)\), and
\(L(1,0)=ad(1-a)(1-d)\ne0\).

Test the polynomial
\[
 (X-1)^{r-1}Y^{r-1} L(X,Y)
 \tag{8}
\]
against the mixed elementary weights with one \(A\). Its degree is \(2r=p-2\), so its moment is prescribed by exact order \(p\) in the lifted algebra. On the head, multiplication by \(c^{r-1}\) leaves only the highest coefficient of the input, and any further power of the head clock kills it. On the tail, multiplication by \((c-1)^{r-1}\) leaves only the constant coordinate of the output seen through the highest tail weight; further powers of its clock act as one. Strict lower triangularity excludes head-internal or tail-internal pairs with these restrictions. All remaining singleton pairs are killed by \(L\). Hence the actual moment of (8) is exactly
\[
 \widehat b_{\mathrm{tail},r-1}\,
 \widehat A_{\mathrm{tail},0;\,\mathrm{head},r-1}\,L(1,0).
 \tag{9}
\]

Its ideal value is the same triangular integral as in Section 1. Normalize by the nonzero integral of \((X-1)^{r-1}Y^{r-1}\) over \(0\le Y\le X\le1\). Under the resulting positive probability density in absolute value, \(X\) has beta parameters \(r+1,r\), and conditionally \(Y/X\) has beta parameters \(r,1\). Thus
\[
 \begin{aligned}
 E[X]&=(r+1)/(2r+1),& E[Y]&=r/(2r+1),\\
 E[X^2]&=(r+1)(r+2)/[(2r+1)(2r+2)],\\
 E[XY]&=r(r+2)/[(2r+1)(2r+2)],\\
 E[Y^2]&=r(r+1)/[(2r+1)(2r+2)].
 \end{aligned}
\]
Substitution into \(L\), with \(d=1/2\), yields
\[
      E[L(X,Y)]
        =\frac{(a-1)(2ar^2+ar-a-r^2)}
                {4(r+1)(2r+1)} .
\]
The choice (7) makes this zero. Since both other factors in (9) are nonzero, the highest direct cross entry is identically zero.

Split the two endpoint groups uniformly at scale \(h>0\), as in the published even balanced construction, retaining the singletons (7). Its ordinary tableau is \(A=T\widehat A T^{-1}\), \(\mathbf b^T=\widehat{\mathbf b}^T T^{-1}\). Each endpoint evaluation block factors as \(T=L_0\operatorname{diag}(1,h,\ldots,h^{r-1})\), with \(L_0,L_0^{-1}\) uniformly bounded.

The physical forward internal polynomials are uniformly bounded in coefficient norm: they are \(T\) times the fixed lifted forward polynomials. The backward polynomials have poles at most \(r-1\) on endpoint columns, and are bounded on singleton columns. Intra-block tableau entries are bounded by strict lower triangularity, head-to-singleton entries have pole at most \(r-1\), and singleton-source entries are bounded. The head-to-tail block now has pole at most \(r-2\): the only transformed entry with degree difference \(v-u=r-1\) was eliminated in (9). The first-order relative edge derivative \(z^2a_{ij}Q_i P_j\) therefore has pole at most \(2r-3\), as do the relative weight derivatives. This proves the \(H_1\) estimate in (2).

The usual transported-algebra residual is \(O(h)\), and the tall chronology identity comparing \(d=1/2\) to its second successor \(1+h\) gives \(\Omega(h)\). Thus \(\delta_{\mathrm{full}}=\Theta(h)\).

At \(r=2,p=6\), the universal \(H_1^2\delta_{\mathrm{sp}}^2\ge K'\) lower from the derivative-conditioning theorem implies (1) with a positive rational smaller constant; the construction (7) has \(a=4/9\) and \(H_1=O(h^{-1})\). This proves the sharp sixth-order result.

### Extension to odd orders and unequal endpoint blocks

The cancellation extends to an origin block of length \(r\) and final block of length \(s\), with \(p=r+s+2\) and \(2\le s\le r\). The published two-singleton construction applies because its combined final block has length \(s+1\le r+1\). Choose
\[
           d=\frac{r+1}{p},
           \qquad a=\frac{rs(r+1)}{rs(p+1)-1}.
 \tag{10}
\]
Here \(0<a<d<1\). The weighted mean \(d\) gives zero output weight at \(a\), and the weight at \(d\) is nonzero. The highest tail coefficient has a nonzero beta integral: under the density proportional to \(t^r(1-t)^{s-1}\),
\[
 E[(t-a)(t-d)]=\frac{(r+1)(1-a)}{(p-1)p}>0.
\]
All required linear-solve guards hold, just as in the even construction.

Use the same quadratic \(L\), but test it with endpoint factors \((X-1)^{s-1}Y^{r-1}\). The support isolates precisely the highest head-to-constant-tail entry. The normalized beta parameters for \(X\) are now \(r+1,s\), and \(Y/X\) has parameters \(r,1\). Direct substitution into \(L\), with \(d=(r+1)/p\), gives
\[
 E[L]=
 \frac{(a-1)\big(a[rs(p+1)-1]-rs(r+1)\big)}{(p-1)p^2}=0 .
\]
Thus the highest direct cross entry again vanishes exactly. Uniform endpoint splitting at scale \(h\) gives inverse head/tail poles \(r-1,s-1\). The direct cross block pole is at most \(r-2\) and its backward factor costs at most \(s-1\). All other first derivatives cost at most \(\max(r-1,s-1)\). Consequently the first-derivative pole is at most
\[
               \max(r-1,s-1,r+s-3)=p-5 ,
\]
since \(r,s\ge2\). The second tail successor of \(d\) still forces \(\delta_{\mathrm{full}}=\Omega(h)\), while the construction gives \(O(h)\). Taking \(r=\lceil(p-2)/2\rceil,\ s=\lfloor(p-2)/2\rfloor\) proves (2) for every \(p\ge6\), including odd orders. This particular uniform-split odd construction is not claimed optimal for the other coefficient-cap objectives.

## 3. Why the two derivative orders can differ

Even a fixed scalar stability polynomial need not control the mixed derivatives by the first derivatives. For any prescribed
\(R(z)=1+r_1z+r_2z^2+r_3z^3+r_4z^4+\kappa z^5\), \(\kappa\ne0\), use a five-stage tableau with nonzero lower entries
\[
 a_{21}=h,\quad a_{31}=r_4-\kappa/h,\quad a_{32}=\kappa/h,
 \quad a_{43}=a_{53}=1,\quad a_{54}=h ,
\]
and weights
\[
 b_5=1/h,\quad b_4=-1/h,\quad
 b_3=(r_3-1)/\kappa,\quad b_2=(r_2-r_4b_3-1)/h,\quad
 b_1=r_1-b_2-b_3.
\]
The forward polynomials satisfy \(P_3=1+r_4z+\kappa z^2,\ P_4=1+zP_3,\ P_5=P_4+hzP_4\); hence the output polynomial is exactly the prescribed \(R\). The backward polynomial at stage three is \(b_3+z^2\), bounded, while those at stages four and five are \(-1/h+z\) and \(1/h\). Every first relative derivative is \(O(h^{-1})\) and the weight at stage five gives a matching lower bound. But the mixed derivative for edges \(2\to3,3\to4\) contains the coefficient \(b_4a_{43}a_{32}=-\kappa/h^2\). The absolute path sum is also \(O(h^{-2})\). Thus \(H_1=\Theta(h^{-1})\) and \(H_2=\Theta(h^{-2})\) despite fixed \(R\), even if it is the truncated exponential. This is not an assertion of nonlinear near-order accuracy for this counterexample.

## Verification

The exact replay checks the fifth-order bivariate isolation and positive ideal integral, the two-middle quadratic mask, symbolic beta integral, cancellation (9)–(10) and weight guards for every order 6 through 20, and the fixed-polynomial counterexample. It also evaluates the ordinary sixth-order near-order family with all tree conditions at several rational scales, using exact first derivative coefficients. These checks supplement the all-order written proof; no Lean or empirical roundoff claim.

Independent review: the benchmark research lane audited the fifth-order finite bivariate isolation (including unbounded middle clocks), the even and unequal-block cross cancellation and beta guards, derivative pole counts, sharp fifth/sixth-order envelopes, and the fixed-polynomial counterexample. No gap identified.
