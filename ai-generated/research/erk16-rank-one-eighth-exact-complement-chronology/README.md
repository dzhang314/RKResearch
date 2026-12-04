# The generic rank-one eighth defect has at most five nonzero live offseed clocks

Consider the original real strictly explicit width-26 order-sixteen chart. Use rooted grade size minus one, full and pure flags \(E_j,F_j\), and the original nonzero quadratic weight row \(\mathbf d\). Assume \(f_6,f_7,f_8=7,8,10\), \(P=E_8^\perp\) is supported on the physical seed sites \(\{i:d_i\ne0\}\), \(\dim(P+CP)=8\), and \(\mathbf d\) has at least nine distinct numerical labels. The last physical stage is a live offseed stage at clock \(1\). In the [generic rank-one kernel case](../erk16-seed-only-rank-one-lobatto-kernel-hull/README.md), let \(x_1,\ldots,x_l\) be all physical nonzero-clock individually live offseed stages. The generic case means that their clocks are distinct, there are at least two of them, and the normalized defect coefficients \(z_i\) are all nonzero and give independent affine spectral pairs. Then \(l\le5\); if the actual generic kernel hull has degree seven, \(l\le4\). Every individually silent offseed axis other than the literal origin already lies in \(F_6\); in particular no such axis supplies any \(A\)-coefficient into a living offseed stage. These are scoped exclusions and leave the fixed-grid rank-one branch separate.

## 1. The kernel hull is an exact quadrature quotient, including any repeated complementary roots

Let \(p_j\) be the monic orthogonal polynomials for \(\int_0^1 Xuv\,dX\), \(h_7=\int_0^1 Xp_7^2\,dX\), and let \(\mathcal K_7\) be their reproducing kernel through degree seven. The genuine rank-one relation and affine pairs give
\[
 \operatorname{diag}(1/(b_i x_i))-[\mathcal K_7(x_i,x_j)]
       = \sigma\mathbf z\mathbf z^\mathsf T,\quad
 (p_8(x_i),p_7(x_i))=z_i(A_0(x_i),B_0(x_i)),
\]
where \(A_0=a+bX,\ B_0=c+dX\) are independent and \(ad-bc=\sigma h_7\). The latter sign follows by comparing off-diagonal entries in the Christoffel–Darboux identity. Set \(G=B_0p_8-A_0p_7\). It is nonzero, rooted at \(1\), orthogonal through degree five for weight \(X\), and of degree \(g\le9\). As \(G/(X-1)\) is orthogonal through degree five for the positive weight \(X(1-X)\), its degree is at least six, so \(7\le g\le9\).

Every actual root \(x_i\) of \(G\) is simple. Indeed the diagonal Christoffel–Darboux formula and the diagonal displacement equation give
\[
                 \frac{1}{b_i x_i}
                    =\mathcal K_7(x_i,x_i)+\sigma z_i^2
                    =\frac{z_iG'(x_i)}{h_7}.
\tag{1}
\]
Here \(d p_8(x_i)-b p_7(x_i)=(ad-bc)z_i\), which accounts for the derivative of the linear coefficients in \(G'\).

To identify the functional on the quotient by \(G\), define the polynomial
\[
                 s_j(r)=\int_0^1 X\,\frac{p_j(X)-p_j(r)}{X-r}\,dX .
\]
For the monic three-term recurrence with positive \(\beta_j=h_j/h_{j-1}\), the \(s_j\) satisfy the same recurrence for \(j\ge1\): the extra term \(\int Xp_j=0\) drops out. With \(s_0=0\) and \(s_1=h_0\), the recurrence gives \(p_7s_8-p_8s_7=h_7\) by induction. At **any** complex root \(r\) of \(G\), the pair \((p_8(r),p_7(r))\) is a nonzero multiple \(z(r)(A_0(r),B_0(r))\): consecutive \(p_j\) are coprime, and \(A_0,B_0\) have no common value zero. Thus
\[
           \int_0^1 X\,\frac{G(X)}{X-r}\,dX
                   = B_0(r)s_8(r)-A_0(r)s_7(r)=h_7/z(r)\ne0 .
\tag{2}
\]
The linear-coefficient derivative terms integrate to zero since \(\int Xp_7=\int Xp_8=0\). At a live simple root, (1) says its actual quotient weight is exactly \(b_i x_i\).

Put \(H_*=\prod_{i=1}^l(X-x_i)\), \(M=G/H_*\), suppressing an irrelevant nonzero normalization to make \(M\) monic when desired. The two factors are coprime, because all actual roots are simple. For any polynomial \(f\) of degree at most \(g+5\) divisible by \(M\),
\[
                         \int_0^1 X f(X)\,dX
                               =\sum_{i=1}^l b_i x_i f(x_i).
\tag{3}
\]
Divide by \(G\); the integral of the quotient times \(G\) is zero by its six orthogonal moments. The remainder is zero modulo \(M\), and the polynomials \(G/((X-x_i)G'(x_i))\) give the interpolation on these simple live factors, vanishing modulo the whole \(M\). This proves (3) even when \(M\) has repeated, complex, or zero roots. It does not assert that all quotient roots of \(G\) are distinct.

The same calculation yields a useful converse. Suppose an actual uniform \(F_6\) seed trace is a polynomial \(U\) of degree at most six, and that \(b_iU(c_i)\) on seed fits a row whose weighted scalar moments yield
\[
                 \sum_{\rm seed} b_i c_i U(c_i)H_*(c_i)S(c_i)=0
                          \quad(\deg S\le \deg M-1).
\tag{4}
\]
Then \(M\) divides \(U\). Ordinary scalar integration is exact in (4) (degree at most \(g+\deg U\le15\)); the offseed product is zero by \(XH_*\), including an actual live zero origin if present. The polynomials \(H_*US\) have degree at most \(g+\deg U-1\), so their weighted integrals depend only on their remainders modulo \(G\). If a root \(r\) of \(M\) occurs to smaller multiplicity in \(U\), the principal ideal criterion gives a polynomial \(S\) with \(H_*US\equiv G/(X-r)\pmod G\): the right side is divisible by \(\gcd(H_*U,G)\). Reducing \(S\) by \(M\) keeps this congruence. Equation (2) contradicts (4). Complex test coefficients are allowed here by linearity. In particular, in the three high-label rank-eight forms, (4) is paid for every such \(U\): its marked lift \(XU\in F_7\) gives a fit in \(P\), so the base signed partner has degree at most five in the polynomial/divided forms or four in the localized form (compare across the high numerical labels, with the local term separate). The signed moment degrees in (4) are at most fourteen or thirteen, respectively, since \(g\le9\); the localized row has zero pooled mass on its one clock. This last application uses the high-label rank-eight classification, not just the nine-label lower hypothesis of the chronology theorem.

## 2. An adequate, actual scalar subspace on the living offseed coordinates

All \(F_7\) columns vanish on physically living offseed rows, since \(\mathbf b\odot F_7\subset P\) by the rooted grade budget. The rank-nine true marked space \(P+CP+C^2P\) annihilates \(E_6\) and is seed-supported. Its rank is at most nine by the one-increment step at \(P+CP\), and cannot be eight: that would make \(P+CP\) invariant and it would contain all the clock marks of \(\mathbf d\), of rank at least nine. Consequently the restriction of \(E_6^\perp\), of rank \(26-7-7=12\), to any offseed coordinates has rank at most three.

Work on the physical coordinate subspace supported on the \(l\) nonzero live offseed stages. For \(\mathbf v\) in this subspace and in \(E_6\), graded separation gives \(\mathbf v=\mathbf u+Q(\mathbf c)\), \(\mathbf u\in F_6,\deg Q\le6,Q(0)=0\). The zero anchor follows by evaluating at the literal zero origin. Pairing with \(\mathbf b\odot p_j(\mathbf c)\) for \(j=6,7,8,9\) gives zero: the pure pairing vanishes through scalar degree nine, and \(\int p_j Q=0\) by weight-\(X\) orthogonality of \(p_j\). For \(l\ge3\) these four tests have rank exactly three. In fact division by nonzero \(b_i z_i\) makes the columns \(p_7(x_i)/z_i,p_8(x_i)/z_i\) span the affine powers. The neighboring recurrences make \(p_6(x_i)/z_i,p_9(x_i)/z_i\) quadratic, at least one with nonzero quadratic coefficient since \(A_0,B_0\) do not both have zero slope. The three evaluation powers are independent on at least three distinct sites. The codimension bound therefore shows that these tests **characterize** membership in \(E_6\) on the stated physical subspace.

Let \(S\) have degree at most \(l-4\) and set \(Q=X M S\). Its degree is at most \(g-3\le6\). Use the physical vector \(\mathbf v\) which is \(Q(x_i)\) on just the \(l\) chosen living offseed rows and zero everywhere else. It passes the four \(E_6\) tests: each is the value of the weighted moment in (3) with \(f=p_j M S\), of degree at most \(j+g-4\le g+5\); its integral vanishes by \(\deg MS\le g-4\le5\). Thus \(\mathbf v\) lies in \(E_6\). Its actual scalar part is exactly \(Q\), by another use of (3) on moments through degree five and positivity of the anchored weight-\(X\) Gram. Indeed the actual \(F_6\) part has zero ordinary pairing against these moments. This construction does not assign any hypothetical values to silent coordinates or to the literal origin.

By the genuine unary advance and forward scalar primitive law, on all individually living offseed rows
\[
                             (A\mathbf v)_i=\int_0^{c_i} Q(X)\,dX .
\tag{5}
\]
Both \(A\mathbf u\) and the discrepancy of the degree-at-most-six input \(Q\) are in \(F_7\) and vanish there. Hence at the first physical stage \(a\) among the \(l\) prepared nonzero living sites all the moments \(\int_0^a X M S\) vanish. At the second such site \(b\), they also vanish for \(S\) divisible by \(X-a\). These are actual strict lower-triangular evaluations, valid for either sign of \(a,b\); zero-clock living sites and all other sites have \(\mathbf v_i=0\). The physical unit endpoint is last and the two early clocks are distinct when used.

## 3. Stage counts and the two exact small checks

If \(\deg M=g-l\le l-4\), take \(S=M\) in the first-stage test. The oriented integral \(\int_0^a X M(X)^2\,dX\) is strictly positive, even for \(a<0\), because \(a\ne0\). This excludes \(l\ge7\) at \(g=9\), and \(l\ge6\) at \(g=7,8\).

At \(g=9,l=6\), \(M\) is cubic. Its three first-stage moments force its monic normalization to be \(a^3p_3(X/a)\), where
\[
                   p_3(Y)=Y^3-\tfrac{12}{7}Y^2+\tfrac67Y-\tfrac4{35}.
\]
This follows by substituting \(X=aY\), including when \(a<0\). At the second stage, the tests \(S=(X-a)\{1,X\}\) have the two normalized primitives
\[
 \frac{Y^2(Y-1)^2(5Y-2)(7Y-6)}{210},\qquad
 \frac{Y^3(Y-1)^2(30Y^2-35Y+8)}{210},
\]
evaluated at \(Y=b/a\). The two reduced factors have no common root (substitute \(2/5,6/7\) into the second). Since \(b/a\notin\{0,1\}\), this is impossible.

At \(g=7,l=5\), \(G\) is the fixed grade-seven right Radau polynomial for weight \(X\): \(G/(X-1)\) is the unique monic degree-six polynomial orthogonal through degree five for weight \(X(1-X)\), independently of the affine coefficients. Its six roots are real, internal and simple. The first physical clock \(a\) is one of those internal roots, and the monic quadratic \(M\) uses two different internal roots other than \(a\) (the unit belongs to \(H_*\)). The attached small exact replay checks all \(6\binom52=60\) possibilities, already finding \(\int_0^a XM\ne0\) in every case, modulo the split prime 131. The six internal roots are distinct from the endpoints in that residue field; all denominators are invertible, and reducing the entire splitting field at a place above 131 makes any genuine labeling one of the checked labelings. This excludes \(l=5\) at \(g=7\).

## 4. Every non-origin silent offseed coordinate is already in \(F_6\)

Restrict \(E_7^\perp\), of rank ten, to all offseed axes other than the literal origin. Its restriction has rank at most two, since it contains the rank-eight seed-supported \(P+CP\). On that physical subspace, the actual \(E_7\) membership tests obtained by pairing with \(\mathbf b\odot p_7(\mathbf c),\mathbf b\odot p_8(\mathbf c)\) both vanish: the polynomial part is anchored of degree at most seven, and the pure pairing is paid through degree eight. The evaluations on two distinct generic live nonzero clocks are independent by the affine formula. Thus these two tests characterize \(E_7\) in this subspace. Every non-origin silent offseed axis passes. Its anchored scalar part is zero by its zero ordinary weight and the weight-\(X\) Gram, so the axis itself lies in \(F_7\).

The genuine one-increase clock step is \(F_7=F_6+CF_6\). The next mark is not invariant (a rank-eight invariant \(F_7\) would pay gain four into rank-ten \(F_8\)). A coordinate axis in \(F_7\setminus F_6\) would span the added line modulo \(F_6\), and as a \(C\)-eigenvector would make \(F_7=F_6+\mathbb R\mathbf e_i\) invariant since \(C F_6\subset F_7\). This is impossible, so every stated silent axis lies in \(F_6\). Its actual \(A\)-advance belongs to \(F_7\), yielding the no-tap assertion.

The cubic formulas and fixed-grid check are exact arithmetic, not an independent Lean formalization. No complete width-26 exclusion follows.