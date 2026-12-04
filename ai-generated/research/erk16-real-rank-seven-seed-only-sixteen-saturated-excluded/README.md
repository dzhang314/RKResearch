# The saturated seventh trace is impossible at sixteen seed sites

Take an original real strictly explicit order-16 tableau of width 26, \(f_8=10\), zero first reflected seed, and actual \(\dim L_6=7\). Assume \(P=E_8^\perp\) is entirely supported on the sixteen nonzero quadratic seed sites and that they have at least fifteen numerical clocks. Let \(h\) count individually living offseed sites and \(t\) be the rank of the actual pure seventh seed trace. Then
\[
                                      t\le h-2 .
\]
In particular \(h\ge5\). If \(f_7=8\), then \(t=h-2\), all original silent offseed coordinate axes lie in \(F_7\), and the literal origin is not silent offseed. The nonsaturated chart, and the unrestricted width, remain open.

## 1. At equality the true trace is a single polynomial ideal segment

Use rooted grade equal to size minus one. The [sixteen-site census](../erk16-real-rank-seven-seed-only-sixteen-seventeen-census/README.md) gives actual seed restriction \(E_7|_{\rm seeds}\) equal to ordinary degree-at-most-seven evaluation, with a nonzero \(F_5\) seed trace of degree at most five. In particular its two true clock marks give \(t\ge3\). All \(F_7\) values at individually living offseed sites vanish, by \(\mathbf b\odot F_7\subset P\).

Write \(\mathcal U\) for the ordinary polynomial space of actual \(F_7\) seed traces; evaluation is injective on the actual seed labels. The [paid scalar comparison](../erk16-real-rank-seven-seed-only-eighteen-three-live-excluded/README.md#2-an-upper-bound-from-the-actual-endpoint-gram) gives, for every \(u\in\mathcal U,\ \deg R\le8\),
\[
                       \int_0^1 uR=\sum_{\text{living offseed }i} b_i u(c_i)R(c_i).
\tag{1}
\]
Indeed the actual ordinary weighted fit of \(u\) belongs to \(P\). In the polynomial/divided band its signed factor has degree at most six with moments through fourteen; in the localized band the signed factor has degree at most five with moments through thirteen, and the remaining single-clock row has zero total. Set \(R=(1-X)u\) for the positive endpoint Gram. Its available positive evaluations exclude the literal living terminal at one, giving \(t\le h-1\). At \(t=h-1\) all \(h\) living clocks are distinct and the \(h-1\) nonunit endpoint coefficients are all positive.

Assume equality. Equation (1), with the degree-eight shifted Legendre test and the reproducing kernel of degree at most seven, puts the weighted evaluations on the exact hyperplane orthogonal to \((\ell_8(c_i))_i\). The symmetric kernel matrix argument of the [four-clock proof](../erk16-real-rank-seven-seed-only-eighteen-closed/README.md#1-a-three-dimensional-scalar-moment-space) applies on these \(h\) sites: fixed terminal one forces \(\ell_8(c_i)\ne0\), and \(\ell_7(c_i)/\ell_8(c_i)\) lies on a common affine line \(L(X)\). In particular \(L(1)=1\). The nonzero polynomial \(L\ell_8-\ell_7\) is divisible by the live hull \(H\), and also is \((X-1)G\) up to a nonzero constant, with \(G\) monic of degree seven or eight and orthogonal through degree six for \(1-X\). This follows from the shifted Legendre orthogonality and the affine degree of \(L\). Hence \(G=K_7\) or \(K_8+\eta K_7\), with \(K_j\) monic orthogonal for \(1-X\). If the actual origin is onseed, its anchored polynomial values force the line \(2X-1\) by the kernel evaluation at zero; if it is living offseed, the two actual endpoints force the same line. When the line is \(2X-1\), \(H\) is a subset of the fixed nine-point Lobatto grid.

Put \(J=(X-1)G/H\), a monic polynomial of degree at most \(9-h\). Then
\[
                               \mathcal U=J\mathbb R[X]_{\le h-2}.
\tag{2}
\]
For a direct proof independent of possible repeated auxiliary roots, equation (1) gives \(\mathcal U\subseteq (H\mathbb R[X]_{\le8-h})^\perp\) inside \(\mathbb R[X]_{\le7}\), with respect to ordinary integration of products. The indicated constraints have rank \(9-h\): the only possible nonzero vector from degree-at-most-eight polynomials orthogonal to all degrees through seven is proportional to \(\ell_8\), and it does not vanish at the true terminal one. Thus the containing subspace has rank \(h-1\). Each polynomial \(JR\), \(\deg R\le h-2\), lies in that same space by the paid orthogonality of \((X-1)G\), and its degree is at most seven. This proves (2). At \(h=9\) the multiplier space of degree at most \(8-h=-1\) is zero, and the same dimension statement gives (2) with \(J\) constant.

## 2. Every indicated right primitive is on the same original row

Compare the genuine ordinary weighted fits of \(J,XJ,\ldots,X^{h-2}J\) from (2). Globally the weighted rows are exact consecutive clock marks, agreeing at every seed and all zero offseed. In the polynomial/divided band the base signed coefficient has degree at most \(8-h\); in the localized band it has degree at most \(7-h\) plus its clock-local row. Compare polynomial coefficients at the at least fifteen numerical labels, or at least fourteen labels off the localized clock. The maximal comparison degrees are below those counts. A negative bound means the corresponding polynomial coefficient is zero.

Thus, for \(0\le j\le h-4\), the seeded ordinary weighted input for \((1-X)X^j J\) lies in the original \(L_5\), with coefficient degree at most five in the polynomial/divided band or four plus the local direction in the localized band, as in the [paid fifth reverse bands](../erk16-real-rank-seven-seed-only-eighteen-empty-uniform-only/README.md#1-signed-rows-actually-allowable-at-the-penultimate-reflected-column). Its transpose advance is in \(L_6=P\). The input degree is at most six and it vanishes at reflected zero \(X=1\); its actual reverse primitive discrepancy is in \(L_6\). At the last *physical living offseed row of clock other than one*, write \(\beta\) for the clock. The later living offseed inputs are masked at one, and silent inputs carry zero ordinary weight. The original reverse identity therefore gives every equation
\[
                        \int_\beta^1 (1-X)X^j J(X)\,dX=0
                                      \qquad(0\le j\le h-4).
\tag{3}
\]
No branch uses a numerical ordering of the clocks. For \(h\ge7\), \(\deg J\le h-4\), so take their linear combination with multiplier \(J\). The integral of \((1-X)J^2\) from \(\beta\ne1\) to one is strictly positive even if \(\beta>1\), a contradiction.

## 3. Five and six living stages

If \(h=6\) and \(G=K_7\), then \(\deg J=2\) and the same positive test is available. Otherwise \(h=6,\deg J=3\). Normalize \(X=1-(1-\beta)s\) in (3) and use all three moments. The scaled monic cubic is forced by uniqueness for the positive weight \(s\); it is \(s^3-12s^2/7+6s/7-4/35\). Put \(T=1-X\), \(a=1-\beta\ne0\), and \(\widehat K_j(T)=(-1)^jK_j(1-T)\). The corresponding monic cubic in \(T\) is \(a^3\) times that cubic at \(T/a\). It must divide
\[
                \widehat K_8(T)\widehat K_7(a)-\widehat K_7(T)\widehat K_8(a),
\]
since \(\beta\) is a root of \(G\) and \(K_7,K_8\) are coprime. The three exact rational remainder coefficients in \(a\) have degrees \(15,14,13\) and gcd one.

If \(h=5\) and \(G=K_7\), the replay checks 140 fixed normalized right cubics and their product is nonzero. In the moving case \(h=5,\deg J=4\). Normalize the two available moments in (3) as
\[
 \int_0^1 s J(1-(1-\beta)s)\,ds
 =\int_0^1 s^2 J(1-(1-\beta)s)\,ds=0 .
\]
These follow by dividing by nonzero powers of \(1-\beta\), using the difference of the two original moments for the second. Use the symmetric norms of these two factors and of their sum on a distinguished root \(\beta\) of \(K_8+\eta K_7\) and four other roots for \(J\). All have degree at most \(2\cdot4\binom74=280\), using the large-root argument below. Their exact degree-280 residues at 4001 have gcd one.

## 4. Four living stages: earn the missing pure rank and use both directions

At \(h=4\), the actual fifth trace has rank one and its two true marks give ranks two and three at grades six and seven. Indeed its rank is at most one from \(t=3\), and the sixth trace cannot have rank three because its mark would require an additional polynomial dimension. In this case the true \(F_5\) trace line is \(J\) itself, by (2) and the degree cap five. If \(f_6=6\), strict pure growth would give \(f_5=5\). Then the true seed-zero \(F_5,F_6\) kernels both have rank four and are the same. Their first clock mark therefore makes this common kernel invariant. It is supported on silent axes, so its genuine outgoing gain of three from its actual \(A\)-advance and the forward primitive discrepancies of input degree at most five, all in \(F_6\), would force \(f_6\ge7\). Thus \(f_6=7,f_7=8\).

For \(G=K_7\), the fixed K7 right quartic test checks all 105 choices and is nonzero. If \(G\) gives the fixed Lobatto grid, the genuine right quintic integral is likewise nonzero: the [proper clock replay](../erk16-real-rank-seven-seed-only-eighteen-closed/README.md#3-a-true-backward-primitive-at-the-penultimate-living-offseed-site) has 147 choices and the [zero clock addition](../erk16-real-rank-seven-seed-only-sixteen-seventeen-census/README.md#4-exact-scope-of-the-extra-arithmetic) has 21. So the remaining moving case has silent literal origin (either nonsilent actual origin makes the line fixed Lobatto). There are four physically ordered living offseed clocks \(a,b,c,1\). There are six silent offseed axes; since the original pure seventh rank is eight and its actual seed trace rank is three, its seed-zero kernel is exactly the span of all five **nonorigin silent axes**, by the anchored origin. Their original \(A\)-advances lie in \(F_8\).

Let \(\mathbf u\in F_5\) be an actual lift of the quintic \(J\) and \(\mathbf f=J(\mathbf c)-\mathbf u\in E_5\). It is offseed-supported and has values \(J(c_i)\) on all living offseed sites. For \(j=1,2\) define the actual effective error
\[
                         e_j(i)=\sum_{\substack{\ell\ {\rm living\ offseed}\\\ell<i}}
                              A_{i\ell}c_\ell^j J(c_\ell)-I_j(c_i),\qquad
                         I_j(x)=\int_0^x X^jJ(X)\,dX .
\]
On the living sites these are read from genuine \(F_8\) vectors: \(AC^j\mathbf f-I_j(\mathbf c)\) is a difference of true paid primitive and pure advance, and subtracting the nonorigin silent contribution is subtracting a genuine \(F_8\) advance. The literal origin is masked by \(X^j\). The three probes \(\mathbf f,C\mathbf f,C^2\mathbf f\in E_7\) then give the three weighted vanishing moments for \(e_j\). Set \(M_i=\int_0^1 JH/(X-c_i)\). Equation (1) for \(J\) gives \(M_i=b_i J(c_i)H'(c_i)\). The three probes say \(M_i e_j(i)\) is constant on the four distinct living clocks; this is the one-dimensional Lagrange top-coefficient profile, with no division by \(M_i\). Eliminate the tap \(A_{ba}\) by subtracting \(a\) times the \(j=1\) relation from the \(j=2\) relation, comparing the first two original living sites. This yields
\[
          M_a[I_2(a)-a I_1(a)]-M_b[I_2(b)-a I_1(b)]=0.
\tag{4}
\]
The equation \(\int_c^1(1-X)J=0\) from (3) is independent of (4). The new replay verifies the two norms of these equations at 4001 with degrees \(210,588\) and gcd one.

## 5. Exact degree and transfer receipts

For \(K_8+\eta K_7\) as \(|\eta|\to\infty\), seven root values stay bounded near the simple roots of \(K_7\) (divide the polynomial by \(\eta\)), and just one can grow linearly by the root sum. A normalized right factor for a degree-\(d\) subset \(J\) grows at most as degree \(d\) in \(\eta\) when its distinguished root grows, and degree one when a root of \(J\) grows. Its symmetric norm is thus of degree at most \(d\binom7d+7\binom6{d-1}=2d\binom7d\). This gives the sharp bounds 280 and 210. In the norm of (4) its factor grows at most with degrees \(8,8,1,2\) when the unique large root is respectively \(a,b,c\), or in \(J\): each \(M_i\) is linear in every retained hull root, omits its own, and \(I_2\) has degree eight. These roles occur \(42,42,42,210\) times, so the bound is 1134. Its second norm can therefore be interpolated at 1135 points without a hidden truncation. The first norm reaches its full degree 210. The three quartic norms reach 280.

These symmetric products are polynomials in the monic coefficients, integral at 4001; all integral denominators are units. They include repeated-root specializations, although evaluations with repeated roots are skipped during finite-field interpolation. A common characteristic-zero factor may be chosen monic and must be integral at 4001 because it divides the first norm with unit leading coefficient. Its reduction is still monic of the same positive degree and would divide the other reductions, contrary to the exact gcds. For the fixed K7 cases its seven roots are distinct and avoid the endpoints in the checked finite splitting field, so the same monic-root reduction proves the stated nonzero products apply in characteristic zero.

Finally at sixteen seeds with \(f_7=8\), the actual seed-zero kernel fits in the \(10-h\) silent axes, so \(t\ge 8-(10-h)=h-2\). Our strict saturation exclusion gives equality and the entire silent axis space in \(F_7\), as claimed.
