# A visible fourth fit rules out the three-clock triple and the all-zero head pools

Let a real strictly explicit 25-stage Runge–Kutta tableau satisfy the ordinary rooted conditions through order sixteen. Use grade equal to tree size minus one, and let \(E_j,F_j\) denote the full and pure original spaces. Assume \(f_8=9\), the first reverse seed is zero, \(\dim L_6=7\), and the nonzero entries of the quadratic reverse seed have exactly three numerical labels. Set
\[
 \begin{gathered}
 \mathbf c\coloneqq A\mathbf1,\quad C\coloneqq\operatorname{diag}(\mathbf c),
 \quad Y\coloneqq I-C,\quad N\coloneqq A^{\mathsf T},\qquad
 \mathbf d\coloneqq2N(Y\mathbf b)-Y^2\mathbf b,\\
 \mathbf q\coloneqq2A\mathbf c-\mathbf c^{\odot2},\qquad
 U\coloneqq\operatorname{span}(\mathbf d,Y\mathbf d,Y^2\mathbf d).
 \end{gathered}                                                               \tag{1}
\]
Suppose \(\mathbf b\odot\mathbf q\ne0\) and \(\mathbf b\odot F_4\) contains a row outside \(U\). Let \(\mathbf h\) be the original generator of \(L_3/U\), normalized by subtracting the unique member of \(U\) matching its values at the last physical sites of the three seed fibres.

**Theorem.** The quadratic seed uses six, not seven, original physical sites. Moreover the signed \(\mathbf h\)-sums cannot vanish at every numerical clock. These exclusions allow arbitrary physical repeats, individually zero output weights, and either possibility for the fourth scalar primitive modulo \(U\). The remaining six-site case with a nonzero head pool is not excluded here.

## 1. Separate the actual seed and head supports

The [full original trace](../erk16-width25-eighth-nine-three-quadratic-labels-full-trace/README.md) gives \(\mathbf b\odot\mathbf q=\gamma\mathbf d\) for \(\gamma\ne0\), and \(\mathbf b\odot F_4\subseteq L_3\). Every actual seed site has \(b_i\ne0\). On each physical seed fibre \(b_i/d_i\) is constant, since \(\mathbf q\) is uniform there by the [cyclic theorem](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md). The signed \(\mathbf d\)-sum on each fibre is zero by the same paid argument, so the sum of \(b_i\) over the **seed sites** on any numerical clock is zero.

The rows \(\mathbf b\odot\mathbf q,\mathbf b\odot C\mathbf q,\mathbf b\odot C^2\mathbf q\) span \(U\) inside \(\mathbf b\odot F_4\). Thus the visible extra direction gives \(\mathbf u\in F_4\) with \(\mathbf b\odot\mathbf u=\mathbf h\). At the last seed site in each fibre \(h_i=0\) by normalization and \(b_i\ne0\). Uniformity of \(F_4\) on that fibre then gives \(\mathbf u=0\) on the whole physical seed support. Thus seed and head supports are disjoint and every actual head site has nonzero \(b_i\). The initial site lies in neither support, since the pure columns \(\mathbf q,\mathbf u\) vanish there. The terminal lies in neither support by the [matched count](../erk16-width25-eighth-nine-rank-seven-low-seed-physical-count/README.md). Call sites with \(d_i=h_i=0,\ b_i\ne0\) *clean* for this proof.

## 2. All of the head pools cannot cancel

Suppose every signed \(\mathbf h\)-sum pooled by numerical clock vanishes. There are at least seven actual head labels by the cyclic theorem, and each uses at least two physical sites in this case. There are at least six seed sites by the matched count, and the two literal endpoints are outside seed and head support. Thus the head can have at most eight distinct labels.

The row \(\mathbf h\odot\mathbf u=\mathbf b\odot\mathbf u^{\odot2}\) has zero scalar moments through degree seven: \(\mathbf u^{\odot2}\in F_8\) by the true pure product, and \(8+7+1=16\) pays those moments. Interpolation on the at most eight head labels gives zero pooled \(\mathbf h\odot\mathbf u\) at each. At a head fibre with exactly two physical sites, its \(\mathbf h\)-entries are nonzero opposites, so this second zero pool forces the two values of \(u_i\) to be equal. They are nonzero there; hence \(\mathbf b\odot\mathbf u=\mathbf h\) forces their ordinary \(b\)-pool to vanish as well.

Write \(m_d,m_h,n_h\) for the physical seed count, physical head count, and number of head labels. Thus ordinary nonzero numerical \(b\)-pools occur only at the labels of the at most \(25-m_d-m_h\) sites outside both supports, or at head fibres with at least three head sites. There are at most \(m_h-2n_h\) of the latter. This gives at most \(25-m_d-2n_h\le5\) nonzero numerical \(b\)-pools. Squaring their vanishing polynomial contradicts the ordinary scalar moments already through degree ten, since its integral on \([0,1]\) is strictly positive. Thus some head pool is nonzero; \(\mathbf h\perp E_{11}\) and scalar interpolation then give at least thirteen distinct nonzero head pools.

## 3. With a triple, the terminal cardinal fixes the clean clock grid

Suppose there are seven seed sites. By the [matched physical theorem](../erk16-width25-eighth-nine-rank-seven-low-seed-physical-count/README.md), one seed fibre is a triple and the subspace of \(F_8\) uniform on each seed fibre is \(W\coloneqq F_7+CF_7\), of rank eight. The pure column \(\mathbf u^{\odot2}\in F_8\) vanishes at all seed sites and so belongs to \(W\). Since \(\mathbf b\odot W\subseteq U+\mathbf h\mathbb R[X]_{\le4}(\mathbf c)\), we have
\[
             \mathbf h\odot\mathbf u=\mathbf h\odot R(\mathbf c),\qquad \deg R\le4.
                                                                                \tag{2}
\]
The \(U\) part is zero by disjoint support. Thus \(u_i=R(c_i)\ne0\) at each actual head site.

The [terminal cardinal calculation on the triple](../erk16-width25-eighth-nine-rank-seven-low-seed-physical-count/README.md#2-the-actual-terminal-pure-model-fixes-the-triple-mass) gives \(c_{25}=1,\ b_{25}=1/72\), and
\[
 \mathbf e_{25}-P(\mathbf c)\in W,\qquad
 L(X)\coloneqq\frac1{8!}\frac{d^8}{dX^8}\{X^8(X-1)^8\},\qquad
 P(X)\coloneqq X L'(X)/72.                                                     \tag{3}
\]
Multiplying (3) pointwise by \(\mathbf b\) and using the same fit for \(\mathbf b\odot W\) makes \(P(c_i)=0\) at every nonterminal clean site. It also gives \(-P(c_i)=R(c_i)T(c_i)\) at every head site for a polynomial \(T\) of degree at most four. There are already thirteen distinct head labels, so \(P=-RT\) as polynomials. Both factors have degree four and their simple roots partition the eight roots of \(P\).

For clarity, the ordinary nine-node grid here is \(0,1\) and the seven zeros of \(L'\). It has strictly positive interpolatory weights and precision fifteen. Indeed \(L'\) is orthogonal to degrees at most six for the weight \(X(1-X)\) by integration by parts and Legendre orthogonality of \(L\). Testing against the interior sign-change factors proves seven simple interior roots. Division by the degree-nine grid hull yields precision fifteen. To see positivity, isolate any interior point with \(X(1-X)\) times the squared product over the other six interior points, of degree fourteen. Isolate either endpoint by the squared product over all seven interior points, times \(1-X\) or \(X\). These polynomials have positive integral and positive value at their isolated node.

Every \(R(X)\,dX\) moment against a polynomial of degree at most eleven is supplied by the clean sites with weights \(b_iR(c_i)\): the seed contribution cancels by clock, and the actual weighted head equals \(\mathbf h\) on its support, whose moments vanish through degree eleven. Clean live sites belong to the nine-node grid by (3), and only the four roots of \(T\) and \(1\) have nonzero \(R\) there. At each of these five nodes the \(R\)-weighted mass must be nonzero: test the degree-four cardinal polynomial of that node on these five values and evaluate its integral against \(R\) using the positive ordinary grid rule. Only that node can contribute, with nonzero \(R\) and positive ordinary grid weight. Hence there must be at least five distinct actual clean live sites.

The disjoint count \(7+13+5=25\) is now saturated. All weights are individually nonzero, and the clean sites are those five distinct nodes. In particular the literal origin is clean and \(T(0)=0\). Thus \(R\) consists of four of the seven interior roots of \(L'\), up to its nonzero leading factor.

## 4. A paid forward primitive excludes the actual first nonorigin clean site

Let \(a\) be the clock of the first clean physical site after the origin. It is an interior root of \(T\): the clean site at \(1\) is terminal, and the five clean clock labels are distinct. The actual input \(C(R(\mathbf c)-\mathbf u)\) vanishes at the origin and on all head sites by (2). Clear it on the three seed fibres by subtracting a combination of their indicator columns in \(F_4\). These are obtained from \(\mathbf q\) multiplied by the degree-two Lagrange clock polynomials, then normalized by its nonzero value on each seed fibre. They are literal support indicators because all ordinary weights have just been shown live and \(\mathbf b\odot\mathbf q=\gamma\mathbf d\). The resulting input is zero at all physical predecessors of this first nonorigin clean site, so its \(A\)-advance vanishes there.

The subtracted pure inputs have grade at most five, so their actual advances lie in \(F_6\) and vanish at the receiver by \(\mathbf b\odot F_6\subseteq L_6\) and the nonzero ordinary weight there. The [true forward primitive lemma](../erk-native-paid-forward-primitives-and-hermite/RKPaidForwardHorizonPrimitives.lean) also places the scalar primitive defect for \(XR(X)\) of degree five in \(F_6\), where it has zero read at this clean site. Thus
\[
                              \int_0^a X R(X)\,dX=0.                           \tag{4}
\]
This is impossible for any choice of four interior roots as a monic \(R\) and a complementary interior root \(a\). It is precisely the degree-four, four-contrast, origin-included one-dimensional test in the [fixed-grid determinant proof](../erk16-width25-fixed-grid-left-masks-one-right/README.md), using its scalar variable as \(X\), with contrast set \(1\) and the three complementary interior roots. The bundled independent replay checks the 105 such choices.

For the good-place transfer, the monic rational interior grid polynomial has a square-free reduction at \(103\) that splits into seven simple roots in the degree-four extension of \(\mathbb F_{103}\); the reductions of \(0,1\) are not roots. At a prime of its characteristic-zero splitting field over \(103\), the integral roots reduce without collision, and all primitive denominators in (4) are units there. Normalize \(R\) to monic before this transfer. A characteristic-zero zero would therefore yield a reduced zero on one of the 105 checked configurations. No unknown tableau coefficient is reduced modulo a prime.

Run the exact replay with Python and python-flint 0.9.0 using the included requirements file. The result is a written structural exclusion, not a new unrestricted stage floor or an end-to-end Lean theorem.
