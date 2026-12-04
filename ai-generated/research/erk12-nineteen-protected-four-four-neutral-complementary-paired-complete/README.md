# The paired 4/5 and 6/7 chart is empty, including literal contrasts

**Theorem.** In the original real nineteen-stage strictly explicit order-twelve protected neutral complementary four/four chart, the two positive \(Q\)-roots cannot both be the actual accessory clocks of the raw pairs at physical stages 4/5 and 6/7, respectively.

The [genuinely nonliteral case](../erk12-nineteen-protected-four-four-neutral-complementary-paired-nonliteral-complete/README.md) is already closed. For a literal contrast, the [first-score and late-raw exclusions](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-literal-five-score-pencils/README.md), the [after-third exclusion](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-literal-raw-after-third/README.md), and the [raw-fourteen exclusion](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-literal-raw-fourteen/README.md) leave only the retained order
\[
 x_1,\ I,\ x_2,\ x_3,\ x_4,\ x_5
 \qquad\text{at physical stages }12,13,14,15,16,17 .
\]
Here the \(x_i\) are the five positive fixed honest clocks and \(I\) is the one remaining raw stage. Original physical 18 is omitted only in the strict literal comparison; the terminal is original 19. We now exclude this last placement. No order-twelve assertion is made about the shortened tableau.

## A matrix determined by the first honest advance

Write \(s_i=1-x_i\), \(z=1-c_I\), let \(S\) be the actual folded signed row, and put \(T_i=S_i(s_i-z)\), \(g_i=\beta_i/T_i\), where \(\beta_i\) are the ordinary honest weights. The preceding proofs show \(S_i,S_I,g_i\ne0\) and \(s_i\ne z\). They do **not** exclude \(z=0\). Signed moments through degree three characterize grade-six membership here; those through degree two characterize grade-seven membership. The actual grade-eight relay is \(\Omega_i=S_i L(s_i)\), \(L\) affine, with \(\Omega\) and \(S\) both zero at the terminal.

Let \(d_i(N)\) denote the barycentric weights on the reflected nodes indexed by \(N\), extended by zero elsewhere. A normalized honest vector \(W_i\) prescribes the actual values \(W_i/T_i\). Complete it by one numerical raw value satisfying
\[
 S_I W_I^{\rm raw}=-\sum_i W_i/(s_i-z),
\]
and set every other retained coordinate to zero. If \(W\) annihilates polynomials of degree at most two on the reflected nodes, the completed selector is genuinely grade six: subtract the value of any cubic at \(z\) and divide by \(s-z\). Degree at most one suffices for grade seven.

Write \(l_j\) for the full seven-node cardinal at \(x_j\), \(F\) for the monic polynomial on zero and the five interiors, and \(G=JF\), where \(J\) integrates from zero. For a grade-six selector, actual advance is zero at the first honest stage whenever all earlier inputs vanish. Accordingly its honestly calibrated advance uses
\[
 B_{ij}\coloneqq \frac{\beta_i}{\beta_j}
 \left[Jl_j(x_i)-G(x_i)\frac{Jl_j(x_1)}{G(x_1)}\right].
 \tag{1}
\]
Specifically, its \(T_i\)-normalized advance times \(g_i\) is \(\sum_j B_{ij}g_j W_j\). This follows from the [genuine honest interpolant and \(G\)-correction](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-literal-five-score-pencils/README.md#the-selectors-and-their-honest-advances).

Take \(d_i=d_i(\{2,3,4,5\})\). Its grade-six completion has zero advance at \(x_1\) **and at \(I\)**, since the first honest input vanishes. Thus its three signed grade-seven moments use only stages 2–5 among the five positive scores. The four signed advances are \(\rho d_i\) for some scalar \(\rho\). Setting \(u=\rho z\), (1) gives the four equations
\[
 \sum_{j=2}^5 B_{ij}d_jg_j=(\rho s_i-u)d_i g_i,\qquad 2\le i\le 5. \tag{2}
\]
The monic-in-\(u\) determinant \(D(\rho,u)\) of (2) must vanish. The exact check gives \(D(0,0)\ne0\), hence \(\rho\ne0\). Write \(v_i=\rho s_i-u=\rho(s_i-z)\), which is nonzero at every positive site.

## Two conditions independent of the accessory assignment

First use \(e_i=d_i(\{1,3,4,5\})\), another genuinely grade-six completed selector. Its advance at \(I\) need not vanish. Pair its advance with the two genuine grade-seven annihilators \(S(s-z)\) and \(Ss(s-z)\); the raw contribution disappears without imposing zero:
\[
 \sum_{i=2}^5\frac{s_i^k}{g_i}
 \left(B_{i1}e_1g_1+\sum_{j=2}^5 B_{ij}e_jg_j\right)=0,
 \qquad k=0,1. \tag{3}
\]
Eliminating \(g_1\) between these two affine equations gives a necessary condition on the four-vector in (2). No coefficient of \(g_1\) is divided out.

Second take the normalized entries \(v_i d_i\). This selector has **zero raw input**, since \(\sum_i v_i d_i/(s_i-z)=\rho\sum_i d_i=0\), and is grade seven. Its advance vanishes at \(x_1,I,x_2\). For \(i=3,4,5\), put
\[
 U_i\coloneqq\sum_{j=2}^5 B^{(7)}_{ij}v_j d_j g_j .
 \tag{4}
\]
Here \(B^{(7)}\) is given by (1) with the constant \(Jl_j(x_1)/G(x_1)\) replaced by the affine interpolant of \(Jl_j/G\) at \(x_1,x_2\), evaluated at \(x_i\). This uses the actual grade-eight honest correction \(G\mathcal P_1\). The three normalized advances are \(U_i/g_i\).

By the [last two folded adjoints](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-tail/README.md#2-the-real-reflected-relay-fixes-both-last-honest-reads), the two nonzero constants \(h_i=\Omega_i/\beta_i\) for \(i=4,5\) are \(h_4=s_4^2(s_4/s_5-3/2)\) and \(h_5=-s_5^2/2\). The function \(\rho L(s)\) is affine and has values \(v_4g_4h_4,v_5g_5h_5\) at \(s_4,s_5\). Denote its interpolated value at \(s_i\) by \(H_i\). Then \(\Omega_i/\beta_i=H_i/(v_i g_i)\), and the grade-eight relay on this second advance is exactly
\[
 H_3U_3+v_3g_3(h_4U_4+h_5U_5)=0 . \tag{5}
\]
There is no term from the raw site.

## Two slopes, no accessory assignment

For either the first or last omitted row of (2), take the vector of signed cofactors of the other three rows. For a physical solution it is a multiple of \((g_2,g_3,g_4,g_5)\), **or is zero**: if the full matrix has rank less than three all these cofactors vanish. Replace the four unknowns by these cofactors in the elimination from (3) and in (5). After (3) is expanded by pairs of distinct indices, multiplying once by \(g_2g_3g_4g_5\) clears its denominators. The resulting two polynomial expressions are homogeneous of degrees three and two in the four cofactors; both still vanish for a zero cofactor vector. Thus neither selected row omission assumes that a minor is nonzero.

In the fixed characteristic-zero Lobatto field, take the four norms of these equations in \(K[\rho][u]/(D)\), two for each row omission. These are determinants of multiplication in a free module of rank four: any common \(u\) with \(D=0\) makes the corresponding norm vanish. For **each** fixed orientation the four degrees in \(\rho\) are \(19,17,19,17\), with monic gcd proportional to
\[
 (5\rho-1)(2\rho-1)^2 . \tag{6}
\]
At either slope, the gcd of \(D\) and the four original equations as polynomials in \(u\) is **exactly \(u\)**. Thus \(z=0\). This fact alone is not a contradiction.

Finally let \(p,q\) be the ordered accessory roles, with \(p\) on 4/5, and \(P\) monic on the other three positive nodes. The same [original signed-product identity](../erk12-nineteen-protected-four-four-neutral-complementary-two-accessories-paired-tail/README.md#1-exact-affine-raw-reads-and-a-relation-between-the-two-honest-adjoints) requires
\[
 J[X^2(X-p)^2](p)P(p)\Omega_p+
 J[X^2(X-p)^2](q)P(q)\Omega_q=0 . \tag{7}
\]
If site 1 occurs here, use the \(k=0\) equation in (3) to eliminate \(g_1\) **by cross multiplication**, without dividing by its coefficient. At sites 4 and 5 substitute the known constants \(h_i\) directly. Every resulting equation remains homogeneous of positive degree in the cofactors, including when a chosen row omission gives the zero vector. The only ordered assignments omitted are \(p,q\) occupying the last two sites in either order, which the paired-tail theorem already excludes. For each of the eighteen remaining assignments, at each slope, adjoining (7) from the two omissions reduces the gcd to one. This completes the proof.

**Verification and scope.** The executable checks all 15 fixed-node Galois orientations (all 120 orders), both slopes, and 18 directed roles, for 540 exact final checks. It computes all gcds and norms in characteristic zero; it does not infer an exclusion from finite-field samples. This is a written argument and arithmetic replay, not a new Lean theorem. It closes both kinds of contrast for the specified paired chart, not all four/four chronologies and not unrestricted width nineteen.

    sha256sum -c SHA256SUMS
    sha256sum -c PINNED_SIBLING.sha256
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B certificate.py | diff -u certificate.expected.txt -
