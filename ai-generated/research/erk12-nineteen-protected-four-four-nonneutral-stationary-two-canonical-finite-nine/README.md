# All two-canonical starts have only finitely many abscissae through the ninth physical stage

**Theorem.** Work in the real original stationary nonneutral protected four/four width-nineteen ERK12 chart. If exactly two of physical stages 1–7 are canonical, then, apart from the free \(c_2\), the entire ordered abscissa list through stage **9** belongs to an explicitly defined finite algebraic set. This holds in every chronological order of the two positive fixed roots. For each surviving early parameter, \(c_8\) is a root of a nonzero polynomial of degree at most six, and each \(c_9\) is a root of a nonzero polynomial of degree at most three. Both actual normalized raw amplitudes at the later fixed root are also determined by this finite data. No full tableau, no classification of the remaining three-canonical starts, and no new unrestricted stage bound is claimed.

The previous [binary exclusion](../erk12-nineteen-protected-four-four-nonneutral-stationary-binary-exclusion/README.md) already proved on the original tableau that the two distinct normalized amplitudes \(v_1,v_2\) at the later fixed root \(a\) both avoid \(0,p(a)\), where \(p\) is the scalar cubic giving the normalized canonical amplitude \(V=w/w_3\). Here \(p_m\) is its monic normalization, with fixed distinct roots \(\mu_1,\mu_2,\mu_3\). The first fixed failure is at least ten. Thus in the present case both later-root raws and the spare at \(\sigma\ne0,a\) are present by stage 7, and stages 8,9 must both be fresh canonical sites. The [bank](../erk12-nineteen-protected-four-four-nonneutral-stationary-four-raw-bank/README.md) gives this accounting without assuming distinct numerical clocks for the initial unscored sites.

## 1. Transfer of the cofactor equations without a binary hypothesis

On the nondirty \(a\)-fibre let \(u_i\ne0\) be the two accessory values. The actual sixth-grade square gives \(v_i(v_i-p(a))=\kappa u_i\), now with \(\kappa\ne0\). If a true scalar-model column with model \(F\) of grade at most six vanishes on both raws, its actual values there have form \(F(a)+v_i L(a)+\eta u_i=0\), where its canonical polynomial is \(F+pL\). Eliminate \(\eta\). The divisor \(v_1u_2-v_2u_1=v_1v_2(v_2-v_1)/\kappa\) is nonzero and the result is
\[
    (F+pL)(a)=\xi F(a),\qquad
    \xi=\frac{(v_1-p(a))(v_2-p(a))}{v_1v_2}\ne0.                \tag{1}
\]
This universal scalar replaces the binary-specific reciprocal accessory ratio in [§2 of the exclusion](../erk12-nineteen-protected-four-four-nonneutral-stationary-binary-exclusion/README.md#2-two-canonical-sites-among-17-104-starts).

Let \(D_2\) have the two initial canonical abscissae as its roots; the normalization is immaterial. Read \(X=c_8\), \(Y=c_9\) as variables for now. Use the three accessory-free inputs of that section, \(N_i=D_2(X)(X-a)X^i\), \(i=0,1,2\), with \(q_i(0)=N_i(0)/p(0),q_i(a)=0,q_i(\sigma)=N_i(\sigma)/(p(\sigma)-V_\sigma)\), and \(\phi_i=N_i-pq_i\). The true column \(\phi_i(c)+Vq_i(c)+\alpha_i d\) vanishes on the origin, dirty site, both early canonical sites, spare and both \(a\)-raws. This uses distinct raw amplitudes but does not require either raw amplitude to be zero. If the spare shares its clock with one early canonical, \(q_i(\sigma)=0\) exactly, even if the spare amplitude is unknown.

There is also a true fourth-grade input with scalar model \(D\) zero through 7; its four cases are given below. Write \(F_0=JD\), \(F_2=J^2D\), \(Jf(z)=\int_0^z f(y)\,dy\). In each real case \(F_0(a)\ne0\). The first advance is zero through 8 and its canonical trace has degree at most five. As before this fixes
\[
      \xi=\frac{D_2(a)(a-X)Z(X)}{p_m(X)F_0(a)},\qquad
 Z(X)=\sum_{i=1}^3 L_i(a)F_0(\mu_i)
              \frac{p_m(X)}{D_2(\mu_i)(\mu_i-X)},               \tag{2}
\]
where \(L_i\) are the three-root cardinal polynomials. All three canonical roots in this trace, including the unknown eighth \(X\), are genuine. In particular \(Z(X)\ne0\) at a physical solution.

For precision, put \((s_1,s_2,s_3,s_4)=(\mu_1,\mu_2,\mu_3,a)\), \(G(z)=\prod_j(z-s_j)\). Let \(c_i(X)\) be the signed three-column cofactors of the three rows given by evaluating
\[
     F_2,\qquad J\phi_1-XJ\phi_0,\qquad J\phi_2-X^2J\phi_0
\]
at the four \(s_j\). Their degree in \(X\) is at most two: the nominal cubic determinant term repeats the row \(J\phi_0\). Set
\[
 n_i(X)=c_i G'(s_i)D_2(s_i)(s_i-X)\ (i\le3),\qquad
 m(X)=c_4G'(a)F_0(a)p_m(X).
\]
The grade-six canonical trace argument in the binary exclusion now applies verbatim using (1)–(2): the harmonic second advance (or scalar second advance in the two repeated cases) is zero at \(Y\); the three other advance values at \(Y\) are proportional to \((1,X,X^2)\). The four quantities \(Z n_i(Y-s_i)\) for \(i\le3\) and \(m(Y-a)\) agree when the three-by-four matrix has rank three. In lower rank all cofactors vanish and the following polynomial necessities still hold. In particular
\[
\begin{aligned}
 S(X)&=n_1n_2(s_1-s_2)+n_2n_3(s_2-s_3)+n_3n_1(s_3-s_1)=0,\\
 M(X)&=Z n_1n_2(s_1-s_2)+m[n_2(s_2-a)+n_1(a-s_1)]=0 .
\end{aligned}                                                     \tag{3}
\]
Their degrees in \(X\) are at most six and eight, respectively; only one mixed triple is needed here.

## 2. A single free abscissa parameter in each physical inlet

Write \(t=c_3\) and \(h_t(z)=(z/t)^2(2-z/t)\). Physical 4,5 have common clock \(2t\) and distinct amplitudes. The [seventh-row classification](../erk12-nineteen-nonneutral-four-three-seventh-row/README.md) permits \(c_6,c_7\ne0,t,2t\); when they differ both amplitudes are harmonic. In the following table the free parameter is \(u\), apart from \(\theta=c_2\) which does not enter the gates.

| Type | Physical information and parameter | \(D_2(z)\), up to scale; fourth model \(D(z)\) |
|---|---|---|
| Spare at 3 | \(2t=a,\ \sigma=t\), \(V_\sigma=1\). Both 6,7 are distinct canonical roots of \(p_m(z)-m_0 h_t(z)\), where \(m_0\ne0\) is the normalized amplitude scale, \(p=p_m/m_0\). If this is cubic let \(u\) be its third root, **counting multiplicity**, so \(m_0=p_m(u)/h_t(u)\). | Quotient of the harmonic cubic by \(z-u\); \(D=z^2(z-a)^2\). If its degree drops, \(m_0=-t^3\) is fixed and the full quadratic is \(D_2\). |
| Spare at 6 or 7, distinct clocks | \(2t=a\); physical 3 canonical, so \(m_0=p_m(t)\). One of 6,7 is canonical at a fixed harmonic root \(z_0\ne t\); the other is spare at \(u=\sigma\), amplitude \(h_t(u)\). There are at most two choices of \(z_0\). | \((z-t)(z-z_0)\); \(D=z^2(z-a)^2\). |
| Spare at 6 or 7, repeated clock | \(2t=a\), 3 canonical, \(u=\sigma=c_6=c_7\), with one canonical and one unscored. Their order and whether the sixth harmonic amplitude is canonical need not be guessed. | \((z-t)(z-u)\); \(D=D_2 z(z-a)\). |
| Both later-root raws at 6,7 | \(2t\ne a\): one of 4,5 is the spare at \(\sigma=2t\), the other canonical. Both raws are among 3,6,7; neither 6 nor 7 can have clock \(t\), so 3 cannot be the first of those two raws. Thus \(u=t\), 3 canonical and \(c_6=c_7=a\). | \((z-t)(z-2t)\); \(D=D_2 z(z-a)\). |

This covers all two-canonical starts. In the first type the possible third cubic root never equals 0 or \(a=2t\), since \(p_m(0)p_m(a)\ne0\); hence \(h_t(u)\ne0\). For the two harmonic models, their genuine zero reads on 1–7 are the [harmonic inlet theorem](../erk12-nineteen-protected-four-head-harmonic-honest-cut/README.md) and \(F_0(a)>0\) is immediate. In both repeated cases the displayed scalar \(D(c)\) vanishes at every nondirty site through 7 and a dirty multiple clears 2. For the monic \(D_2\) in these rows of the table the two integrals at \(a\) are, respectively, \(-a^5/120\) and \(-a^3(3a^2-15at+20t^2)/60\), both nonzero over the reals. The quadratic factor has negative discriminant in \(t/a\). Scaling \(D_2\) by a nonzero constant causes no issue.

## 3. Finite early parameter, with the possible vertical fibres checked separately

For each type form from (3) the fixed-size Sylvester determinant
\[
                    \mathcal R(u)=\operatorname{Res}^{(6,8)}_X(S,M).
\]
After denominator clearing this is a univariate polynomial in \(u\) over the fixed algebraic field (adjoin the quadratic root \(z_0\) in type 2). At \(u=-1\), for every one of the twenty ordered fixed-root choices and every type, the two literal polynomials in \(X\) have degrees **6 and 8** and gcd one. This is checked in characteristic zero, including both components of the type-2 quadratic wherever reducible. No claim is made that \(-1\) itself constitutes a physical prefix: it only witnesses that the eliminant is **not** the zero polynomial. For physically allowed parameters all operations defining the traces have nonzero denominators; the single degree-drop type-1 case is handled separately. A common physical root of (3) must annihilate the fixed-size determinant even if a leading coefficient drops there. This proves that \(u\) has finitely many possible values.

A separate step is necessary: at an exceptional fixed \(u\), a nonzero bivariate \(S\) might become identically zero as a polynomial in \(X\). Here it cannot. The checker constructs \(S(0)\) and \(S(1)\) as exact polynomials **in \(u\)**, after uniform denominator clearing. It removes from the first polynomial only true forbidden early guards: \(\sigma,\sigma-a\), the available nonzero spare mismatch denominator, the leading coefficient of the chosen \(D_2\), its nonzero values at all four fixed interpolation sites, and, in type 1, the scale numerator and denominator. In the four table rows the remaining degrees at \(X=0\) are respectively **4, 2, 8, 13**; in every case the gcd with the value at \(X=1\) is constant. These two specialization points are algebraic *witnesses* that \(S\) is not identically zero, not an assumption that either point is an admissible eighth clock. The fixed type-1 degree-drop case already has a nonzero constant \(S(0)\) for every root orientation. Thus every individual early parameter leaves at most six possible \(X=c_8\).

For each such physical \(X\), the cubic trace quotient of the true second advance of the fourth-grade column cannot be identically zero in \(Y\). Its four fixed evaluations are nonzero multiples of \(F_2(s_i)\) whenever those model values are nonzero, by (1)–(2). They cannot all vanish: \(F_2=J^2D\) has degree six and a zero of multiplicity at least three at zero; four further distinct positive roots would be impossible. Hence its zero at \(c_9\) gives at most three possible ninth clocks.

Finally \(v_1\) is already fixed: it is \(-4\) at physical 4 in the first three types, or \(h_t(a)\) at 6 in the last. Equation (2) gives \(\xi\). Solving (1) determines
\[
                v_2=\frac{-p(a)(v_1-p(a))}
                           {\xi v_1-(v_1-p(a))}.
\]
Its numerator is nonzero; a zero denominator would violate (1) rather than supplying another branch. This does not fix a spare amplitude when the spare follows a canonical at their shared clock; the claim is about abscissae and the two later-root raw amplitudes, not all coefficients.

**Optional explicit count bound (not an enumerated spectrum).** The following loose bounds can be obtained directly by clearing the calculations in (3). In the four types, upper bounds on the parameter degree of \(S,M\) are \((24,28),(20,20),(16,19),(24,30)\). For verification: use the monic fixed \(p_m\), replace \(q\) in \(\phi=N-p_m q\) by the Lagrange quadratic with \(q(0)=N(0)/p_m(0),q(a)=0\), and the normalized spare mismatch. In type 1 use the unnormalized quadratic obtained from \([p_m(z)h_t(u)-p_m(u)h_t(z)]/(z-u)\), of parameter degree at most two, and clear the mismatch \(p_m(\sigma)h_t(u)-p_m(u)\). In type 2 its denominator degree is at most three; on a shared spare clock \(q(\sigma)=0\) and no such denominator is needed. The common harmless factor \(p_m(0)a\sigma(\sigma-a)\) clears the remaining quadratic interpolation. The resulting degrees of the three \(J\phi_i(s_j)\) are at most \(5,5,3,4\), and the respective degrees of \(D_2(s_j)\) and \(F_0(s_j),F_2(s_j)\) are at most \((2,0),(0,0),(1,1),(2,2)\). Substitute in the cofactors, multiplying the mixed expression by the product of the three \(D_2(\mu_i)\) to clear \(Z\). The projective resultant consequently has parameter degree at most \(360,280,242,372\), respectively, by \(8\deg_u S+6\deg_u M\). Including both orders of the two canonical roots in type 1 (plus two orders for the possible quadratic), two fixed other roots and both physical orders in type 2, this gives at most \(722+1120+242+372=2456\) initial **abscissa lists** per fixed orientation. With the sixth- and third-degree upper bounds this is at most **884,160** necessary lists \((c_3,\ldots,c_9)\) over all twenty root orders. This is an upper bound from polynomial degrees, not a claim of that many real or realizable starts.

Written original-coordinate proof and exact arithmetic over the Lobatto splitting field, not a native Lean theorem.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
