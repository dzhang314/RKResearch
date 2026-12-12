# Unrun single-fiber preflight of a smaller two-cubic parameter resultant

**Unrun.** This source tests only \(\theta=0\) modulo \(19\), once per mode if approved. A successful **raw** resultant check in all roles would give a nonzero characteristic-zero necessary polynomial of degree at most \(9000\) for the earlier-ghost weighted-fourth chart, not exclude all real parameters. It provides no parameter integrality at \(19\) and does not compute or factor that univariate polynomial. Neither this arithmetic nor any norm interpolation has been run.

## 1. Homogeneous equations on the actual diagonals

Use the chart and true first-adjoint cubic of the [analytic third-diagonal theorem](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-analytic-zero-third-diagonal/README.md). Let \(r\) be the original nonzero weighted fourth label, \(u\) the third proper label, and the other two early proper labels be an unordered pair. Put \(\tau(x)=\prod_i(x-u_i)\) for the three early labels and \(D=r\delta\) for the original weighted-fourth diagonal. The four chosen labels are nonzero distinct roots of \(W_\theta\). All equations below are proven at the actual roles before taking any residue. Define
\begin{equation}
\begin{split}
 P_i&\coloneqq\prod_{j\ne i}(r-u_j),\qquad
 E_i\coloneqq2P_i+2r\sum_{j\ne i}(r-u_j),\\
 S_i(D)&\coloneqq(r-u_i)(rP_i-DE_i)-DrP_i,\\
 L_i&\coloneqq(3u_i-2r)\tau'(u_i)-u_i(r-u_i)\tau''(u_i),
 \qquad B_i^*\coloneqq2\tau'(u_i)+u_i\tau''(u_i),\\
 V_i(D)&\coloneqq L_i(rP_i-DE_i)+DrP_i B_i^* .
\end{split}
\tag{1}
\end{equation}
These formulas use no divided label difference.

For the normalized clock \(u_i/r\), the Hermite coefficients and its normalized barycentric denominator \(w_i\) are exactly
\begin{equation}
           \zeta_i=\frac{P_iS_i(D)}{u_i^2\tau'(u_i)^2},\qquad
           \omega_i=\frac{rP_i V_i(D)}{u_i^3\tau'(u_i)^3},\qquad
           w_i=\frac{\tau'(u_i)}{r^2}.
\tag{2}
\end{equation}
Indeed in original units the logarithmic derivatives of the Hermite square factor at \(u_i,r\) are \(2/u_i+\tau''(u_i)/\tau'(u_i)\) and \(E_i/(rP_i)\), respectively, and the ratio of the square-factor values is \(r^2P_i^2/(u_i^2\tau'(u_i)^2)\). Substituting them in \(H_i(1)-\delta H_i'(1)\) and \(K_i(1)-\delta K_i'(1)\) in normalized units gives (2). Thus the marked equation \(\sum_i\zeta_i/(w_i\omega_i)=0\) gives the cubic
\begin{equation}
                    M(D)\coloneqq
             \sum_i u_i S_i(D)\prod_{j\ne i}V_j(D)=0 .
\tag{3}
\end{equation}
All denominators in that derivation are actual nonzero values.

For the first-adjoint equation single out \(u=u_i\), and use \(a,b\) for the other two **original** early labels. Define
\begin{equation}
\begin{split}
 \widehat A_j&\coloneqq\int_0^1x^{j+1}\tau(rx)\,dx,\qquad
 \widehat\Gamma\coloneqq \widehat A_0\widehat A_2-\widehat A_1^2,\\
 \widehat\ell(x)&\coloneqq(\widehat A_2-\widehat A_1)
                             -(\widehat A_1-\widehat A_0)x,\qquad
 \widehat L_c\coloneqq r(\widehat A_2-\widehat A_1)
                              -u(\widehat A_1-\widehat A_0),\\
 \widehat\Delta(D)&\coloneqq r\widehat\Gamma-D\tau(r)\widehat\ell(1),\\
 \widehat S_c&\coloneqq\int_0^1
                \widehat\ell(x)x(x-1)(rx-a)(rx-b)\,dx .
\end{split}
\tag{4}
\end{equation}
The normalized \(\ell_0(c),\Delta,S_c,G(1)\) are respectively
\(\widehat L_c/r^4,\widehat\Delta/r^7,
\widehat S_c/[rP_u(u)],\tau(r)/r^3\), where \(P_u(t)=t(t-r)(t-a)(t-b)\). For \(\Delta\), use that the normalized moment entries \(B_j=(r\widehat A_j-D\tau(r))/r^4\) give a determinant with its \(D^2\) term cancelling. In the normalized cubic of the analytic theorem substitute these expressions and (2). Multiply by \(r^9 u^2\tau'(u)^2 P_u(u)\) and cancel \(P_iP_u(u)\), both nonzero at the actual role. The last sign uses \((r-u)u^2\tau'(u)^2=-P_u(u)u\tau'(u)\). The resulting cubic is
\begin{equation}
 F(D)\coloneqq r S_i(D)\widehat\Delta(D)(D+u-r)
          +D^2\tau(r)S_i(D)\widehat L_c
          +D^2 r^3 u\tau'(u)\widehat S_c=0 .
\tag{5}
\end{equation}
For a genuine tableau also \(D\,\widehat\Delta(D)\, S_i(D)\prod_j V_j(D)\ne0\). These are respectively the nonzero weighted fourth diagonal, the earned moment determinant, the actual tap \(z=\zeta_c\), and the paid Hermite normals. The bare padded resultant below does **not** divide out a common root just because it occurs at a bad guard in one residue.

## 2. Candidate norm and degree (only if nonzero)

Both polynomials have \(D\)-degree at most three. They are homogeneous of total degrees \(17\) for \(M\) and \(13\) for \(F\), with a fixed rational integral denominator using only the moment denominators through seven. The individual bounds are useful:
* In (1) \(u_i S_i(D)\) and \(V_i(D)\) have \(r\)-coefficient degrees at most \(4-j\) for the coefficient of \(D^j\), \(j=0,1\). Thus \(M\)'s \(D^j\) coefficient has \(r\)-degree at most \(12-j\). In each earlier label the degree of \(M\) is at most six: the factor \(u_iS_i\) has degree at most two in its own label and one in another, while \(V_i\) has at most three in its own and two in another.
* In (5), \(\widehat A_j\) has \(r\)-degree at most three, and is separately affine in the three earlier labels; \(\widehat S_c\) has \(r\)-degree at most five. Using (1), (4) in (5) gives \(r\)-coefficient degree at most \(13-j\) in \(D^j\). Its degree in the selected \(u\) is at most four, and in either other early label at most three: \(\widehat\Delta\) has separate degrees at most two, \(S_i\) at most one, \(\widehat L_c\) degree two in \(u\) and one in the other labels, and \(u\tau'(u)\widehat S_c\) degree at most four in \(u\) and three in the other labels.

Take the padded degree-\((3,3)\) Sylvester determinant in \(D\). Each monomial uses three coefficients from each cubic and total weight nine when a \(D^j\)-coefficient is given weight \(j\). Thus its endpoint degree is at most \(3(12+13)-9=66\); separate early degrees are at most \(30\) in \(u\) and \(27\) in each other label. A real candidate has a common finite root of (3), (5), so this padded determinant is zero even with degree loss.

Multiply over the \(420\) roles with two distinguished roots \(r,u\) and an unordered pair of other early roots. Fixed denominators can be cleared by powers of \(420\); the product is symmetric in the seven roots and hence a polynomial over \(\mathbb Z[1/(420\cdot6435)]\) in \(\theta\). At infinity in \(\theta\) only one root is \(O(\theta)\); the other six approach simple roots of \(J_6\). The unbounded root occurs as \(r\) in \(60\) roles, as \(u\) in \(60\), or as an unordered early member in \(120\). The degree is therefore at most
\[
                          60(66+30)+120(27)=9000 .
\]
This cap by itself does not certify nonvanishing or a unit leading coefficient.

## 3. Exact proposed pass and stopping conditions

At \(\theta=0\) modulo \(19\) the seven proper roots of \(J_7\) over the cubic field are from irreducible degrees \(1,3,3\); the script checks this and checks separate nonzero simple roots. This is one good root-grid specialization, not an assumption about a place of an actual tableau. There are no norm samples at other \(\theta\), and no norm-factor arithmetic.

Standard evaluates the two homogeneous cubics and the padded \(6\times6\) Sylvester determinant. Direct instead computes the calibrated marked equation and first-adjoint cubic in normalized coordinates with formal \(\delta=D/r\); it checks exact agreement after the unit factors of (2), (4), (5). It uses a finite gcd and the padded infinity rule to decide nonvanishing. A padded determinant is nonzero exactly when the two polynomials have no finite common zero **and** at least one leading cubic coefficient is nonzero. This handles constant inputs as well; an identically zero input gives a zero determinant. Both modes cover all 420 roles and report the degree pairs, finite gcd degrees, actual-guard and non-guard common factors separately, and the all-zero leading-coefficient infinity tally.

If every raw determinant is nonzero, the specialization makes the symmetric product nonzero, so it is a genuine common finite necessary parameter polynomial of the stated degree cap for this chart. Otherwise a finite common factor contained in guard zeros is **not** counted as a success; an infinity root is not a finite tableau, but also invalidates this raw resultant witness. The transcript records those separately without choosing a second parameter or prime. Either outcome stops at the audited source budget: one cubic field, 420 polynomial pairs of degree at most three, at most 420 small Sylvester eliminations and fixed-degree guard gcds, capped at 12 seconds per mode. No larger norm project is authorized from this draft alone.

~~~sh
sha256sum -c SHA256SUMS
bash preflight.sh
bash preflight.sh direct
~~~

## 4. Recorded outcome

The normal and direct checks both match `expected.txt`: all 420 cubic pairs
have full degree, finite gcd degree zero, and nonzero padded determinant. There
are zero common-infinity roles, zero finite guard-only common factors, and zero
identically zero specialized guards.

Consequently the raw symmetric product of the padded determinants is a **nonzero
necessary polynomial of degree at most 9000** for the scalar parameter in this
specific real chart. This controls a finite candidate locus, not its computation
or exclusion. The single specialization gives no unit leading coefficient for
that product, no assertion that an actual parameter is integral above 19, and no
claim about saturating guard loci or about another tableau chart.
