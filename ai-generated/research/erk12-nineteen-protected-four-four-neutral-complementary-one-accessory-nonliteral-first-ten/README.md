# The nonliteral one-accessory case must put its first positive honest score at physical ten

**Theorem.** In the original real nineteen-stage strictly explicit protected neutral complementary four/four chart, the [remaining genuinely nonliteral one-accessory case](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-nonliteral-first-eleven/README.md) has first positive honest score \(a\) at original physical **10**, not 11. We use only fixed honest-clock calculations and the true graded forward spaces. This does not exclude physical 10 or improve the unrestricted stage bound.

Assume the remaining first-eleven placement. After \(a\) there are four honest scores, one raw at the defective \(Q\)-clock \(q\), and two other raws at distinct reflections \(z,v\), different from all four subsequent honest reflections \(s_i\). As in the [previous reduction, equations (1)–(2)](../erk12-nineteen-protected-four-four-neutral-complementary-one-accessory-nonliteral-first-eleven/README.md), for any grade-six or grade-seven vector supported after \(a\) its honest \(q\)-value fixes its sole later \(q\)-raw value by the actual nonzero-coefficient row \(\ell\) on that fibre. The two entries contribute one effective signed weight \(H_q\ne0\) times its honest value. The other three effective weights \(H_i=h_i\) are nonzero, and the two raw weights are nonzero. This is a statement on vectors killed by \(\ell\), not on arbitrary echelon changes or higher grades.

Let \(B=\operatorname{diag}(s_i)\) on the four sites. Here \(N\) denotes the **transpose** of the four-by-four calibrated honest primitive, so a grade-six input supported strictly after \(a\), with zero terminal value and four honest reads \(\mathbf b\), has four honest advances \(N^\top\mathbf b\). The calibrated column from the grade-six indicator \(\mathbf e_a\) is denoted \(\mathbf k\); it is zero through \(a\), and has four nonzero honest reads. In the notation of that previous equation (1), our \(N_{ji}\) is their \(N_{ij}\) restricted to the four sites and our \(k_i\) is their \(N_{i1}\).

## The full two-raw input space fixes a finite eigenvalue problem

Define
\[
                \mu_i\coloneqq H_i(s_i-z)(s_i-v).
 \tag{1}
\]
All entries are nonzero. The four honest values attainable in grade six with zero inputs through \(a\) and at the terminal are precisely those orthogonal to \(\boldsymbol\mu\) and \(B\boldsymbol\mu\). Indeed the required \(q\)-raw read realizes the \(\ell\)-condition, and the other two raw signed values can cancel the degree-zero and degree-one moments since \(z\ne v\). Divide the remaining cubic by \((s-z)(s-v)\): the two orthogonality conditions are exactly the requirements on its linear quotient. On each such advance, the grade-seven signed moment with \((s-z)(s-v)\) consequently vanishes. Applying that same moment to \(A\mathbf e_a\) gives another independent known condition. Thus for two scalars \(\lambda,\eta\),
\[
        N\boldsymbol\mu=(\lambda I+\eta B)\boldsymbol\mu,
        \qquad \mathbf k^\top\boldsymbol\mu=0 .
 \tag{2}
\]

The monic-in-\(\lambda\) determinant \(D(\lambda,\eta)\) of the four-by-four pencil in (2) is quartic. Append the last row \(\mathbf k^\top\); all four maximal minors containing it vanish. Take each minor's determinant of multiplication in the free degree-four algebra in \(\lambda\) defined by \(D\). Existence of the same \(\lambda\) makes all four univariate norms vanish. For every honest order the norms have degrees \(9,9,9,9\) and their exact monic gcd \(g(\eta)\) has degree six. Accordingly any solution must lie over the fixed, explicitly presented algebra
\[
             \mathcal A\coloneqq K[\eta,\lambda]/(g(\eta),D(\lambda,\eta)),
 \tag{3}
\]
of rank 24 over the characteristic-zero Lobatto field \(K\). The symbol \(K\) here denotes the fixed number field, not the original invariant row line.

## The first physical successor gives an incompatible fourth-site test

If the first successor is a positive honest site \(i\), its advance is zero on the whole two-raw input space. The same is true of the honest \(q\) advance if this first successor is the sole \(q\)-raw: its own advance is zero and the grade-seven \(\ell\)-relation forces the honest advance to vanish. Hence \(N\mathbf e_i\in\operatorname{span}(\boldsymbol\mu,B\boldsymbol\mu)\). Its four fixed coordinates \(c_j\) are nonzero. Therefore \(\mu_j=c_j/(\alpha+\beta s_j)\) where this affine denominator is nonzero at the four sites. By (2), \((N\boldsymbol\mu)_j/\mu_j\) is affine on those sites. At constant denominator this fails a direct fixed check. Otherwise put the denominator in the form \(s-r\) up to scale; the two collinearity polynomials have unit gcd after excluding only the four forbidden poles \(r=s_i\). This holds for all four choices of \(i\).

There remains the case that the first successor is an exterior, say \(z\). Its advance is zero on those same selectors. Using \(s-v\) cancels the later exterior; the first exterior contributes nothing. Define \(\xi_i=\mu_i/(s_i-z)\). The resulting grade-seven signed moment gives
\[
             N\boldsymbol\xi\in\operatorname{span}
                            (\boldsymbol\mu,B\boldsymbol\mu).
 \tag{4}
\]
Thus \((N\boldsymbol\xi)_i/\mu_i\) must be affine in \(s_i\). Write \(h_i\) for the signed cofactors of the first three rows of the pencil (2), distinct from the true second-adjoint notation. On a solution these are proportional to \(\mu_i\) or all zero. The norm test below also verifies all four cofactors are units in (3). To clear denominators in (4), form the four polynomials
\[
 r_j(Z)\coloneqq
 \left(\prod_{i\ne j} h_i\right)
 \sum_i N_{ji}h_i\prod_{t\ne i}(Z-s_t).
 \tag{5}
\]
For \(Z=z\), their values are a common multiple of the four required affine values. The two ordinary collinearity equations on three of the four sites at a time give polynomials in \(Z\). Their cubic coefficients vanish on each solution by the eigenvalue equation (2), since the cubic coefficient in (5) is a common multiple of \((N\boldsymbol\mu)_j/\mu_j\). Therefore the polynomials formed from just their constant, linear and quadratic coefficients must share the root \(z\). Their quadratic Sylvester resultant must vanish, including if either leading coefficient drops. No physical exterior clock is specialized.

This resultant is a unit in (3). The certificate first computes \(g,D\) exactly in characteristic zero. At the good place \(479,\ \omega\mapsto44\), every fixed coefficient has defined reduction and both defining polynomials remain monic of the prescribed degrees. The two nested resultants compute the determinant of multiplication in the fixed free algebra (3); at all fifteen orientations that determinant has nonzero residue, for the obstruction (5) and each of the four cofactors. Hence the characteristic-zero determinants are nonzero. This reasoning also covers repeated roots in (3); it does not require reduction of a hypothetical real tableau. Both types of first successor to a physical eleven have been excluded.

Written proof with exact arithmetic replay, not a new Lean theorem. The 15 honest fixed orders represent all 120 by Galois symmetry.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
