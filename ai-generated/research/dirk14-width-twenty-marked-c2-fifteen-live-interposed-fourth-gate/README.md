# The interposed two-pool branch has an exact third/fourth dirty-row algebraic gate

**Scope.** Use the [actual two-pool interposed shape](../dirk14-width-twenty-marked-c2-fifteen-live-rank-three-sparse-refinement/README.md#2-interposed-two-labels-the-first-two-dirty-rows-must-distinguish-both-genuine-grade-six-heads) in the real marked width-20 \(C(2)\), fifteen-label fifth-rank-three chart. Normalize the first proper dirty clock \(a=1\); the first proper ghost has clock \(r=7/8\), its only repeat is the interposed fourth ghost with diagonal \(-1/8\), and the other two ghost clocks \(u,v\) are the roots of \(x^2-6x/5+3/10\). Denote the next three proper dirty clocks by \(b,c,d\) in true chronology. This packet works in the **regular** comparison where \(c,d\) do not reuse \(u,v\) and the third-head linear calibration has its nonzero coefficient. It proves a nonzero exact algebraic necessary locus for \((b,c,w_b/w_a)\), not emptiness of that locus, of the polar comparisons, or of width 20.

## 1. Exact reconstruction through the third dirty row

Write \(p=x(x-u)(x-v)\), \(I=Jp,\ H=JI\), and \(\boldsymbol\rho=A\mathbf c^{\odot5}-\mathbf c^{\odot6}/6\), \(\boldsymbol\rho_6=A\mathbf c^{\odot6}-\mathbf c^{\odot7}/7\). Keep the actual second grade-six generator \(\mathbf W=A(C\mathbf k)/\kappa\) of the pinned endpoint. At a dirty row let \(U,V\) be its two literal taps to \(u,v\), and set \(\Omega=I(u)U+I(v)V\). The two \(r\)-column taps cancel for scalar profiles. They do not cancel on \(\mathbf k\): the repeated \(\mathbf k\) values differ by \(-\kappa\ell(I)\), and \(A\mathbf k\) is zero on all dirty rows. Therefore the true tap to the fourth ghost is \(\Omega/\ell(I)\). Its actual column lies in \(A F_6\), so \(\Omega\) is in the dirty band \(\mathbf w\mathcal P_2\); its quadratic coefficient is nonzero by the actual last-ghost feed. Also \(\rho_6\in\mathbf w\mathcal P_2\) on the dirty rows. Use \(T\) for the original principal dirty array; no ordinary order is asserted for it.

For any scalar \(f\) of degree at most six the physical scalar law on a dirty row at \(y\) is
\[
       (Tf)(y)+U f(u)+V f(v)
                  =(Jf)(y)+[x^5]f\,\rho(y)+[x^6]f\,\rho_6(y).
\]
The true scalar primitive is exact through degree four there, and the two terms on the right account for the only missing monomial data. In particular
\[
          \Omega=H-TI,\qquad
          W=J[xI]+\rho/4-r\Omega-T[xI].
\]
This uses the physical \(W\)-donor values \((u-r)I(u),(v-r)I(v)\), not assigned heights. The known scalar law determines the proper dirty taps from the triangular inputs \(p,x(x-1)(x-u)(x-v),\,p(x-1)(x-b),\ldots\), since the two omitted donors vanish on every multiple of \(p\). The omitted origin value is zero on all these probes and all the heads.

Normalize \(w_a=1\). With \(k=w_b\ne0\), the true affine multipliers \(P_\rho,P_W\) on \(\rho,W\) are determined by the two earlier actual rows. At \(c\), through-five scalar quadrature on \(0,u,v,1,b,c\) has its single true parameter \(\rho(c)=w_c P_\rho(c)\). The equation \(W(c)=w_cP_W(c)\) is linear in \(w_c\); on its stated nonzero-coefficient branch it determines the third head and the actual proper dirty taps rationally from \(b,c,k\). Compute \(\rho_6(c)\) from their degree-six scalar read and the unique two ghost taps recovered from \(\Omega(c),W(c)\), which are independent combinations because \(u\ne v\) and \(I(u),I(v)\ne0\). In the same way all four actual quadratic multipliers \(P_\Omega,P_{\rho_6},P_{TW},P_{T\rho}\) are known from the first three distinct nonzero heads. The last two use the true \(F_6\) head vectors cleared on the four literal \(K\) axes; then their original \(A\)-images on dirty rows equal their \(T\)-images and are genuinely in \(F_7\).

## 2. A reduced quartic and an independent marked gate at the fourth

Let \(z\) be the proposed fourth proper dirty clock and \(h=w_d\). At this row the scalar quadrature is on the seven distinct labels \(0,u,v,1,b,c,z\), and is uniquely set by \(\rho(z)=h P_\rho(z)\) and \(\rho_6(z)=h P_{\rho_6}(z)\) in addition to its five exact lower reads. In particular both the proper dirty taps and the two ghost taps are affine in \(h\). Write
\[
 \begin{split}
 Q(z)&=(z-u)(z-v),\\
 A_0(z)+hB_0(z)&=Q(z)(\Omega(z)-hP_\Omega(z)),\\
 A_1(z)+hB_1(z)&=Q(z)(W(z)-hP_W(z)).
 \end{split}
\]
The right sides use the just-specified scalar quadrature. They are polynomials: a Lagrange weight at \(u\) or \(v\) integrates a degree-six polynomial with numerator \((x-z)N(x)/(x-u)\) or \((x-z)N(x)/(x-v)\), where \(N(x)=x(x-1)(x-b)(x-c)Q(x)\); its only variable denominator is \(u-z\) or \(v-z\). Consequently \(\deg A_i\le8,\ \deg B_0\le4,\ \deg B_1\le3\) and both \(A_i\) have the factor \(z^3\) by integrating \(x(x-z)\) times a constant-coefficient polynomial.

The scalar determinant \(A_1B_0-A_0B_1\) has the additional factors \((z-1)(z-b)(z-c)\): if the speculative clock is an old one, the donor weight expressions there evaluate to the real earlier weights by their true scalar read, with \(h\) equal to that earlier head. At \(u,v\) the two cleared rows are proportional because only that donor's residue survives and both target terms are multiplied by \(Q\); this adds the factor \(Q\). Thus a true new fourth clock must be a root of the **degree-at-most-four** polynomial
\[
    \frac{A_1 B_0-A_0 B_1}{z^3(z-1)(z-b)(z-c)Q(z)}.
\]
This division removes only the excluded labels. It does not divide by the new head or an affine slope.

An independent marked polynomial is obtained by multiplying the equation
\((T\mathbf W)(z)=hP_{TW}(z)\) by \(N(z)\), and then homogenizing in \(h\) to degree two and substituting the pair \((-A_0,B_0)\) for \((h,1)\). This necessary polynomial also covers the case \(A_0=B_0=0\), where it vanishes automatically; there is no implicit pivot division. The same construction works for \(\rho\). For the marked polynomial the degree in \(z\) is at most twenty: the numerator before the homogeneous substitution has coefficients of degrees at most \(12,8,3\) for \(h^0,h^1,h^2\), respectively. This follows from the proper dirty Lagrange weights (constant term of degree at most \(7+5\) after clearing \(N\), linear term of degree at most \(2+5\)), with the only self-input \(hP_W(z)\) contributing at most one further degree. The target term has degree at most eight. Substituting degrees \(8,4\) for \(A_0,B_0\) gives the bound.

At the exact specialization \((b,c,k)=(2,3,1)\) the third calibration gives \(w_c=-81/89\) and the reduced scalar polynomial is, up to nonzero scale,
\[
               40 z^4-255 z^3+546 z^2-729 z+810 .
\]
It has real roots in \((12/5,5/2)\) and \((17/5,7/2)\), so the scalar comparison alone does not exclude the fourth row there. Both actual marked polynomials separately have gcd one with this scalar quartic, by exact arithmetic. The scalar degree is the full four and the marked degree full twenty at this valid specialization; therefore the formal resultant is a *nonzero rational function* of the three initial parameters. Its vanishing is a necessary algebraic locus for every regular comparison, not an artifact of leading-degree drop or a numerical fit. Both marked equations remain available on that locus.

There is no claim that the common marked locus is empty. In particular the same regular equations, before imposing the real reference numerator and higher rows, admit a finite-field fixture at \(p=19\), \((b,c,k,d,w_c,w_d)=(14,15,16,16,10,18)\). This is an exact arithmetic boundary for these tests, not a characteristic-zero or real lift. Comparisons with \(c\) or \(d\) at either omitted donor, the third calibration polar case, and the higher true conditions remain separate obligations.

## Replay

Both exact modes check the degree-preserving coprimality fixture, the two real scalar roots, and the finite-field residual witness. The fast mode reconstructs actual proper dirty taps by the triangular multiples of \(p\), while direct mode uses the scalar Lagrange weights. No Lean-native or additional stage-count result is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
