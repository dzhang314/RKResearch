# Singular \((32,17)\): the old pole does not force a tenth-clock pole

**Proposition.** Take a true real nineteen-stage tableau in the paid regular zero-affine \(F\) chart of the [exact resultant proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md), at a place over 47 where \(t,r\) are integral and have residues \(32,17\). The true old late clocks have one integral clock reducing to \(1\) and one pole clock. Nevertheless the true tenth clock, its head, and the two square calibration coefficients are integral. If \(Y\) denotes the tenth residue, then
\[
   Y^2+23Y+11=0,\qquad
   \overline{V}_{10}=16Y+3,\qquad
   (\bar k,\bar u_{\mathrm{sq}})=(22Y+11,\,22-Y).
\]
The head at the earlier integral late clock is integral and its residue is \(1\) or \(10Y-10\). These are necessary conditions only. Since the tenth clock is rational in \(t,r\) in this paid chart, its irreducible quadratic residue requires the residue field of that coefficient field to contain \(\mathbb F_{47^2}\). The integral coordinate residues \(32,17\) alone do not force its residue field to be \(\mathbb F_{47}\). This proof does not exclude the whole disc or improve the unrestricted real ERK12 bound **19–20**. It is a written exact argument with arithmetic replay, not native Lean.

## 1. Cancel the old pole before taking the actual tenth polynomial

Use the definitions in the [generic finite-scale proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/README.md#1-obtain-a-safe-head-formula-before-using-any-square). In particular \(Q=X^2-eX+j\), \(\xi=(e-2)/j\), \(\gamma=20-8e+3j\); the pre-division old late product is \(\pi=ar(\gamma/4-2\zeta)/(D_X-a\zeta)\), with \(D_X\) the linear coefficient in \(D\). Write
\begin{equation}
    \beta\coloneqq\gamma/4-2\zeta,\qquad
    \epsilon\coloneqq\pi^{-1},\qquad
    E\coloneqq 2\zeta-\tfrac23\chi-3e+\tfrac32 j+\tfrac{14}3,\qquad
    \chi\coloneqq1-\tfrac32j\epsilon .
\end{equation}
The original secant inversions for \(D_5(2t)\), \(f(r)\), \(a,r,j\), and \(1-2\xi\) all have unit denominators here. In residue \(a=39,\ e=29,\ j=27,\ Q(2)=20,\ \xi=1,\ \zeta=26,\ \beta=21\). Thus \(ar\beta\) is a unit with residue 11 while \(D_X-a\zeta\) reduces to zero. The actual two quantities are nonzero by the paid guard. It follows that \(\epsilon\) is nonzero of positive valuation, and \(E\) is a unit with residue 33. The true \(\ell_+=Q(2)/E\) has residue 12.

Reciprocate the actual late quadratic \(\mathcal T=X^2-(2+\xi\pi)X+\pi\). The reciprocals of its two actual nonzero roots satisfy the monic integral equation \(w^2-(2\epsilon+\xi)w+\epsilon=0\), reducing to \(w(w-1)=0\). The two residues must be different by the coefficient of \(w\), so the corresponding physical label \(X_{\mathrm{p}}\) with \(\bar w=0\) has a pole, while the other is integral with residue \(1\). Nothing here assigns which of the two earlier stages has which numerical behavior. Because their product in the reciprocal coordinate is \(\epsilon\), the pole's precise valuation is \(-v(\epsilon)\).

In the original notation for the tenth polynomial \(B_{10}=3jE_p+\pi L_c L_B\), the apparent pole cancels **exactly**:
\begin{equation}
       L_B=\frac{a\epsilon}{E}\big[(4r\beta-2j)X+2jr\big].
\end{equation}
Indeed \(L_B\) is the quotient by the monic \(\mathcal T\) of the cubic
\[
 N_B=4\ell_+X^2D/Q(2)-\big[2X(X-2)+12\ell_+K_V\big]a(X-r).
\]
Use the secant identities \(D_X=a(\zeta+r\beta\epsilon)\) and \(D(2)=-ar(1-2\xi)\zeta-a\gamma(\xi r-1)/4\). After multiplying \(N_B\) by \(E/a\), its cubic coefficient is \(\epsilon(4r\beta-2j)\), and its quadratic coefficient plus \((2+\xi/\epsilon)\) times the cubic coefficient is \(2jr\epsilon\). These exact identities give the displayed quotient without deciding a leading cancellation from reduced coefficients. Thus \(E B_{10}\) is an integral polynomial of degree at most two by the original formulas, with reduction \(38X^2+28X+42\). Its unit leader proves integrality of the true tenth. The monic reduction \(Y^2+23Y+11\) is irreducible, and all the following computations are in its full quadratic field, not a rational clock assignment.

The original head equations are not reduced through the pole. With \(S=(X-1)Q\) and \(J=Sa(X-r)\), the exact rescaling gives \(\epsilon D_g=3j\epsilon\mathcal T+DL_c\) and \(\epsilon H_g=f(\epsilon D_g)+L_c J\). These use the integral polynomial \(\epsilon\mathcal T\). At the actual \(X_{10}\) the reduced head denominator is \(16Y-22\ne0\) in the tenth field. Thus the original solve gives \(V_{10},W_{10}\) integral, with \(\bar V_{10}=16Y+3\) and \(\bar W_{10}=3Y-3\). No assertion about an individual old tap being integral follows.

## 2. Use one scaled true old square and the actual tenth square

For the true old pole clock use the safe second secant \(V=f+XS/Z_*\), \(Z_*/X=\zeta+\beta/X\), rather than assigning an affine residue to \(X_{\mathrm p}\). Here \(Z_*/X_{\mathrm p}\) is a unit with residue 26. Then \(V/X_{\mathrm p}^3\) is integral with residue \(1/\bar\zeta-1=37\). Since \(W=P-mV\) with \(P,m\) of degrees five and two, \(W/X_{\mathrm p}^5\) is integral with residue 14. Neither of these conclusions states that the original unscaled heads are bounded.

The actual original square at all relevant rows is
\[
    V^2-R_0V=k(R_1V-\tfrac32XW)
           +u_{\mathrm{sq}}\big[R_2V+(X-2)W\big].
\]
Divide the **true pole row** by \(X_{\mathrm p}^6\). Each coefficient and right-hand side is integral by the preceding recovered ratios and the actual degree bounds on \(R_0,R_1,R_2\). Its two reduced coefficients are \(43,6\), and its right-hand side is 41. Do not reduce \(k,u_{\mathrm{sq}}\) before this step. The true tenth square with its own recovered \(V_{10},W_{10}\) has integral coefficients. The two original equations, one scaled and one unscaled, have reduced determinant \(-22\) in the full quadratic tenth field, and solve to the two stated residues. By the unit determinant this earns integrality of the actual \(k,u_{\mathrm{sq}}\). It does not require a unit determinant of the two unscaled old equations.

At the integral old late clock all coefficients of the original monic square in \(V\) are now integral, after substituting \(W=P-mV\); this pays its actual head without dividing the old secant at residue \(1\). The reduced head polynomial is \((V-1)(V-(10Y-10))\) and these are distinct since \(Y\notin\mathbb F_{47}\). Neither asserted residue is an identification of this old clock with the original literal label \(1\).

**First remaining step.** The original eleventh lower rows still need a primitive normalization of the inputs from the old pole, retaining their two genuine weighted-moment coefficients and the rebate from the actual tenth. No unit eleventh leading coefficient or actual grade-seven calibration rank is proved here. In particular the local disc is still open; the reciprocal-root and square calculations do not provide an exclusion.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    timeout 20s python -B replay.py | diff -u replay.expected.txt -
