# A zero reduced square forces a zero reduced ordinary affine

**Proposition.** Work in the same paid rank-two, unit, off-filled chart as the [six-row common-scale recovery](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-unit-marker-rank-two-six-singleton-quartic-recovery/README.md). Assume that recovery has a unit minor, the head pair \(H^*,I^*\) it recovers is used on its common scale, and the true ordinary coefficients \(\mathcal S,q,P\) are integral. Let \(N=H^{*2}-\mathcal S H^*I^*-qPI^{*2}\) be the genuine cleared square. Then
\[
           \bar N=0
              \quad\Longleftrightarrow\quad
           \bar q=0\ \text{ and }\ \bar H^*=\bar{\mathcal S}\bar I^* .
\]
In particular a *nonzero reduction* of \(q\) pays the nonzero \(N\) test without a further primitive normalization. The original characteristic-zero assumption \(q\ne0\) alone does not do so.

Let \(k\) be the residue field and let \(D_t=D(tX)\) with \(D=D_5/132\). The head recovered from the common \(M\) scale satisfies \(\gcd(\bar H^*,\bar D_t)=1\), because its actual recovered remainder represents the given primitive unit marker remainder up to a unit. Thus \(\bar H^*\ne0\), and if \(\bar I^*=0\), then \(\bar N=\bar H^{*2}\ne0\).

If \(\bar N=0\), take the rational function \(V=\bar H^*/\bar I^*\) over \(k(X)\). It satisfies the polynomial monic equation \(V^2-\bar{\mathcal S}V-\bar q\bar P=0\) over \(k[X]\) **after** the common-scale recovery and coefficient integrality have been earned. A rational root of such a monic equation is a polynomial: on writing the fraction in lowest terms, its denominator divides the square of its coprime numerator. Its degree is at most three, since \(\deg\bar{\mathcal S}\le3\), \(\deg(\bar q\bar P)\le6\), and a larger degree would make \(V^2\) the unique highest-degree term. Also \(V\) is a unit modulo \(\bar D_t\) because \(\bar H^*=V\bar I^*\) is. Since \(\bar P\) is a nonzero scalar times the degree-five polynomial \(\bar D_t\), reduction of \(V(V-\bar{\mathcal S})=\bar q\bar P\) modulo \(\bar D_t\) gives \(\bar D_t\mid V-\bar{\mathcal S}\). The difference has degree at most three, so \(V=\bar{\mathcal S}\) and \(\bar q=0\). Conversely these two identities give \(\bar N=0\) directly. This argument neither makes separately primitive head coefficients nor declares the zero reduction of the genuine quartic an exact zero.

## An independent sufficient unit test for \(\bar q\ne0\)

On the same local chart assume the following additional **actual** integrality and unit conditions, independently checkable by the [canonical generic rational formulas](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/README.md) and [original late head model](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection/README.md#1-work-over-the-curve-without-choosing-an-order-for-either-old-pair):
1. \(\mathcal R_1,\mathcal R_2,m\) are integral; \(Q(2)\) is a unit, so \(\mathcal R_0=f-4(X-1)Q/Q(2)\) is integral. For example the stated \(\mathcal R_j\) formulas use unit constants and \(Q(2)\), with the exact monic \(X-2\) division in \(\mathcal R_1\).
2. \(Q,\mathcal T=X^2-(2+\xi\pi)X+\pi\) are the true integral monic old quadratics and the genuine late head \(V_{\mathcal T}\) and safe secant \(Z_{\mathrm{sec}}=\zeta(X-2)+\gamma/4\) are units in the reduced \(\mathcal T\) quotient. The same is true of \((X-1)Q\) there. These checks are norms or gcds, not checks of separation of approximate clocks.
3. The actual \(a,r,\zeta,\gamma\) and late leader \(\ell\) are integral, with \(\ell\) a unit. Keep the true identity \(\ell\pi=ar(\gamma/4-2\zeta)\). In particular this does not infer \(\ell\) is a unit from its characteristic-zero nonvanishing.

Indeed \(q=-3k_{\rm sq}X/2+u_{\rm sq}(X-2)\); integrality of \(q\) gives integrality of these two square coefficients by the invertible affine coefficient map, and \(\bar q=0\) forces both reductions zero. Thus \(\bar{\mathcal S}=\bar{\mathcal R}_0\). The true square vanishes on the two genuinely distinct old late roots and therefore modulo their true monic \(\mathcal T\). Reduce and use the unit late head to obtain \(\bar V_{\mathcal T}=\bar{\mathcal R}_0\) in that quotient. Comparing the original second-secant head
\[
            V_{\mathcal T}
               =f+X(X-1)Q\, Z_{\mathrm{sec}}^{-1}\pmod{\mathcal T}
\]
with \(\mathcal R_0\), use the checked units to obtain \(\bar Z_{\mathrm{sec}}=-\overline{Q(2)}X/4\) in the quotient. Both sides are affine and the reduced monic modulus has degree two, so this is an identity of polynomials. Its constant term gives \(\bar\gamma/4=2\bar\zeta\), hence the true late leader equation gives \(\bar\pi=0\). On the other hand the same affine identity and the secant unit force \(X\) to be a unit in that quotient, which implies \(\bar\pi\ne0\). This contradiction pays \(\bar q\ne0\) under the named guards. A late resident with zero reduced head, a nonunit \(\ell\), or any unearned coefficient integrality remains outside this additional criterion.

Source only. The recovered quartic or a failure of these sufficient guards is not a tableau. No residue calculation or new unrestricted bound is asserted.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
