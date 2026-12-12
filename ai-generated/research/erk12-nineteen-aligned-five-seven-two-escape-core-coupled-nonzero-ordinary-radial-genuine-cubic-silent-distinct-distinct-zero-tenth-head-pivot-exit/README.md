# Excluding the zero tenth head pivot on the regular \(F\) chart

**Theorem.** In the real nineteen-stage silent distinct/distinct genuinely coupled radial harmonic-cubic \(r\ne2\) **regular \(F\) chart** of the [finite-scale theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/README.md), the original first head pivot at the actual tenth clock satisfies \(D_g(X_{10})\ne0\). This closes the complementary pivot case left out by the \(D_g\)-paid first-eight resultant calculation. It is independent of the later grade-eight affine branch. Charts where the earlier projection to \(F\) or the fixed old-frame guards fail remain separate, and the unrestricted real ERK12 interval remains **19–20**. Written exact proof with arithmetic replay, not native Lean.

## 1. A zero pivot forces the true leftover harmonic label

Use the original \(D_g V=H_g,\ C_+V=H_+\) identities and the true tenth quadratic \(B_{10}\) in the finite-scale theorem. Thus \(H_g=fD_g+\pi L_c(X-1)Q J_1\), \(D_g=3j\mathcal T+\pi D L_c\), and \(J_1=a(X-r)\). If \(D_g(X_{10})=0\), the original equation also gives \(H_g(X_{10})=0\). The tenth is a genuinely fresh clock: \(X_{10}-1,Q(X_{10}),\mathcal T(X_{10})\) do not vanish, and \(\pi,j\ne0\) in the paid old frame. If \(L_c(X_{10})=0\), the first pivot would equal \(3j\mathcal T(X_{10})\ne0\), contradiction. Consequently \(J_1(X_{10})=0\), so the actual \(X_{10}=r\).

At \(r\) the second head identity has
\[
    H_+(r)-f(r) C_+(r)
       =(r-1)Q(r)\frac{4\ell_+r^2}{Q(2)} \ne 0 .
\]
Here \(r\ne0\) by the constant term of the true harmonic polynomial, \(r\ne1\) and \(Q(r)\ne0\) because it is an allowed new tenth clock, and the paid \(\ell_+,Q(2)\) are nonzero. Thus \(C_+(r)\ne0\) for the actual tenth. This proves the alternative pivot is valid without assuming any reduction is good. The exact square at that stage, cleared with this pivot, gives
\[
         H_+(r)^2-H_+(r)C_+(r)\mathcal R(r)
                   -q(r)C_+(r)\big(P(r)C_+(r)-m(r)H_+(r)\big)=0 .
\]
The two checkable projections below use necessary numerators of this equation and \(B_{10}(r)=0\), together with the original \(F=0\). The old-fibre and square parameters are the genuine regular \(F\) ones, including the safe old head from its two secants; nothing here divides by its potentially occupied old \(D\)-pole. A reduced rational expression from a convenient symbolic formula has the same necessary numerator if it agrees with a genuine safe representation: cross-multiplication with the latter's nonzero denominator proves this at an actual solution.

## 2. Small exact field reductions

The numerator of \(B_{10}(r)\) factors into \(r-2\), a factor of bidegree \((4,1)\) dividing the numerator of \(\pi\), and a factor \(G\) of bidegree \((13,3)\). The first two are physically forbidden by \(r\ne2\) and the paid nonzero late product. Thus \(G(t,r)=0\); no factor of a merely reduced residue is being treated as an actual guard. Let \(S\) be the necessary numerator of the squared second-pivot expression at \(r\). Taking the two exact \(r\)-resultants of \(G\) with \(S\) and with \(F\) gives degrees 451 and 688 in \(t\). Their gcd has degree 335 and irreducible factors, up to nonzero constants,
\[
  t,\quad Q_t=528t^4-528t^3+180t^2-24t+1,\quad
  L_t=1584t^4-1320t^3+360t^2-36t+1,\quad F_{187}.
\]
Here \(F_{187}\) is irreducible of degree 187; the exact replay constructs it from the displayed small resultants. The first factor is invalid. The second would put the unavailable label 2 among the true harmonic roots, since the exact harmonic polynomial satisfies \(H(2)=-80tQ_t\); its two earlier physical roots avoid 2 and its remaining root \(r\ne2\). Thus only the two indicated number fields require testing.

For \(L_t\), in the abstract field \(\mathbb Q[t]/(L_t)\) each of \(G,F,S\) is **exactly** divisible by \(r\); this is checked by their constant terms, not inferred from a residue. At the simple place \(17,t=15\), the cubic \(G\) has unit leader and the reduced common \(r\)-gcd is degree one. The genuine characteristic-zero monic common gcd has degree at most one: it is a monic divisor of the unit-led integral cubic at this place, and its reduction keeps its degree and divides all three reduced polynomials. To see integrality of the monic divisor, apply the unit-led root bound to the roots of the cubic and use their elementary symmetric functions in the valuation ring. Reduction of divisibility follows from monic division; it needs no unit leader from the other two polynomials. Together with the genuine factor \(r\), this forces \(r=0\) exactly and contradicts the harmonic constant term. The residue is used only to bound the degree; the genuine common factor gives the literal equality.

For \(F_{187}\), choose the abstract simple place \(13,t=9\); its degree-187 leader is a unit there and the replay checks both the residue and simplicity. The cubic \(G\) has full unit degree in \(r\), so the true \(r\) is integral and the common reduced \(r\)-gcd gives its only possible residue \(8\). The corresponding original tenth, which is actually \(r\), has a unit genuine three-row subsystem among the original four compensated lower equations; we allow any such subsystem rather than invert the failed \(D_g\). Its head and taps are consequently integral and are obtained from that original system. All original earlier head and model denominators are checked at this residue, as are the old labels and the new eleventh quartic's leading degree. Thus the two true eleventh/twelfth clocks are integral. The [unordered pair projection](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-unordered-root-pair-projection/README.md) now has both compound scalars nonzero (both are 10 modulo 13), excluding the genuine pair. No assumption on the later affine quotient is involved.

These abstract places cover all real conjugates of each irreducible field: identify the abstract field with the one generated by the actual real \(t\), transport the chosen place, and extend it to the finite field of the actual model parameters and necessary clocks. The argument only requires algebraicity of those projected coordinates, not of any unused tableau entries. Neither conclusion extends to nonregular old-frame branches where \(F=0\) is not available.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
