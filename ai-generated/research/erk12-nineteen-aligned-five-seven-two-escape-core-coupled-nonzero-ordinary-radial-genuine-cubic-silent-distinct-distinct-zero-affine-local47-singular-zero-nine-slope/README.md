# The singular affine \(r\equiv9\) disc at zero reduced scale

Use the [paid regular zero-affine \(F\) chart](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md), with the genuine whole-middle identity and its original guards. This concerns an integral \(t,r\) with \((\bar t,\bar r)=(0,9)\), not the singular residue \((0,2)\) or any nonintegral \(r\). The primitive polynomial and matrix are exactly those of the [prior finite-jet proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-order-four-origin-disc/README.md). **Proposition.** Any true point in this disc has the slope and physical old-clock constraints below. The disc is not excluded. No full geometric or nonintegral chart is covered. The unrestricted real ERK12 interval remains **19–20**. Written exact necessary constraints with arithmetic replay, not native Lean.

A true point has \(F=0\) and \(\operatorname{rank}M=2\), and the true scale \(t\ne0\).

## 1. The first valuation direction is forced

Let \(b=-2/5\), so \(\bar b=9\), and write \(s=r-b\). At the exact auxiliary centre \((0,b)\) the constant and both first Taylor coefficients of \(F\) vanish, as does the constant matrix of \(M\); these are characteristic-zero identities, not assumptions of a smooth reduction. When \(s\ne0\) has smaller valuation than \(t\), divide \(M(t,b+s)\) by \(s\). The higher terms reduce to zero and the first reduced matrix has maximal minors \(11,43,11,43\). That would give rank three and is impossible. Thus \(v(t)\le v(s)\) and \(z=s/t\) is integral, taking \(z=0\) if \(s=0\).

The first finite matrix pencil for \(M/t\) at \(\bar t=0\) has maximal minors with gcd \(z^3+37z^2+2z+3\). The quadratic pencil for \(F/t^2\) there is \(31z^2+31z+17\). Their gcd is \(z+28\). Consequently any true point in this disc must satisfy
\[
                       \overline{(r+2/5)/t}=19.
\]
This applies over all residue extensions, and shows in particular that \(v(t)=v(r+2/5)\). The two scaled polynomials come from the exact vanishing orders at the centre, so neither comparison treats a merely vanishing residue coefficient as an exact zero.


## 2. The exact lift gives no minor obstruction through order six

The substitutions
\begin{equation}
   F^\#(t,z)\coloneqq t^{-2}F(t,-2/5+tz),\qquad
   M^\#(t,z)\coloneqq t^{-1}M(t,-2/5+tz)
\end{equation}
are integral polynomials at 47 by the exact identities in §1. The first polynomial at \(t=0\) factors in characteristic zero as a nonzero constant times \((55z-28)(33z-16)\). The former has residue root \(27\), already excluded by the matrix pencil. The surviving exact centre is \(z=16/33\), reducing to 19, and its \(F^\#_z\) is a unit. All four first maximal minors of \(M^\#\) vanish exactly at this centre.

Use that derivative to solve the finite implicit polynomial \(\sigma(t)\) through degree six over \(\mathbb Q\) at \(z=16/33\). Its residues, starting with the constant coefficient, are \(19,15,30,38,13,36,31\). The replay computes this lift exactly and checks that every maximal minor of \(M^\#(t,\sigma(t))\) is zero modulo \(t^7\) **in characteristic zero**. The actual \(z-\sigma(t)\) is in \(t^7\) times the valuation ring by the unit divided difference and \(F^\#(t,z)=0\). This supplies a necessary finite lift, not a rank contradiction. No conclusion is drawn about higher coefficients or about existence of a physical tableau from the vanishing through degree six.

## 3. Interpret the same slope on the two physical old pairs

Use the [old-clock map](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-evaluated-leader-drop-old-clock-map/README.md). The rational functions in that calculation are regular at the auxiliary centre after the exact \(t\) cancellation in the secant. In particular \(Q(2)/t\) is a unit with residue 36. The exact equality \(e(0,-2/5)=4\) and the already proved \((r+2/5)/t\) integral give \(e-4\in t{\cal O}\), where \({\cal O}\) is the valuation ring.

Adjoin a square root \(\rho\) of the nonzero \(t\) in a valued extension. The two actual harmonic offsets from \(2\), divided by \(\rho\), satisfy the monic integral quadratic
\[
   U^2+\frac{4-e}{\rho}U+\frac{Q(2)}{t}=0 .
\]
Its reduction is \(U^2+36\): both roots have square \(11\), are nonzero and are distinct in a residue extension. The two physical harmonic offsets therefore each have valuation \(v(t)/2\). No real square-root assumption is needed for this valuation argument.

For the true late root \(X_L\) near \(2\), \(\mathcal T(2)=\pi Q(2)/j\), and the other late root has residue \(29\). Thus \((X_L-2)/t\) has residue \(35\); its exact first coefficient on the auxiliary path \(r=-2/5+(16/33)t\) is \(-20/33\). For \(h=Z_*/X=\zeta+(\gamma/4-2\zeta)/X\), the exact secant formula on that path and \(X=2-(20/33)t\) has zero constant term and
\[
 \left.\frac{h(t,-2/5+(16/33)t,\,2-(20/33)t)}{t}\right|_{t=0}
                           =\frac{215}{33}.
\]
The replay checks the identity after the exact cancellation in \(\zeta\). Both actual coordinate differences from the auxiliary paths, divided by \(t\), reduce to zero, by the first slope condition and the actual late root calculation. A polynomial divided difference, or its rational version with the paid unit denominators, transfers the same residue of \(h/t\) to the true late clock. It is \(35\), a unit. No division by the former vanishing residue of \(h\) is used.

As \(Q(X_L)-Q(2)=(X_L-2)(X_L+2-e)\) belongs to \(t^2{\cal O}\), the true safe secant gives \(V-f=(X_L-1)Q(X_L)/h\) integral with residue \(36/35=-3\), and \(f(X_L)\) reduces to zero. The original marker has \(\bar P=-4/3,\bar m=1/3\) there. Hence the actual late label near 2 has
\[
          \bar V=-3,\qquad \bar W=-1/3,\qquad
          \overline{\Delta/t}=45 \ne0,\quad
          \Delta=\tfrac54(X_L-2)(V-f).
\]
Thus its rebate has valuation \(v(t)\), rather than the \(2v(t)\) of the other simple-harmonic residue cells. The original unweighted late tap, the actual eleventh system, and the full singular disc remain unresolved by this calculation.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    timeout 145s python -B replay.py | diff -u replay.expected.txt -
