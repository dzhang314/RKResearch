# Erratum and replacement proof for the forward-echo two-raw case

**Scope.** This replaces the final two-raw hull argument in §2 of the [origin nonzero-cubic chronology and pair proof](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-dense-origin-nonzero-cubic-chronology-and-pair/README.md); it does not change that pinned packet's bytes. The old filter \(U(U-2)(U-z)\) did not kill the raw third-stage read at \(U=1\). The corrected marker gcd is not an obstruction. The replacement uses two new original stage-10 equations and excludes the missing case. No unrestricted ERK12 bound is changed.

## 1. Corrected hull with the literal-origin contribution

Retain the exact original-tableau hypotheses of the two-raw case under discussion: the dense shared-origin nonzero cubic, forward7 clean echo, \(c_8\ne0\), both physical8 and 9 raw cubic, and no first middle pair. The exact commutator proof gives \(A_{98}=0\). The actual left-kernel row of the once-advanced middle pairing is supported, on positions 8–12, only on physical8 and 9. It vanishes on the suffix from 13 onward. Its genuine grade-five model in original coordinates is the polynomial \(\psi\) of the preceding proof. The two signed moments there remain valid because they use \(g\odot v\) moments through all raw sites, not the disputed hull filter. They restrict \(t\) to one irreducible degree-43 field and determine, at its simple good place above 23, the necessary residues
\[
                      t=21,\qquad z=21,\qquad\lambda=17 .
\]
Here \(t=c_3\), \(tz=c_6=c_7\), and \(\lambda\) parametrizes the true normalized cubic
\[
 \mathcal R(U)=U^2(2-U)-4(U-1)(U-z)/(2-z)+\lambda(U-1)(U-2)(U-z).
\]

Use instead \(P(U)=(U-1)(U-2)(U-z)\) with \(U=X/t\). This kills every nonzero prefix contribution: raw3 at 1, raw4 and clean5 at 2, raw6 and clean7 at \(z\). Literal2 is silent. Literal1 remains, with known actual row value \(\psi(0)/42\) by the genuine origin indicator and compensation. Thus define
\[
 m_j\coloneqq \int_0^1\psi(X)P(X/t)(X/t)^j\,dX
                    +\boldsymbol{1}_{j=0}\,2z\psi(0)/42,
                             \qquad 0\le j\le3 .
\]
The explicit addition subtracts the actual literal-origin atom, since \(P(0)=-2z\); the higher powers already kill it. These are genuine moments of a measure with at most the two actual raw middle atoms, with paid degrees at most six. At the indicated place they reduce to \(10,21,4,12\). The Hankel determinant \(m_0m_2-m_1^2\) is a unit, so there really are two atoms with nonzero weight and their normalized clock hull is determined by the two exact moment recurrences. Its residue is
\[
                       U^2+22U+4=(U-7)(U-17)\pmod{23}.
\]
The genuine raw marker evaluated on the hull now has gcd equal to the whole hull, rather than constant gcd. This explicitly accounts for the failed old obstruction.

The corrected hull is monic with coefficients integral at the place, so any actual roots are integral in any extension of that place. Since its reduction splits into two distinct simple roots, an actual ordered pair of raw clocks must reduce to either \((7,17)\) or \((17,7)\). Both are distinct from \(0,1,2,z\). This is an exhaustive lifting statement without assuming that either raw clock belongs to the degree-43 base field. There is no restriction on the numerical order of the two normalized clocks.

## 2. New original stage-10 equations

Write \(a=c_8/t,\ b=c_9/t\) in physical order. Both are genuine raw clocks and distinct from \(0,1,2,z\): first read is off origin by hypothesis, and the second could not be zero in characteristic zero because its residue is nonzero. The actual eighth and ninth rows have no tap between them, \(A_{98}=0\). Their only nonzero compensated scalar donor labels are \(1,2,z\). In the forward scale \(A_0=A/t,\ V=v/v_3,\ W=w/(t^2v_3)\), put \(J=D_5\), \(S=-3J(2t)/4\). The genuine raw profile is
\[
 W_{\rm raw}(X)=[J(tX)-\mathcal R(X)m(X)]/S ,
\]
where \(m\) is the actual quadratic determined by the earlier raw \(1,2,z\) reads. This uses the divided lower marker and is valid at an actual raw origin as well. At both \(a,b\) it has the same true value as the earlier \(K_2\)-zero formula. The replay checks this compatibility, not a nonexistent contradiction.

The genuine grade-six flag gives
\[
\begin{aligned}
 A_0\widehat Z^5&=Z^6/6+P_3(Z)V-K(Z)W/3,\\
 A_0(Z^2V)&=Q_3(Z)V+K(Z)W,\qquad
 A_0W=H_3(Z)V+L(Z)W .
\end{aligned}
\]
Here scalar monomials are corrected at literal2, the three pure multipliers \(P_3,Q_3,H_3\) are cubics, and the two affine pure multipliers \(K,L\) are calibrated at clean5 and echo7. Explicitly \(K(2)=3,\ K(z)=3(z^3-3z^2-3z+12)/(3z^2-15z+20)\), and \(L(X)=-(3z-8)(X-2)/(3z^2-15z+20)\). At echo7 the three scalar moments give the ordinary taps at \(1,2,z\); its two marked cubic moments give the \(2,z\) weighted taps once the clock-one read is fixed. These yield all three displayed calibration values by direct substitution, checked in the replay.

At raw3 and raw4, the normalized cubic multipliers have values respectively \((-1/6,0,0)\) and \((5/3,-1,0)\). At raw6 and raw8, true scalar moments recover the ordinary taps at their existing \(1,2,z\) donors (no tap to \(z\) at raw6); its two true marked cubic equations \(A_0V=(1-Z)V,\ A_0(ZV)=W+(1-Z)V\) determine the \(2,z\) weighted taps. Evaluating the actual three grade-six left sides gives the three remaining cubic interpolation values, using prior raw6 and raw8 at distinct \(z,a\). Both candidate assignments of \(a,b\) also satisfy the calibrated old raw9 checks at the chosen place; these are not the final obstruction.

If the prospective physical10 has normalized clock \(X\), its actual scalar donor labels lie among \(1,2,z,a,b\). Recover their five ordinary tap sums \(u_j\) from the first five true scalar moments, using the now calibrated first display for the fifth. At the singleton raw donor labels \(1,a,b\), their \(V\)-weighted tap sums are determined by these ordinary taps and the known actual raw values. Subtract them from each of the three true marked moments
\[
                         (1-X)V,\quad W+(1-X)V,\quad Q_3(X)V+K(X)W.
\]
The first two remaining moments determine the two actual cubic-weighted sums at \(2,z\), and the third is the first new residual. Those same sums separate the raw and clean taps on the two old pairs at \(2,z\). They therefore determine the actual pure fifth-head advance, including both earlier raw taps \(a,b\); its difference from \(H_3(X)V+L(X)W\) is the second new residual. Neither is the disputed hull/marker gate.

For a clean prospective 10, \(V=0,\ W=J(tX)/S\), including numerical origin: physical10 is outside the original origin indicator, so the genuine lower marker gives this actual clean head there. For a raw prospective 10, \(V=\mathcal R(X), W=W_{\rm raw}(X)\). In either status, all recovered ordinary/cubic taps and these two residuals are degree at most six in \(X\). Both residuals divide **exactly before reduction** by \((X-2)(X-z)\) for clean or \((X-1)(X-2)(X-z)(X-a)(X-b)\) for raw, since the corresponding old actual recipients give zero residuals when their rows are padded with later zero taps. Raw9 has no tap to raw8, as required here. No new clean duplication of the nonzero old labels \(2,z\), and no new raw at any old active label, is permitted by the exact dense census, except the already accounted literal18; thus these removed factors are earned nonzero at stage10.

At the same place above 23, both assignments give deflated clean polynomials
\[
        13X^4+16X^3+9X^2+10X+10,\quad
        9X^4+8X^3+16X^2+10X+10
\]
and deflated raw polynomials \(18X+11,\ 4X+6\). All arithmetic divisions are by units: the fixed integers through 6 and 42 in the appropriate formulas, nonzero numerical donor labels and their pairwise differences, \(t,2-z\), the harmonic and other actual nonzero cubic reads, \(3z^2-15z+20\), \(J(2t)\), and the Hankel determinant. The replay explicitly performs those inversions at this place for both orders. Each residual pair retains its proved degree caps (4/4 or 1/1 after deflation) and has constant gcd. The characteristic-zero Sylvester determinants are therefore nonzero at every compatible extension of this place, with no need for the prospective \(X\) itself to be integral.

This excludes both raw-clock assignments and both statuses of physical10, establishing the missing no-first-pair exclusion by new actual equations. It restores the compulsory first pair in the forward-echo \(c_8\ne0\) chart and hence the consequence of the separate conditional paired exclusion. The two \(c_8=0\) recipient exits never used the invalid hull claim. Combined with them, the forward-echo conclusion is restored by this replacement rather than by changing previously published bytes.

## Replay

Exact first projection, corrected signed moments and explicit stage-10 good-place checks. Cold replay 1.200 s.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
