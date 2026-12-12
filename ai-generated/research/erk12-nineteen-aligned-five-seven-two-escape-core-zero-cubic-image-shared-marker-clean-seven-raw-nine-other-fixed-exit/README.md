# Neither nonzero raw clock can be another interior fixed node

**Theorem.** In the real width-nineteen aligned full-spread two-escape multiclock six-quiet core with \(Bv=0,\lambda=\mu=0\), assume that the nonzero affine terminal marker shares the interior fixed host \(\eta\), physical7 is clean, and 8 and 9 are raw at two distinct nonzero clocks. Neither raw clock can have absolute abscissa \(\xi\in Z(D_5)\setminus\{\eta\}\). Together with the [shared-host exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-raw-nine-shared-host-exit/README.md), both nonzero raw clocks in this chart must be genuinely nonfixed. This does not exclude the remaining two-nonfixed-clock branch. The unrestricted real ERK12 interval remains **19–20**. This is exact original-row arithmetic, not native Lean.

## 1. Fix one original raw clock away from the marker host

The [conic and zero-tap theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-nonzero-raw-nine-conic-zero-tap/README.md) permits the two physical raw rows to be interchanged: \(A_{9,8}=0\). Put the hypothesized other fixed node at stage8, so \(tr=\xi\), with normalized clocks \(r=X_8,\ z=X_9,\ S=X_6=X_7\) and \(t=c_3\). The [double-conic exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-raw-nine-double-conic-exit/README.md) makes the amplitude leader \(H\ne0\). In its notation,
\[
                V(x)=-\frac{F_1 x^2(xd-n)}{(S-2)H},
                 \qquad x=r,z .
\]
The same expression applies to both original raw amplitudes by interchange. Their genuine advances are \(W_0(x,V(x))\) in the earlier five-column frame.

Let \(P_\eta(Y)=D_5(Y)/(Y-\eta)\) and \(T_r(x)=r^4P_\eta(\xi x/r)\). Since \(\xi\ne\eta\) is fixed, \(T_r(r)=0\). The clean7 equation is the required
\[
              K(r,S)=\frac{8T_r(S)-S^2 T(S) T_r(2)}{S-2}=0,\qquad T(S)=3S^2-15S+20.
\]
Write \(G(x)=(x-1)(x-2)(x-S)\). After multiplying the original marker divided by \(t\) by \(r^5\), its expression at an actual raw site is
\[
 m(x)=(\xi x-\eta r)\,
            \frac{xT_r(x)+(3/2)T_r(2)W_0(x,V(x))}{V(x)} .
\]
Let \(M_2\) be its quadratic interpolant on the three old raw sites \(1,2,S\), from their actual values; use the clean7 scale equation to replace \(T_r(S)\). A cubic marker requires
\[
 \frac{m(z)-M_2(z)}{G(z)}
                 =\frac{m(r)-M_2(r)}{G(r)}.
\]
This uses the actual raw values at both sites. In particular the driver term at \(r\) is **not** set to zero merely because \(\xi\) is fixed: its affine marker factor \(\xi-\eta\) need not vanish.

The replay derives the exact polynomial \(M(r,S,z)\) from this equality. In each coefficient take \(T_r(x)=\sum_j p_j \xi^j r^{4-j}(x^j-r^j)\), where \(p_j\) are coefficients of \(P_\eta\); this uses \(P_\eta(\xi)=0\). The normalized difference cancels a real nonzero \(z-r\), and its other scalar denominators and removed common factors are verified to be supported on the actual raw-label, amplitude, and nonzero-leader guards. Neither prospective receiver factor \(tx-\eta\) is divided out. The actual prefix must satisfy \(K=M=F_2=0\), with the fixed symmetric grade-six conic \(F_2(S,r,z)\).

## 2. One finite exact calculation per type of ordered field

The exact \(z\)-resultant of \(F_2,M\) has the divisor
\[
                 r^2(r-2)(r-S)S^3(S-1)(S-2)^5 T(S)(rd-n)^3.
\]
All removed factors are nonzero; for \(rd-n\) use the actual \(V_r\ne0\) with the nonzero-leader amplitude formula. Denote the quotient \(B(r,S)\), so the original tuple implies \(K=B=0\).

For nonmidpoint nodes \(\gamma\), \(66\gamma-33\) runs through the roots of \(X^4-990X^2+179685\). There are four types of ordered pairs \((\eta,\xi)\): midpoint host, midpoint raw node, reflected nonmidpoint pair \(\xi=1-\eta\), and the eight remaining nonmidpoint pairs. The first three use one copy each of the irreducible quartic. The last uses the degree-eight field with \(\alpha=66\eta-33,\ \beta=66\xi-33\), and \(\beta^2=990-\alpha^2\).

For clarity, the degree-eight assertion follows exactly: the quartic is irreducible since the discriminant of its quadratic in \(X^2\) and its constant term are nonsquares. In the quadratic subfield \(L=\mathbb Q(\sqrt{15})\), \(\alpha^2=495\pm66\sqrt{15}\). The conjugate \(q=990-\alpha^2\) is not a square in \(L\), since its norm is 179685. If \(q=(u+v\alpha)^2\) for \(u,v\in L\), then \(uv=0\). The only other possibility would require \(q\alpha^2=179685\) to be a square in \(L\). Neither 179685 nor \(179685/15=11979\) is a square in \(\mathbb Q\), so this is also impossible. Consequently the four exact coefficient fields each cover a single conjugate set, altogether the twenty ordered distinct pairs.

The true resultant \(J(S)=\operatorname{Res}_r(K,B)\) has degree 167 in all four fields. The replay uses a quartic pseudo-remainder and a four-by-four Bézout determinant, removing all known leading multipliers by exact univariate polynomial divisions. In particular this calculates the true norm even at a scalar where one of the generic leaders vanishes. Let \(\Phi(r,S)\) be the double-conic quadratic from the prior proof, and define, up to nonzero field scalars,
\[
         D_2=K(2,S),\qquad D_S=K(S,S)/(S^2T(S)),\qquad
         D_H=\operatorname{Res}_r(K,\Phi)/S^4 .
\]
These three exact degrees are 3, 3, and 30. The true norm has common exact divisor
\[
        D_2 D_S^3 D_H\, S^{36}(S-1)^8(S-2)^{12}T(S)^7(S-4)^2,
\]
of degree 114, leaving 53 ordinary candidate scales.

## 3. Exact lifts of the artifact scales and the clean-tenth obstruction

Use the corresponding split places over 1697 with \((\eta,\xi)\) residues \((849,216),(216,849),(216,1482),(216,337)\). These are one place on each of the four irreducible coefficient fields above. For each actual real ordered pair, the equations and guards transport to its abstract field and the chosen place extends to the algebraic prefix. No fixed choice of its real embedding is required.

The evident \(S,S-1,S-2,T\) factors violate the original real guards. On \(D_2,D_S,S-4\) the exact old-label witnesses are \(r=2,S,0\). Include each witness in the same necessary projection \(K=0,\ B(r-\widehat r)=0\) for its matching factor. The actual leader of \(K\) is a unit and each residue gcd is linear, forcing the actual exact \(r\) to equal the forbidden witness.

On \(D_H\), use an exact common finite root \(\widehat r\) of \(K,\Phi\) and its companion \(\widehat z=-\widehat r-B_1/B_2\). The replay verifies by exact polynomial reduction that \(F_1,H,F_2\) and all eight primitive raw marker coefficient polynomials vanish there; the projected divisors are units at the checked place and hence nonzero at this witness. The same linear residue \(r\)-gcd is obtained for \(K,B\) and \(K,\Phi\), and the receiver gcd for \(F_2,M\) is linear at this reconstructed \(r\). Their true leaders are units. Thus \((r,z)\) must equal the exact double-conic witness, where \(H=0\). This is not a residue-only singularity discard.

At the 53 ordinary scales per place the exact degree and unit checks make \(S\), then \(r\), then \(z\) integral; the latter two reduce to the checked linear-gcd roots. The recovered amplitudes and advances use unit denominators. As in the [previous aggregate-column calculation](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-raw-nine-double-conic-exit/README.md#3-use-the-two-aggregate-columns-in-the-original-clean-tenth), all six raw sites are before physical10, so physical10 is clean, with both original raw donors represented on \(1,x\). The replay checks the original raw marker again in the two-dimensional donor algebra and tests all original clean10 compatibility minors. Their three old clean factors are \(0,2,S\), and at least one deflated minor has unit quartic leader. All 212 scale conjugates across the four places have constant clean10 gcd, contradicting an actual fresh tenth.

Thus neither nonzero raw clock can be any of the other fixed interior nodes, with both physical positions covered by the actual zero tap. The proof does not apply the fixed-receiver cancellation on a nonfixed raw label.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
