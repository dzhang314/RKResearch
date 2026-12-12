# Neither of the two nonzero raw clocks can be the shared host

**Theorem.** In the real width-nineteen aligned full-spread two-escape multiclock six-quiet core with \(Bv=0,\lambda=\mu=0\), assume the nonzero affine terminal marker shares one of the five interior fixed hosts \(\eta\). If 7 is clean and 8 and 9 are raw at distinct nonzero clocks, neither can have abscissa \(\eta\). The other fixed raw labels and the two nonfixed raw labels are not excluded here. The unrestricted real ERK12 interval remains **19–20**. This is exact original-row arithmetic, not native Lean.

## 1. Normalize at one original raw host

The [conic and zero-tap theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-nonzero-raw-nine-conic-zero-tap/README.md) proves that \(A_{9,8}=0\); thus the two physical raw slots can be interchanged without changing any elementary weight. We may take the absolute host at physical8: \(tr=\eta\), where \(t=c_3,\ r=X_8,\ z=X_9,\ S=X_6=X_7\). The [double-conic exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-raw-nine-double-conic-exit/README.md) already gives \(H\ne0\) for the amplitude leader used there. Use \(t=\eta/r\); \(r,\eta\) are nonzero. Let \(P_\eta(Y)=D_5(Y)/(Y-\eta)\), and define
\[
 T_r(x)=r^4P_\eta(\eta x/r),\quad G(x)=(x-1)(x-2)(x-S),\quad T(S)=3S^2-15S+20 .
\]
The clean7 scale equation is
\[
               K(r,S)=\frac{8T_r(S)-S^2T(S)T_r(2)}{S-2}=0.
\]
Use \(F_2(S,r,z)=0\) from the conic. The same prior theorem recovers the actual raw value at \(z\) as
\[
       V_z=-\frac{F_1\ z^2(zd-n)}{(S-2)H}
\]
with its notation \(d=3S^3-15S^2+24S-4,\ n=2S(3S^2-13S+18)\). This applies at \(z\) by interchange and is used only on the nonzero-leader branch.

At the raw host \(r\) the original marker has zero scalar left side and zero coefficient of the driver \(W\). The actual \(V_r\ne0\) gives \(\mathcal M(r)=0\); no division by \(tr-\eta\) is possible or used. Divide the marker by \(t\) and multiply by \(r^5/\eta\). The quadratic part \(M_2(x)\) interpolated on \(1,2,S\) then has the values determined by the actual earlier amplitudes and driver advances. In particular its first two values are \((1-r)T_r(1)\) and \(-(2-r)T_r(2)/2\); for its value at \(S\) use clean7 to substitute \(T_r(S)=S^2T(S)T_r(2)/8\). The cubic freedom is fixed by \(G(r)\ne0\) and the host equation. In the remaining raw marker at \(z\), the resulting right-hand-side numerator \(G(r)M_2(z)-G(z)M_2(r)\) has the exact factor \(z-r\); on the other side \(tz-\eta=t(z-r)\). Cancel this **nonzero clock difference**, then the true equation is
\[
 G(r)\bigl[zT_r(z)+(3/2)T_r(2)W_0(z,V_z)\bigr]
        =V_z\,\frac{G(r)M_2(z)-G(z)M_2(r)}{z-r}.
\]
The replay derives its five coefficient polynomials and verifies the common denominator and removed normalization use only the actual old-label and \(H\) guards. The resulting polynomial \(M(r,S,z)=0\) has quartic receiver degree.

## 2. Exact projection, including its old-label and double-conic factors

Take the \(z\)-resultant of \(F_2,M\). Its exact divisor
\[
             r^2(r-2)(r-S) S^3(S-1)(S-2)^5T(S)(rd-n)
\]
is nonzero on the present branch: \(rd-n=0\) would force the actual \(V_r=0\) in the nonzero-leader recovery formula. Let \(B(r,S)\) be the quotient. Thus \(K=B=0\) on the actual prefix. The two exact \(r\)-resultants have degree 153 in \(S\): one over the rational midpoint field, and one over the irreducible quartic \(\mathbb Q[\alpha]/(\alpha^4-990\alpha^2+179685)\), with \(\alpha=66\eta-33\), for the other four hosts.

Let \(\Phi(r,S)\) be the true quadratic from the double-conic branch. Up to constant scalars, define
\[
     D_2=K(2,S),\qquad
     D_S=K(S,S)/S^2,\qquad
     D_H=\operatorname{Res}_r(K,\Phi)/S^4 .
\]
Their exact degrees are 3, 5, and 30. Both outer norms divide exactly by the degree-100 product
\[
          D_2D_SD_H\,S^{32}(S-1)^8(S-2)^{12} T(S)^4(S-4)^2 .
\]
The factors in \(S,S-1,S-2,T\) violate real guards. The remaining artifact branches are excluded by exact finite witnesses:

* A root of \(D_2,D_S\), or \(S-4\) has an exact witness \(\widehat r=2,S,0\) respectively for \(K=0\); \(K(0,4)=0\) is checked. Use \(B(r-\widehat r)\) with \(K\) to include the witness and every actual solution simultaneously. At each matching residue the leading coefficient of \(K\) is a unit and the gcd is linear. Thus any actual \(r\) equals that exact old label, not merely a coincident residue.
* At \(D_H=0\), \(K,\Phi\) have an exact common root \(\widehat r\), with unit leaders where checked. The companion \(\widehat z=-\widehat r-B_1/B_2\) is its other quadratic root. Exact polynomial reduction verifies \(H,F_1,F_2\) and all five primitive raw marker coefficient polynomials vanish at this companion, on \(\Phi=0\); this includes the coefficients not needed at the midpoint. All stripped factors are units at the matching place. Thus the witness lies in the same \(K,B\) projection as the actual prefix. The common residue \(r\)-gcd for \(K,B\) is linear and agrees with that of \(K,\Phi\); then the receiver \(z\)-gcd for \(F_2,M\) is linear with unit quadratic leader. These two checks identify the actual exact \((r,z)\) with the double-conic witness, so \(H=0\) **exactly**. The branch fails the genuine nonzero leader under study.

For the lifting arguments, a root of the relevant scalar factor is integral at the selected place by its unit leader. Polynomials in the next variable likewise have a unit leader at the checked residue. Any common monic factor, having integral roots, retains its degree there. Hence a linear residue gcd allows at most one exact common finite root, even if two different exact roots could otherwise reduce to the same number. The replay checks all needed leaders before using this reasoning.

## 3. All ordinary scales fail the original clean tenth

The exactly deflated outer polynomials have degree 53 with unit leaders. The midpoint uses the place \(\eta\equiv849\pmod{1697}\); the other four real embeddings use the single chosen place \(\eta\equiv216\) of their common irreducible field. Any real embedding of that field transports the equations and nonzero guards to the abstract field, and its chosen place extends over the actual algebraic prefix. Ordinary roots reduce integrally in succession as \(S,r,z\), using the checked leaders and linear gcds. Their actual paired amplitudes are reconstructed with unit denominators.

The six raw slots are already 2,3,4,6,8,9. Therefore physical10 must be clean. Use the original aggregate rows in the basis \(1,x\) of the two actual raw donors, as in the [double-conic proof](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-raw-nine-double-conic-exit/README.md#3-use-the-two-aggregate-columns-in-the-original-clean-tenth). After paying the old five columns, both added columns are affine in the receiver with slopes proportional to the same driver vector. The checked actual compatibility minors have degree at most seven and the old clean factors at \(0,2,S\); a fresh clean clock must solve four deflated minors of degree at most four. The experiment verifies the undivided original raw marker again at the two reconstructed donor columns. At every one of the 53 ordinary scale conjugates in each place a clean minor has unit quartic leader and all four have constant gcd. The required tenth cannot exist.

The replay reuses the pinned exact conic and aggregate-column calculations rather than storing a duplicate. The proof covers all five hosts and either physical raw slot, using the established zero tap rather than swapping dependent rows.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
