# The fifth raw stage cannot occupy the shared host

**Theorem.** In the real width-nineteen aligned full-spread two-escape multiclock six-quiet core with \(Bv=0,\lambda=\mu=0\) and nonzero affine terminal marker at one of the five interior fixed hosts \(\eta\), suppose 7 and 9 are clean and 8 is raw at the nonzero full-rank paired clock \(X_8=X_9\). If stage 10 is raw, it cannot have abscissa \(c_{10}=\eta\). Together with the [five-host clean-ten exclusion](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-all-host-clean-seven-paired-nine-clean-ten-exit/README.md), clean7 and clean9 force raw10 **away from the shared host**. This does not exclude other raw tenth clocks, or a raw ninth. The unrestricted real ERK12 interval remains **19–20**. This is exact original-tableau arithmetic, not native Lean.

## 1. Use the original marker without dividing at the host

Use the actual paired frame and \(t,S,r,P,T,B_*,\Gamma\) of the [original reconstruction](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-paired-nine-zero-W-exit/README.md#1-the-paired-original-ninth-row-forces-a-degree-eleven-scale). Both physical donors 8 and 9 are retained with their distinct reads. In particular \(B_*\ne0\), \(\Gamma\ne0\), and \(V_8\ne0\), and \(r\notin\{0,1,2,S\}\). Let \(z=X_{10}\).

At raw10, \(V(z)\) is the genuine uniform cubic fitted on the four earlier raw clocks \(1,2,S,r\). The three genuine grade-six rows also have cubic head coefficients multiplying \(V\); the replay fits them on exactly those same four raw clocks with their actual \(W\)-reads. As in the clean10 formula, write \(\rho=\tau_8+\tau_9,\ \sigma=V_8\tau_8\). The added columns are \(E',G'\), with first coefficient \(G'_0=0\) and second \(G'_1=(r-S)(r-2)\ne0\). Eliminate only \(\sigma\) by the second row. The first and third equations become \(d_0+e_0\rho=0\) and \(d_1+e_1\rho=0\), where the \(d_i\) include the calibrated nonzero raw value \(V(z)\). Consequently \(d_0e_1-d_1e_0=0\). Its four factors at \(1,2,S,r\) are exact, witnessed by the original padded raw rows with their actual raw values and actual driver advances. The checked nonzero normalization divides only by other established guards: \(S,S-2,T(S),B_*,\Gamma\), the nonzero numerator of \(V_8\), and differences of the old labels. Thus the actual normalized raw determinant is a polynomial \(G(z)\) of degree three; no fresh raw coordinate equals an older raw label.

For the actual terminal marker write
\[
          F(tz)=V(z)\mathcal M(z)+\nu(z-\eta/t)W(z),
   \qquad F(Y)=Y D_5(Y),\quad \nu=-3t^2 P(2t)/2 .
\]
If \(tz=\eta\), both the left side and the last term are zero. Since \(V(z)\ne0\), the necessary condition is \(\mathcal M(\eta/t)=0\). We do **not** use the clean marker divided by \(tz-\eta\), or require a nonzero coefficient of \(W\) at this row. The cubic \(\mathcal M/t\) is interpolated from the same four earlier original raw rows at \(a=1,2,S,r\), with values
\[
       (ta-\eta)\bigl[a P(ta)+(3/2)P(2t)W_a\bigr]/V_a .
\]
Using the actual clean seventh and ninth markers, the ratios \(P(tS)/P(2t)\) and \(P(tr)/P(2t)\) are respectively \(S^2T(S)/8\) and \(r^2T(S)Z/(8S B_*)\), where \(Z=r(r-2)(2r-5)-S T(r)\). The scale denominator is nonzero by the original clean5. This substitution gives genuine polynomial host equations
\[
                 G_{\rm h}(t,S,r)=0,\qquad M_{\rm h}(t,S,r)=0
\]
by evaluating at \(z=\eta/t\) and multiplying by \(t^3\) and the displayed nonzero coefficient denominators. The symbolic verifier derives both from the paid input matrix and checks their actual discarded guards. The only host equation used is the undivided original scalar marker with \(V_{10}\ne0\).

## 2. The two scale strata are exact in characteristic zero

The equations \(K=R_1=0\) are the clean7 and clean9 marker polynomials of the five-host proof. For \(E_i=G_{\rm h},M_{\rm h}\), define \(B_i=\operatorname{Res}_r(R_1,E_i)\) and \(J_i=\operatorname{Res}_S(K,B_i)\). A common finite root of each indicated original pair forces the Sylvester determinant to be zero, even if a leading coefficient drops. Thus an actual prefix at the host yields \(J_1=J_2=0\).

Put
\[
 L=[S^3]K,\qquad
 D_S(S)=(S-2)(S-3)(3S-5)(9S^2-46S+60),\qquad
 D_{20}=\operatorname{Res}_S(K,D_S).
\]
The replay computes both \(J_i\) exactly over \(\mathbb Q\) for \(\eta=1/2\) and once over \(\mathbb Q[\alpha]/(\alpha^4-990\alpha^2+179685)\), \(\alpha=33(2\eta-1)\), for the other four hosts. It uses the same Horner resultant identity as the five-host proof, with exact polynomial product checks when removing the two intentional resultant leading multipliers. In both fields the degrees of the true \(J_i\) are 410 and 250. Each is exactly divisible by \(L^{11}D_{20}^2\) of degree 84. The deflated polynomials have degrees 326 and 166 and retain those degrees and have constant gcd at all five embeddings above the split prime 1609. The independent residue calculation reproduces the reductions of the unstripped exact \(J_i\) and of both factors, up to unit scalar. Thus every possible characteristic-zero \(t\) belongs to \(L=0\) or \(D_{20}=0\). Both scale factors are individually square-free, coprime, and retain unit leaders at the chosen places.

## 3. Recover the singular prefix itself, not just its residue

If \(L=0\), the specialized \(K\) has degree two over characteristic zero and its quadratic leader is a unit at all four \(L\)-residues for each host. An actual \(S\) would be integral, but \(K,B_1,B_2\) have constant residue gcd at these roots. This excludes finite \(S\).

Now let \(D_{20}(t)=0\). Since \(L\ne0\), \(K\) has a finite root \(\widehat S\) with \(D_S(\widehat S)=0\) by the defining resultant. Let
\[
           \widehat r=\frac{(3\widehat S-5)(\widehat S-2)}{2\widehat S-5}.
\]
The prescribed numerator and denominator arise by solving \(B_*(\widehat S,\widehat r)=0\); the denominator is relatively prime to \(D_S\). The replay verifies exact identities in the quotient by \(D_S(S)\), after substituting this rational \(\widehat r\): \(B_*=\Gamma=0\), and \(G_{\rm h}=M_{\rm h}=0\) identically. It also verifies \(R_1=0\) after reduction by \(K\) in the same quotient. For this last polynomial division the \(t\)-leading coefficient of \(K\) is invertible in the quotient; its inverse and the zero remainder are checked exactly. Thus \((\widehat S,\widehat r)\) lies in the actual algebraic projection equations \(K=R_1=G_{\rm h}=M_{\rm h}=0\) for **every** root of \(D_{20}\), at each of the five embeddings. This is a formal singular witness, not an allowed tableau.

At each of the twenty \(D_{20}\)-residues per host the cubic leader of \(K\) is a unit and the common gcd of \(K,B_1,B_2\) is linear. Consequently there is at most one characteristic-zero common finite \(S\): both actual \(S\) and \(\widehat S\) are integral, and the degree of their common-factor polynomial cannot exceed that of the residue gcd. Hence \(S=\widehat S\). At the recovered \(S\), the cubic leader of the actual \(R_1\) is a unit, and the common gcd of \(R_1,G_{\rm h},M_{\rm h}\) in \(r\) is linear. The same argument gives \(r=\widehat r\). Therefore the original \(B_*(S,r)=0\) **exactly**, contradicting the full-rank paired frame. The proof does not disallow a clock merely because the residue of \(B_*\) is zero.

This rules out a raw tenth at the fixed shared host. No condition from its nonhost branch has been presumed.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
