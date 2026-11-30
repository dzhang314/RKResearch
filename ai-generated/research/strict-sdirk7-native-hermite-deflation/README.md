# Native simultaneous Hermite deflation of the strict SDIRK7 contacts

This packet proves a universal field identity underlying the two exact Hermite divisions used in the [complete width-eight obstruction](../strict-sdirk7-eight-complete/README.md). The proof uses the genuine native pivot-free \(Q,P\) contacts from the [crossing packet](../strict-sdirk7-native-crossing-contacts/README.md). It needs neither reverse ordinary order, center \(T\ne0\), a jet pivot at any evaluated tableau, nor a restriction on coincident physical clocks. It does not claim the remaining finite spectral exclusion is native.

## 1. Exact universal factorization before specifying either profile

For any quadratic coefficient vectors \(H,K\), let \(h_i=z^iH_i\), \(k_i=z^iK_i\) be the coefficients of \(H(zX),K(zX)\). Define
\[
 \begin{aligned}
 b(h)&=(h_0^2,h_0h_1,h_0h_2,h_1^2,h_1h_2,h_2^2),\\
 m(h)&=(h_0^2h_1,h_0^2h_2,h_0h_1h_2,h_2(h_1^2-4h_0h_2)).
 \end{aligned}
\]
Let \(\mathcal B(h,k)=b(h)^\top B b(k)/25200\), with the explicit symmetric integer \(6\times6\) matrix \(B\) in `hermiteQuotient`, and put \(\mathcal G(x,y)=x^\top G y\) for
\[
 G=\begin{pmatrix}
 6300&12600&1260&105\\
 12600&24480&2340&180\\
 1260&2340&210&15\\
 105&180&15&1
 \end{pmatrix}.
\]
Then the native theorem `universal_hermite` proves, over characteristic-zero fields,
\[
 P(z,H,K)= Q(z,H,K)\,\mathcal B(h,k)
    -\frac{z^2}{54432000}\,\mathcal G(m(h),m(k)).
\]
This identity is checked for arbitrary quadratic coefficients. The proof transports the beta pairing to horizon \(1\) by the coefficient rescaling, under which the primitive-minus-identity operator becomes \(zJ-I\). The remaining symbolic field identity is then quadratic in \(z\), rather than a large expanded polynomial in the two spacings. There is no division by \(z\).

To see where the small lift comes from, match the six old quotient jets along the arithmetic profile at \(0^3,1^2,2\) in the six quadratic monomials \(b\). That jet matrix has determinant \(32\). After subtracting the resulting symmetric quadratic lift, the four cubic forms above suffice on either side; the fourth combines the two order-two monomials at zero so that their first remaining jet cancels. The Lean proof checks the full resulting identity, not an inference from samples.

## 2. Strip both ends, or just the arithmetic end

For \(V(s)=s^3(s-1)^2(s-2)\) and the arithmetic profile \(H_s\) already used in the scalar reduction, the four cubic features satisfy the exact identity
\[
 m(H_s(zX))=zV(s)\,\phi_z(s),\qquad
 \phi_z(s)=\left(
 -s^2(2s-1),\
 \frac{zs(s-1)^2}{2},\
 -\frac{z^2(s-2)(s-1)(2s-1)}2,\
 \frac{z^3(s-2)(2s^2-6s+3)}2
 \right).
\]
This identity holds even at \(z=0\) or at the exceptional spacings, with no division by those factors. Thus the new **bare cubic** is
\[
 R_{\rm bare}(z,u,v)=\mathcal G(\phi_z(u),\phi_z(v)),
 \qquad
 P=Q\mathcal B-z^4 V(u)V(v)R_{\rm bare}/54432000 .
\]
The bare polynomial has bidegree \((3,3)\) in the strides, \(z\)-degree \(6\), and 88 nonzero monomials.

In the mixed case \(Z(X)=1-2X+X^2/2\), the corresponding features are exactly \(z(-2,z/2,-z^2,z^3)\). The same universal identity gives the one-strip mixed bare cubic, \(z\)-degree \(6\), by substituting this fixed vector in place of \(\phi_z(u)\). The opposite orientation uses the already checked reflection of the scalar contact equations only.

The actual theorem `actual_AA_hermite_contact` uses the original `HasOrder 7` tableau, lower triangular common nonzero diagonal, literal live front/rear near taps, and \(b_5\ne0\) for the rear A chart. It has explicit \(u,v\neq1,2\) hypotheses; literal chronology proves \(u,v\ne0\), so no separate nonzero-stride convention is assumed. It proves both bare and legacy cubic vanishing together with the exact normalized \(Q=0\). The companion `actual_ZA_hermite_contact` and `actual_AZ_hermite_contact` similarly take only the actual phase guards and the single arithmetic stride \(\ne1,2\). No all-active or interior seed hypothesis enters the causal cubic theorem. The finite proofs of the exceptional spacing exclusions are separate.

## 3. Full match to the legacy second deflation

Let \(Q_{\rm old}=5040Q\), \(P_{\rm old}=6096384000P\). The highest coefficient of \(H_s\), viewed in \(s\), is exactly the zero profile \(Z\). Thus the top \((u^6v^6)\) coefficient of the quadratic lift after both arithmetic substitutions is \(\mathcal B(Z(zX),Z(zX))\). Let
\[
 B_{\rm tail}(z)=1209600\,\mathcal B(Z(zX),Z(zX))
 =3z^8-144z^7+2712z^6-25920z^5+135600z^4-
 389760z^3+584640z^2-403200z+100800.
\]
The earlier monic v-division subtracts the lift remainder of \(v\)-degree at most five, and the second monic u-division leaves exactly the stated top coefficient times \(Q_{\rm old}\). The resulting integer-normalized expression is
\[
 R_{\rm old} = Q_{\rm old} B_{\rm tail}-112z^4R_{\rm bare}.
\]
The Lean theorem `legacy_hermite_identity` proves the exact factorization with this \(R_{\rm old}\). The companion script separately checks all 216 coefficients for equality to the old independent two-jet algorithm in the [fourth-seam packet](../strict-sdirk7-eight-real-fourth-seam/README.md). Thus the finite arithmetic certificate is unchanged, not replaced by an approximately equivalent projection.

Exact arithmetic replay also checks that, substituting the bare cubic into the ordinary \(v\)-resultant, the A/A resultant is \(z^4\) times the same primitive degree-\((18,30)\) factor up to a nonzero constant. In Z/A, the guarded bare cubic likewise leaves \(z^4\) times the same nontrivial degree-30 factor as the old mixed projection; the exceptional fixed-stride contacts are not put back into that guarded chart. The resultant comparisons are exact Python calculations, not asserted as a new native finite-algebra conclusion.

## Replay

With the prior crossing modules and an object directory on LEAN_PATH:

```sh
lean -j1 -M3500 -o "$OBJ/SDIRKSevenUniversalHermite.olean" SDIRKSevenUniversalHermite.lean
lean -j1 -M3500 -o "$OBJ/SDIRKSevenHermiteContacts.olean" SDIRKSevenHermiteContacts.lean
python3 -B check-legacy-hermite.py
sha256sum -c manifest.sha256
```

The last program uses SymPy, python-flint 0.9 and the adjacent fourth-seam and visible-ghost sources. It can also take the fourth-seam script path as its only argument. It replays the exact comparison in under five seconds. The Lean modules were checked in a single direct thread on Lean 4.36.0 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, in about 34 and 6.5 seconds, respectively. They use only the standard axioms and are not Init-only modules.
