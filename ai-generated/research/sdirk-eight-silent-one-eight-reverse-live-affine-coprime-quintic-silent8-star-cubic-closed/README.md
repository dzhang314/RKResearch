# Exact star/cubic-fifth exclusion at the actual silent eighth

This closes the [finite star/cubic-fifth chart](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-star-cubic-finite/README.md), not the unrestricted stage bound. The coefficient field has characteristic zero; no ordering or positivity is used. The strict ten-stage SDIRK8 tableau has only its first physical quadratic defect, first ordinarily and reversely silent, and nine distinct nonfirst clocks. Its actual eighth alone among those nine is ordinary-silent and reverse-live. The reverse numerator \(T=X-r\) is affine and coprime to the genuine quintic \(S\). Neither actual early ordinary clock is an \(\ell_4\) Gauss root. Work under the true nonzero tail amplitude coefficient \(C(r)\), with star front and actual cubic fifth amplitude \(h_5=H_4(c_5/\gamma)\).

Use the [signed four-peg quartic and symmetric physical fourth/fifth equations](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-star-cubic-finite/README.md#signed-true-ordinary-quartic). Keep the signed profile \(F(X)=C S(X)\), actual missing ordinary quartic \(K(X)\), and three primitive pole polynomials \(N,U_1,U_0\). They have respective \((r,\gamma)\)-degrees \((4,37),(6,50),(8,62)\). Let \(a_3\) be the actual fourth/fifth cubic leading coefficient, \(P\) its cleared product parameter, and \(d_2\) the true nonzero quadratic leading coefficient from the pure-four fifth comparison.

## Exact single-diagonal factorization

The exact degree-398 \(r\)-resultant of \(N,U_1\), with constant rational denominators cleared, has the product below up to a nonzero constant. Every identity is checked in the exact cubic coefficient field, not inferred from residue factoring:
\[
 \Gamma_{398}
 = \mathop{\rm mon}\bigl(\gamma^{18}d_2^8((x-a)(x-b)(c-a)(c-b))^6\bigr)\,
    T_{19}^{6}\,Z_{27}\,X_4^{2}\,A_9^{2}A_6^{2}\,Q_{145}.
\]
Here \(\mathop{\rm mon}\) makes a polynomial monic by a constant scale, \(T_{19}\) is the [true exact tail-loss diagonal](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-tail-slope-closed/README.md#exact-tail-slope-and-finite-diagonal-with-total-loss-retained), and all named factors' subscripts are their degrees. The first displayed factor contains only genuine nonzero elements in a physical candidate: strictness, the distinct actual known early/late clocks, and \(d_2\ne0\) by the exact \(d_1,d_2\) gcd with the distinct fourth/fifth. All five smaller branch polynomials are monic and retain full reduction degrees.

The same \(p=1031,t=279,u=316\) place as the finite theorem is used. The exact quotient \(Q_{145}\) retains degree \(145\), and its reduction has gcd one with the full reduced degree-512 \(r\)-resultant of \(N,U_0\). The actual \(\gamma\) is already integral from the degree-398 unit-leading parent. Thus it cannot be a root of \(Q_{145}\); this is not an attempt to remove a factor merely because it shares a reduced guard root. The actual \(\gamma\) is an exact root of one of the five remaining branch polynomials. Odd-in-\(t\) invariants are scaled by the nonzero constant \(2t\) before using their cubic-field coefficients. The full coefficient field is still \(\mathbb Q(t,u)\).

## Whole fibers, excluding only proved exact bad pole roots

At any of the five branch roots, the original pole polynomials retain full reduced degrees \(4,6,8\). The replay checks every \(\gamma\) factor in the table below. Write \(D_{\rm bad}\) for the indicated monic pole polynomial over the **original** field at the actual \(\gamma\). It divides \(N,U_1,U_0\) there.

* **\(T_{19}\), simultaneous profile-slope loss.** The coefficient of \(r\) in \(C(r)\) is a unit in all its residual fields. Put \(\rho=-C(0)/[r]C\). Then \(E(\rho)=C(\rho)=0\) exactly by \(T_{19}\); \(\rho\ne x\). Thus \(F\) and \(X_0=F(x)/(x-r)\) have the factor \(r-\rho\). The interpolation numerator \(R\) has it too, as all four interpolated values are scaled by \(C\) or \(X_0\). Both terms of the signed ordinary polynomial \(V C X_0P_6-FR\) therefore have \((r-\rho)^2\). Its exact known-clock and scalar divisions are independent of \(r\). Each literal cubic coefficient has at least one \(r-\rho\), and the remainder cuts then have at least two. The common monic factor is \(D_{\rm bad}=(r-\rho)^2\).
* **\(Z_{27}\), simple tail-slope loss.** Its exact divisibility into \(\operatorname{Res}_r(N,C)\) is checked. The same \(\rho\) is integral and now \(a_3(\rho)\ne0\), so \(N(\rho)=0\) and the literal cubic retains true degree three. At this fixed hypothetically bad value \(C(\rho)=0\), the first signed term vanishes and \(R(X)\) vanishes at \(c,x\). The literal cubic is just \(F(\gamma Y)/((Y-A_0)(Y-B_0))\); the signed missing quartic, after both tail pads, is its polynomial multiple. The cleared Vieta equation \(N=0\) gives a genuine quadratic factor of this cubic, hence both quartic remainder cuts vanish at \(\rho\). Here \(D_{\rm bad}=r-\rho\). This argument does not identify \(\rho\) with the actual physical pole before the exact deflation.
* **\(X_4\), pole at a known true ordinary clock.** Exact divisions into the six evaluations at \(r=x\) and at \(r=c\) show \(D_{\rm bad}=(r-x)(r-c)\). These are distinct in all its residue fields and in the source.
* **\(A_9,A_6\), leading quintic loss.** Their product divides \(\operatorname{Res}_r(a_3,P)\) exactly; both input pole quadratics retain degree two in every selected field. On \(A_9\) their common factor thus has degree at least one exactly and at most one by the checked residue gcd. On \(A_6\) the exact coefficient identities from \([r^2]a_3\cdot P-[r^2]P\cdot a_3\) vanish, so the two quadratics are exactly proportional. In each case take \(D_{\rm bad}\) as the monic common factor. When \(a_3=P=0\), all of \(N,U_1,U_0\) vanish by the cleared cubic-pair formulas, so \(D_{\rm bad}\) divides them.

| Exact branch | Degrees of all reduced \(\gamma\) fields | Degree of \(D_{\rm bad}\) and full reduced joint pole gcd |
|---|---|---:|
| \(T_{19}\) | \(2,7,10\) | 2 |
| \(Z_{27}\) | \(4,4,7,12\) | 1 |
| \(X_4\) | \(1,1,2\) | 2 |
| \(A_9\) | \(1,2,6\) | 1 |
| \(A_6\) | \(1,1,4\) | 2 |

In every row the original monic \(D_{\rm bad}\) has integral coefficients (by the relevant unit affine pivot or a monic factor of a full unit-leading quadratic). This and the full reduced degree count certify that, after exact division by \(D_{\rm bad}\), the remaining pole equations reduce with joint gcd one. A physical \(r\) cannot be a root of \(D_{\rm bad}\): the exclusions are respectively actual \(C(r)\ne0\), the real nonpole guard at \(x,c\), and the true \(a_3(r)\ne0\). It must therefore solve the deflated equations; its integral residue contradicts their unit gcd. **No reduced guard has been declared a physical nonzero value.** No good reduction of the full tableau or weights is used.

The [fourth/fifth pair identities](../../lean/RKCert/ReviewedNative/SDIRK8AffineQuinticStarCubicPair.lean) and [exact guard scalar lemmas](../../lean/RKCert/ReviewedNative/SDIRK8AffineQuinticStarCubicExactGuard.lean) are checked in Lean. They formalize the fraction-free identities, not the full tableau extraction and finite arithmetic.

Run the standalone Python replay `python3 check_star_cubic_closed.py` with `python-flint==0.9.0`. Supplied exact factors in the four small text files are verified by multiplication and division; there is no trusted factorization table or additional solver dependency. Native receipts were checked using Lean/Mathlib `4.36.0`. This does not settle the actual noncubic star fifth or the regular arithmetic front. The unrestricted strict SDIRK8 interval stays **10–11**.
