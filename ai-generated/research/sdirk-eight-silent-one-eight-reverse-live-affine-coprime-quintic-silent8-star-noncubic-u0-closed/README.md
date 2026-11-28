# Noncubic star fifth at the actual silent eighth: zero fifth pivot excluded

Work in the [actual silent-eighth affine-coprime genuine-quintic chart](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-star-cubic-finite/README.md) over a characteristic-zero field, with distinct nine nonfirst clocks, the eighth ordinarily silent and reverse-live, and only the first physical quadratic defect, silent both ways. The reverse numerator \(T=X-r\) is affine, the mixed numerator \(S\) genuine quintic and coprime to \(T\), neither literal early ordinary clock is an \(\ell_4\) Gauss root, \(C(r)\ne0\) is the true tail coefficient, and the literal front is star. Here the actual fifth amplitude is noncubic, \(h_5\ne H_4(y)\), where \(y=c_5/\gamma,\ s=c_4/\gamma\). This packet excludes the actual zero fifth pivot, not the general noncubic fifth.

## The paid rational fifth tap

The [rational-profile pure-four graph](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure23-closed/README.md#rational-profile-pure-graphs-and-quadratic-literal-sixthseventh) and [literal fifth comparison](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole67-clean-bridge/README.md#stronger-fifth-amplitude-gates) give \(y=(3s-1)/2\) for an actual noncubic fifth. No convention about a continued amplitude at a shared root is used. Use monic shifted \(\ell_4\), \(E_2(Y)=(Y-A_0)(Y-B_0)=Y^2-4Y+2\), and
\[
 H_4(Y)=(6-18Y+9Y^2-Y^3)/8,\qquad
 D(Y)=\frac{\ell_4(\gamma Y)-\ell(Y)H_4(Y)}{E_2(Y)}
      =d_2Y^2+d_1Y+d_0 ,
\]
where \(\ell\) is the early affine interpolation of \(\ell_4(\gamma A_0)/h_a,\ell_4(\gamma B_0)/h_b\). The exact fourth pivot \(D(s)\ne0\) is paid by the pure-four graph. The actual \(\delta=h_5-H_4(y)\) gives
\[
 A'_{54}E_2(s)=\tfrac83\delta,\qquad
 (A'\mathbf{h})_5-h_5=E_2(y)/4+(5-s)\delta/3 .
\]
Indeed the first equation is the strict predecessor moment \(M_2-4M_1+2M_0\). The second is \((M_1-M_0)/2\) plus the extra actual fourth tap times \(H_4(s)-(s-1)/2=E_2(s)(5-s)/8\); both actual early amplitudes agree with this affine interpolant. Now the paid \(A'\mathbf{h}\) graph reads
\[
 4D(s)((A'\mathbf{h})_5-h_5)=E_2(y)D(y)-\ell(y)\delta .
\]
Combining gives
\[
 U\delta=E_2(y)(y-s)V,\quad
 U=\ell(y)+\tfrac43D(s)(5-s),\quad V=d_1+d_2(s+y).
\]
All equations use actual clocks and tapped coefficients. The [native Lean scalar theorem](../../lean/RKCert/ReviewedNative/SDIRK8AffineQuinticStarNoncubicTap.lean) checks the multiplication and cancellation identities before any source field division.

## Genuine zero-pivot elimination, with both ordinals retained

If \(U=0\), then \(V=0\) by actual distinctness. The exact \(d_1,d_2\) gcd is one, so \(d_2\ne0\), and the exceptional clock gives
\[
 s=(d_2-2d_1)/(5d_2).
\]
Substitute this into \(U\) homogeneously to degree three. The replay verifies its exact \(\gamma\)-degree sixteen and removes only the true \(d_2\) factor. The resulting degree-twelve parent retains full degree and yields all four residue factors of degrees \(1,1,4,6\) at \(p=1031,t=752,u=316\). The simple quadratic and cubic roots define a place of the disjoint degree-two/degree-three coefficient fields just as in the signed cofactor argument. In all four fields \(5d_2\) is a unit, so both actual early ordinals \(s,y\) reduce by their exact formulas.

Use the [signed true ordinary missing quartic \(K\)](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-star-cubic-finite/README.md#signed-true-ordinary-quartic). Both actual physical fourth and fifth are ordinary, hence \(K(\gamma s)=K(\gamma y)=0\), separately. The actual fourth still forces its honest padded cubic \(H(s)=0\); the actual fifth instead uses \(U[H(y)-H(s)]/(y-s)-C(\gamma y-r)V=0\), with no \(H(y)=0\) assertion in the noncubic case. The secants in this replay are exact polynomial divisions; the actual \(y-s\) is nonzero even if its residue were not. At least one tested \(r\) polynomial retains full degree in each field. Thus actual \(r\) is algebraic and integral there. The joint gcd of all retained fourth/fifth and ordinary constraints is one in every field. No pivot or pole of an unknown tableau is discarded solely for a reduced zero.

Run `python3 zero_fifth.py` with `python-flint==0.9.0`. Native scalar statements are checked on Lean with matching Mathlib `4.36.0`. The regular nonzero fifth pivot and arithmetic front remain separate. The unrestricted **10–11** stage interval is unchanged.
