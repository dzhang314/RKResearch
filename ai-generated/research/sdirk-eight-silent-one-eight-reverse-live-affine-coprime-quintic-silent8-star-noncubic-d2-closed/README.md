# Noncubic star fifth at the actual silent eighth: the lost quadratic comparison is impossible

Work over a characteristic-zero field in the [actual silent-eighth genuinely quintic affine-coprime chart](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-star-cubic-finite/README.md). Physical first hosts the sole nonzero quadratic defect and is ordinarily and reversely silent. All nine later physical clocks are distinct. Physical eighth alone among those is ordinarily silent and actually reverse-live. The pole has \(T=X-r\), neither literal early clock is an \(\ell_4\) Gauss root, and the actual tail coefficient \(C(r)\ne0\). The front is star with true noncubic fifth, \(y=c_5/\gamma=(3s-1)/2,\ s=c_4/\gamma\). This packet excludes actual \(d_2=0\), where \(d_2\) is the leading coefficient of the pure-four quadratic \(D\), not a slope of a characteristic-zero resultant.

## Independent true terminal derivative

For the actual ordinary nodal polynomial \(D_8\), the [signed barycentric relation](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure23-closed/README.md) reads
\[
 b_i h_i D_8'(c_i)=\mu T(c_i),\qquad\mu\ne0 .
\]
At the actual terminal and penultimate \(x=1-\gamma,\ c=x-\gamma u\), the genuine reads are \(b_9=b_{10}\) and \(2h(c)=k h(x)\), \(k=1+2u-u^2\). Cross-multiplication gives
\[
                 kT(x)D_8'(c)=2T(c)D_8'(x).
\]
This form does not depend on a fifth clock, or even on \(T\) being affine as long as the cited signed relation holds. The [native derivative lemma](../../lean/RKCert/ReviewedNative/SDIRK8AffineQuinticStarTerminalOrdinals.lean) checks the cancellation using only \(\mu\ne0\).

Use the [signed true ordinary missing quartic \(K\)](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-star-cubic-finite/README.md#signed-true-ordinary-quartic), so \(D_8\) equals \(K(X)(X-a)(X-b)(X-c)(X-x)\) up to a true nonzero scale, with actual ordinary \(a,b,c,x\). The exact formal \(K(c)\) and \(K(x)\) have the factors \(r-c,r-x\), respectively, as verified by polynomial division. This also follows by differentiating the signed numerator \(\mathcal V C X_0 P_6-FR\): at each endpoint both \(F\) and the interpolant \(R\) have the affine pole factor there, and \(P'_6\) has it too. The actual clocks are not poles. Divide the true terminal equation by \((x-r)(c-r)(c-x)\) using these verified polynomials. The resulting terminal gate is
\[
 T_*(\gamma,r)=k(c-a)(c-b)\frac{K(c)}{r-c}
           +2(x-a)(x-b)\frac{K(x)}{r-x}=0.
\]
It has exact \((r,\gamma)\)-bidegree \((3,29)\), with no regular-leading hypothesis in characteristic zero. These are polynomial quotients, not divisions by reduced endpoint differences.

## True fourth and fifth ordinary coordinates

Write \(E_2(Y)=(Y-A_0)(Y-B_0)\). The signed profile is \(F=C S\) and \(h(Y)=F(\gamma Y)/(C(\gamma Y-r))\) on actual nonfirst clocks. In the true missing quartic construction, \(R\) interpolates the four peg values of \(\mathcal V C X_0 P_6/F\), where \(\mathcal V\) is the actual Vandermonde. Put
\[
 \mathcal L(Y)=
 \frac{\mathcal V X_0(\gamma Y-r)\ell_4(\gamma Y)-H_4(Y)R(\gamma Y)}
      {E_2(Y)} .
\]
The division is exact by the two real early peg values, where \(H_4\) matches the literal amplitudes. Actual fourth is ordinary and has true \(h_4=H_4(s)\); hence \(\mathcal L(s)=0\). From the genuine ordinary fifth equation before its amplitude substitution,
\[
 E_2(y)\mathcal L(y)=(h_5-H_4(y))R(\gamma y).
\]
Now use the [paid noncubic fifth tap](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-silent8-star-noncubic-u0-closed/README.md#the-paid-rational-fifth-tap), \(U(h_5-H_4(y))=E_2(y)(y-s)V\). After the two true distinct-clock cancellations the fourth/fifth pair gives
\[
 U\frac{\mathcal L(y)-\mathcal L(s)}{y-s}-V R(\gamma y)=0.
\]
The secant is an exact polynomial and the argument never divides by \(d_2,U\), or a residue of an actual clock difference. The second native previous link proves this homogeneous transfer.

Keep also the true padded cubic \(H(s)=0\) and the genuine rational fifth gate \(J=U[H(y)-H(s)]/(y-s)-C(\gamma y-r)V=0\), as defined in the zero-pivot companion. Remove only \(\gamma\) from \(H,J\), and \(\gamma^3(x-a)(x-b)(c-a)(c-b)\) from the two signed ordinal gates. Each removed factor is verified exactly and is genuinely nonzero. These four \(s\)-parents have respective exact degrees \(3,5,4,6\) and pole degree two.

## Complete actual \(d_2=0\) fiber

The exact rational \(\gamma\)-quartic \(d_2\) has full degree and nonzero leading coefficient at \(p=1031,t=752,u=316\); the full factor degrees are \(1,1,2\). The two defining coefficient-field roots are simple and come from disjoint extensions of degrees two and three. At each main field the terminal polynomial retains its full pole degree three, so actual \(r\) is integral after actual \(\gamma\). Its complete irreducible factor slots \((\deg\gamma,\deg r)\) are \((1,3),(1,3),(2,1),(2,2)\). In each, at least one of the literal/ordinary \(s\)-parents retains full degree and their joint gcd is one. Actual \(s\) would therefore have an integral residue but cannot be a root. No reduced zero is dropped under an original-field nonzero guard; none of the tableau entries or weights is assumed to have good reduction.

Run `python3 d2_atlas.py` with `python-flint==0.9.0`. The replay is standalone. The two native scalar gates passed Lean and matched Mathlib `4.36.0`. The nonzero \(d_2\) noncubic chart is separate. The unrestricted strict SDIRK8 interval remains **10–11**.
