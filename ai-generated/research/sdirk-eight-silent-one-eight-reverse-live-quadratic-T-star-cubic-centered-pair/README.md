# Star cubic fourth/fifth: pair midpoint cannot equal the early midpoint

Over characteristic-zero fields, this excludes the actual star cubic pair \(s+y=4\) in the same strict ten-stage SDIRK8 one-defect nine-distinct chart as the [symmetric head pencil](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-sixth-coefficient-zero/README.md). The first physical stage is ordinarily and reversely silent and is the sole nonzero quadratic defect; physical eighth is the only other ordinarily silent stage and is actually reverse-live. The four early actual amplitudes are nonzero and cubic, \(h_i=H_4(c_i/\gamma)\) for \(i=2,3,4,5\). The ordinary/reverse profile has \(\deg T=2\), \(S=(X-\rho)\ell_4+\eta\ell_3\), \(\eta\ne0\). No Gauss contact is used, and actual \(h_6\), \(h_7\) are not prescribed.

The early star clocks are \(a=\gamma(2+2t)\), \(b=\gamma(2-2t)\), \(2t^2=1\), and actual middle clocks are \(q=\gamma s=c_4,\ q_5=\gamma y=c_5\). With the same calibrated \(D(Y)=d_2Y^2+d_1Y+d_0\) as the [literal fifth graph](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth), the cubic amplitude implies \(d_2(s+y)+d_1=0\). Under \(s+y=4\) the exact full polynomial identity is
\[
 70(d_1+4d_2)=210\gamma^3-90\gamma^2+15\gamma-1 .
\]
The replay verifies this identity before reduction, directly from
\(\ell_4(\gamma Y)=L(Y)H_4(Y)+(Y^2-4Y+2)D(Y)\), with no candidate relation assumed in that identity. Thus \(\gamma\) is algebraic and lies on the displayed cubic.

Write \(\theta=(q-2\gamma)^2\). The actual two middle clocks are the root set of
\[
 Q_\theta(X)=(X-2\gamma)^2-\theta=(X-q)(X-q_5).
\]
Under the actual centered condition the early midpoint is the middle midpoint; **no other tableau symmetry is asserted**. The pair still has two distinct actual physical clocks. In particular \(\theta\ne0\), and its guards are shared across either literal orientation of the middle pair. The true earlier head graph pivot yields
\[
 D_*^{\rm head}=\gamma^2D(s)=d_2\theta+\gamma^2(d_0-4d_2)\ne0.
\]

Use the same five logical rows as in the [four-head interpolation](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-sixth-coefficient-zero/README.md#five-rows-on-the-genuine-homogeneous-shape), with the newly determined **monic** \(Q_\theta\) replacing that packet's nonmonic quadratic. Explicitly, with \(B=(X-a)(X-b)\), \(K=8\gamma^3H_4(X/\gamma)\), \(U=2(X-3\gamma)S\bmod B\), \(z=\gamma T(x)/S(x)\), and \(x=1-\gamma,\ c=x-\gamma u\), first set \(F=B(x)U+B(zS(x)-U(x))=\gamma B(x)T\). The true rear amplitude ratio gives \(kF(c)-2B(x)zS(c)=0\). The two coefficients of the ordinary remainder of \((K F-8\gamma^4B(x)S)/B\) modulo \(Q_\theta\) give two more rows. Reconstruct the two remaining coefficients of the genuine cubic cofactor \(R\) by the adjugate of multiplication by \(K^2\) modulo \(Q_\theta\) as in the companion. Its determinant \(H_*\) is a true unit because \(K(q),K(q_5)\ne0\). The last two rows are the signed ordinary cofactor reads at \(x,c\). No division by a shape pivot is used and neither true middle amplitude is continued at later holes.

The exact calculation takes place in the quotient by the two *monic* relations for \(u\) and \(\gamma\), with \(\theta,z\) free. It does not require the degree-nine rational tensor product to be a field. Every computation descends to any original characteristic-zero point. Use the three-by-three minors with zero-based row labels \((0,1,2),(1,2,3),(1,2,4),(0,1,3),(0,1,4)\) and pair the first with each of the other four in exact \(z\)-resultants. The raw \(\theta\)-degrees \(16,22,20,20\) reduce to \(8,10,10,10\) after proved source factors:
- \(D_*^{\rm head}\ne0\) by the paid fourth head tilt;
- \(H_*\ne0\) by the four genuine nonzero cubic head amplitudes and distinct middle clocks;
- \(Q_\theta(x),Q_\theta(c)\ne0\) by actual ordinary clock distinctness.

The code also tries the already true \(\theta\) and \(\theta-2\gamma^2\) factors, finding neither in the parents. The latter is a true unit as \(Q_\theta\) and \(B\) cannot share an actual node. All exact divisions multiply back before any reduction; no reduced-zero factor by itself is discarded.

At \(p=241\) take the simple \(u=167\) place of the irreducible fixed gap cubic. The exact \(\gamma\) cubic has \(p\)-unit leading coefficient and all three roots \(116,147,185\) are simple. The original \(\gamma\) is integral and at one of these roots over the chosen place, regardless of the algebraic relation between \(u,\gamma\) over \(\mathbb Q\). The four raw and four final exact degrees are preserved in **all three** modes, so actual \(\theta\) would be integral there. In every mode the first two reduced \(\theta\)-parents already have Bézout gcd one. This excludes all actual \(\theta\)-fibers without claiming integrality or uniqueness of an unknown ratio \(z\).

Run `python3 centered_exact.py 241` using `python-flint==0.9.0`. It reconstructs the exact parents and outputs the three Bézout coefficient vectors between the finite-vector markers. Compare these with the vectors in [the portable Lean check](../../lean/RKCert/ReviewedNative/SDIRK8StarCubicCenteredFinite.lean). That standalone Init file kernel-computes the fixed gap relation, the three diagonal residues, degree-8 and degree-10 leading units, and all coefficients of each modular Bézout identity. It uses `decide`, not native evaluation, and was checked on Lean 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. The exact rational projections and physical-chronology adapter are source-level. The unrestricted strict SDIRK8 interval is still **10–11**.
