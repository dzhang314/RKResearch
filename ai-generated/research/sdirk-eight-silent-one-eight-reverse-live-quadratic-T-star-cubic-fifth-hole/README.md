# Actual star cubic fifth with a genuine ordinary fifth hole

This excludes the star-front \(h_5=0,\ h_5=H_4(y)\) branch, \(y=c_5/\gamma\), in the ten-stage strict SDIRK8 one-defect nine-distinct chart over characteristic-zero fields. Physical first is ordinarily and reversely silent and is the sole nonzero quadratic-defect row. Physical eighth is the only other ordinarily silent row and is actually reverse-live. The fourth is ordinary with \(h_4\ne0\), \(\deg T=2\), and \(S=(X-\rho)\ell_4+\eta\ell_3\) with \(\eta\ne0\) after common scaling. The fifth is genuinely ordinary with actual zero cubic amplitude; an additional sixth or seventh shared root is allowed.

## Actual cubic timing and the two root rows

Use the [paid three-head pencil and actual fifth graph](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md). In star the normalized literal clocks are \(A_0=2+2t,\ B_0=2-2t,\ 2t^2=1\). Put \(s=c_4/\gamma\), \(a=\gamma A_0,\ b=\gamma B_0,\ q=\gamma s,\ q_5=\gamma y\), and \(c=c_9=x-\gamma u,\ x=c_{10}=1-\gamma,\ k=1+2u-u^2\). The degree-independent silent-eighth law fixes \(u^3-4u^2-u+2=0\). Write \(D(Y)=d_2(\gamma)Y^2+d_1(\gamma)Y+d_0(\gamma)\) for the actual Legendre pivot, nonzero at \(Y=s\).

The actual fifth discrepancy \(h_5-H_4(y)\) is zero, so its paid first graph forces \(P_A(s,y)=0\) using the true earlier pad \(E_3(y)\ne0\). Since the star \(R_A=1/4\), this gives \(D(y)=D(s)\), and actual distinctness gives
\[
              s=-y-d_1(\gamma)/d_2(\gamma),\qquad d_2(\gamma)\ne0.
\]
If \(d_2=0\) then \(d_1=0\), contradicted by their exact rational polynomial gcd one. Also \(h_5=H_4(y)=0\) fixes the actual \(y\) in the simple literal cubic \(y^3-9y^2+18y-6=0\).

At physical fifth the original signed ordinary relation forces both \(S(q_5)=0,\ T(q_5)=0\); this paid scalar rule is [native](../../lean/RKCert/ReviewedNative/SDIRK8QuadraticReverseActualFourthHoleScalar.lean). Thus there are two genuine linear shape rows \(S(q_5)\) and \(F(q_5)/\gamma^2\), where \(F=\Delta T\) is the physical three-head fit. The latter division is exact in the polynomial ring, and \(\gamma\ne0\). A canceled profile is not evaluated at the shared clock.

## Rank-safe degree-36 diagonal and all ratio fields

Take the cross product \(\boldsymbol U\) of those two rows on the ordered basis \((X\ell_4,-\ell_4,\ell_3)\). If their rank is two, \(\boldsymbol U\) is a nonzero multiple of the actual shape \((1,\rho,\eta)\); otherwise it is zero. Thus the homogeneous quadratic terminal equation
\[
                   2 S(c)F(x)-k S(x)F(c)=0
\]
is still necessary when evaluated at \(\boldsymbol U\), including rank loss. No nonzero first component of the cross product in reduction is assumed. The exact initial degrees in \((\gamma,y,s)\) are \((26,14,15)\). Remove only the exact true factors
\[
   \gamma^4(s-A_0)^3(s-B_0)^3(y-A_0)^2(y-B_0)^2(y-s)^2
                        (x-q_5)(c-q_5)H_4(s),
\]
leaving \((20,6,4)\). The removed factors are the actual distinct clocks, the strict nonzero diagonal, and the assumed real \(h_4=H_4(s)\ne0\). Substitute the actual \(s=-y-d_1/d_2\), multiply by \(d_2^4\), and reduce by the genuine \(y\) cubic. This gives an exact degree-36 polynomial in \(\gamma\), with no further factors removed.

At \(p=193\), both simple \(t=167,26\), \(u=88\), and all three simple literal \(y=173,134,88\) are checked. The two base fields for \(t,u\) are disjoint by their degrees. The actual \(y\) is integral and all its possible reductions occur in this complete set. The diagonal retains full degree 36 and is coprime to the \(d_2\) denominator at all six places. Thus actual \(\gamma,s\) would be integral. In all **26** full \(\gamma\) factor fields, append the two literal shared-root rows to the four original pencil rows. The original cubic ratio minor retains full degree three, making the actual \(z=F(x)/S(x)\) integral. The gcd of all maximal minors of the resulting six-by-three matrix is one in each field, retaining both top-row rank-loss possibilities. This excludes the actual shape without excluding a reduced “pole” by assumption.

Run `python3 hole_local.py` with `python-flint==0.9.0`. It reconstructs the exact diagonal, true guard divisions and local ratio certificates without other packet code. The native signed-hole and scalar pencil identities are in the linked companion modules on Lean/Mathlib `4.36.0`; chronology and this finite solver are source-level. Regular star with an actual noncubic fifth or with a cubic but nonzero fifth remains separate. The unrestricted strict SDIRK8 interval is **10–11**.
