# A quadratic reverse numerator cannot divide the pure cubic shape at any physical placement

In the strict ten-stage order-eight one-dirty-first, nine-distinct, ordinarily silent but reverse-live extra-site chart, let the reverse numerator \(T\) have degree two and the mixed numerator have degree three. It is impossible for \(T\) to divide \(S\). This applies to **every actual silent placement \(2,\ldots,8\)**, including both literal early fronts, over every characteristic-zero field. The proof uses no rear phase. It does not exclude a single common root or coprime \(S,T\). The global real interval remains 10–11.

## Which rows are holes, and what is actual there

After common scaling \(S=L_3\) is the shifted monic cubic Legendre polynomial. Its three distinct roots are \(1/2,(5+\sqrt{15})/10,(5-\sqrt{15})/10\). Write \(r\) for the root **not** in \(T\), which has the other two roots \(d_1,d_2\). The [low-degree signed cofactor](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-pure-cubic-silent8-closed/README.md#signed-low-degree-cofactor-valid-at-shared-roots) is valid before its later silent-eighth specialization:
\[
 \tau^2D_8=T^2L_4+S R_3,\qquad b_i h_iD_8'(c_i)=\mu T(c_i),\quad \tau=[X^2]T\ne0 .
\]
Thus each \(d_i\) is an actual ordinary clock, and its actual amplitude is **zero** because its ordinary weight and nodal derivative are nonzero. Neither is the distinct reverse-live silent site. On every other nonfirst stage the actual identity \(S(c_i)=T(c_i)h_i\) gives \(h_i=(c_i-r)/\tau\). No continued affine amplitude is used at either hole.

Write \(v^2=2\). The literal head has \(A=2+v,\ B=2-v,\ m=0\) or \(A=2+v,\ B=3+2v,\ m=(1+3v)/2\), with \(h_a=(A-1)/2,\ h_b=(B-1-m)/2\) nonzero at \(c_2=gA,c_3=gB\). The two literal stages cannot be the holes. Let \(L(Y)\) be their affine amplitude interpolant and \(K\) its root. Its slope is nonzero by the literal formulas (also \(g/\tau\ne0\)). Comparing \(L(Y)=(gY-r)/\tau\) gives \(r=gK\), with \(K,r\ne0\). Consequently all diagonals are among six source constants \(g=r/K\), counted per symbolic sign of \(v\). No search over real clock parameters is needed.

The [saturated pure-four basis](../../lower-bounds/characteristic-zero/sdirk_saturated_weighted_mirror_duality_20261123.md) and the [actual low-degree proof](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-pure-cubic-silent8-closed/README.md#literal-fourth-without-a-hole-denominator) give \(\boldsymbol h,C\boldsymbol h,L_4(\boldsymbol c)\) on the nine later rows. Indeed a dependence multiplied by \(T\) at all nine nodes gives \(dTL_4+(\alpha+\beta X)S=0\); degree six versus at most four forces \(d=0\), then \(\alpha=\beta=0\). The argument and literal predecessor moments do not use the position of the reverse-live site.

Physical fourth has cubic response \(H_4(s)\), \(s=c_4/g\), from the [true first two predecessor taps](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth). For each \(d_i\), the original value \(H_4(d_i/g)\) is nonzero, so fourth is not either hole. Its actual \(H_4(s)=L(s)\). Over the original field
\[
 H_4(Y)-L(Y)=[Y^3]H_4\,(Y-A)(Y-B)(Y-s_*),\quad
 s_*=3+(A+B)/2 .
\]
Actual distinctness excludes \(A,B\); thus \(s=s_*\).

## The two independent original fifth taps

All calculations are in \(K=\mathbb Q(\sqrt2,\sqrt{15})\). At the true fourth remove from each of the three columns \(A'h,\tau_4,L_4(c)\) its affine-times-\(h\) interpolation through rows two and three. Their fourth residuals are \(R_A,R_\tau,D\), with **no** quadratic clock pad divided in this normalization. At any prospective fifth with normalized clock \(y\) and actual amplitude \(b\), the [two true fifth graph equations](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth) require
\[
        F_A(y,b)=D V_A(y,b)-R_A V_L(y,b)=0,\qquad
        F_\tau(y,b)=D V_\tau(y,b)-R_\tau V_L(y,b)=0 .
\]
The source reconstructs \(V_A,V_\tau,V_L\) directly from the degree-zero, one and two actual predecessor moments by the inverse Vandermonde on \(A,B,s_*\). Those divisors are genuine distinct clocks. No inverse of \(D\) or \(b\) is taken.

For a hole fifth the two possible values are \(y=d_i/g,\ b=0\), not \(L(y)\). Their original \(F_A\) values are all nonzero in the source field. At every other fifth \(b=L(y)\). Both original tap polynomials in \(y\) divide exactly by \((y-A)(y-B)(y-s_*)\), nonzero at physical fifth, leaving two affine polynomials. Their fixed (1,1) Sylvester determinant is nonzero **over the original field** for all six symbolic choices. Hence there is no finite common root, and no true fifth in either branch. A finite prime is not used to infer an unsupported source divisor.

Run **two_shared.py** (python-flint 0.9.0) for the exact degree, multiplication-back, denominator and nonzero tests; the independent **direct.py** reconstructs both fronts and all three remaining roots at split primes 1129 and 1783. The [stock Lean receipt](../../lean/RKCert/ReviewedNative/SDIRK8PureCubicTwoSharedAllPlacements.lean) checks 12 exact finite determinant/guard records with both literal signs; the characteristic-zero source proof is separate.
