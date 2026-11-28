# Corrected regular arithmetic actual seventh and actual silent eighth

This excludes the [corrected nonagreement shared-quintic chart](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole-literal-closed/README.md) over any characteristic-zero field, for the regular arithmetic front \(\Delta_{ab}\ne0,\ J(s,y)\ne0\), actual common-root hole \(r=c_7\) and actual **ordinarily silent eighth** \(\zeta=8\). Physical one is ordinarily and reversely silent with the only quadratic defect. Among the other nine distinct physical clocks eight are ordinarily active; eighth is actually reverse-live. At seventh the real amplitude and reverse read are zero, but \(H(r)\ne0\). Sixth is physical nonhole and has \(h_6=H(c_6)\). There is no order or positivity assumption. An ordinarily weighted arithmetic eighth at general \(u\) is a separate chart.

## Fraction-free physical gap

In the [reverse-column primitive](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole7-arithmetic-regular-star8-closed/README.md#new-paid-reverse-column-primitive), use the actual support of \(A\boldsymbol e_7\) and the quadratic probe \((X-c_9)(X-c_{10})\). Since eighth has zero ordinary weight, this probe pays exactly the seventh-site diagonal \(\gamma\). The polynomial primitive transfer uses no ordinary moment above degree seven. Write \(x=c_{10}=1-\gamma,\ c=c_9,\ u=(x-c)/\gamma,\ \xi=(1-r)/\gamma\). It gives
\[
 3(\xi^2-4\xi+2)u=2(\xi^3-6\xi^2+9\xi-3).
\]
The denominator is genuinely nonzero: the cubic on the right equals \((\xi-2)(\xi^2-4\xi+2)+1-\xi\), and \(\xi=1\) is not a zero of the quadratic. Thus for the **physical gap** \(v=x-c\) and \(\rho=1-r\),
\[
 L v=N,\qquad
 L=3(\rho^2-4\gamma\rho+2\gamma^2)\ne0,\qquad
 N=2(\rho^3-6\gamma\rho^2+9\gamma^2\rho-3\gamma^3).
\]
This is not a reverse-root placement at the silent clock. The slope is licensed over the original field before any finite reduction.

The true silent-eighth rear pays
\[
 (u-2)H(x-\gamma u)-(2u+(1+2u-u^2)(u-2))H(x)=0 .
\]
It follows from the actual \(c_8=x+\gamma(1+2u-u^2)(u-2)/2\) and the paid affine relation \((x-c_8)H(c)=(1+2u-u^2)(c-c_8)H(x)\). Use the nonzero actual terminal gap \(u\) for the polynomial division by \(u\), and multiply by \(\gamma^2\). For \(h_4=[X^4]H\), the resulting exact quartic in the physical gap is
\[
 P(v)=H(x)(v^2-4\gamma v+2\gamma^2)
      +\gamma^2(v-2\gamma)\bigl(-H'(x)+H''(x)v/2-H'''(x)v^2/6+h_4v^3\bigr).
\]
The replay verifies this polynomial identity, not merely agreement on selected values. Scale \(H\) by the regular \(\Delta=\Delta_{ab}\), so \(H=n_\alpha L_4+n_\beta K_3(X,r)\) in the calculations. Then the homogeneous quartic substitution
\[
 B_8(r,\gamma)=\sum_{i=0}^{4} [v^i]P \,N^i L^{4-i}=0
\]
has exact \((r,\gamma)\) bidegree \((15,17)\). No factor is removed from \(B_8\); no division by a possibly reduced slope is needed to project. The [new native gap module](../../lean/RKCert/ReviewedNative/SDIRK8HoleSevenSilentEighthGapProjection.lean) proves the physical-gap transformation, homogeneous quartic substitution and two-row determinant over commutative rings.

## Exact first-five diagonal and true leading locus

Use the [genuine first-five projection](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole7-arithmetic-regular-star8-closed/README.md#full-ordinary-star-exclusion), with \(Q_4(s)\), \(B_5=\operatorname{Res}_y(Q_5,F_5)/\gamma^2\) and
\[
 S_0(r,\gamma)=\operatorname{Res}_s(Q_4,B_5)/
                     (\gamma^{19}n_\alpha^3n_\beta^4).
\]
Its exact bidegree is \((30,59)\), and all displayed factors are genuine nonzero \(\gamma,n_\alpha=\Delta\alpha,n_\beta=\Delta\beta\). Only the original physical \(2,3,4,5\) enter it. The actual sixth-hole resultant is not used.

The padded \(\Gamma=\operatorname{Res}_r(S_0,B_8)\) has formal degree cap \(30\cdot17+15\cdot59=1395\). The portable replay certifies **exact degree 1365**:
1. Scale each rational input by a nonzero rational constant and switch to the integral basis \(u_0=2t,\ u_0^2=2\). In this basis \(\lvert a\rvert+2\lvert b\rvert\) is submultiplicative on \(a+b u_0\). Summed over polynomial coefficients it bounds the absolute values of the two coordinate arrays.
2. The product of the Sylvester-row sums bounds every determinant coefficient, including on actual degree drops. The certified twice-height has bit length \(5739\).
3. Use \(95\) split primes near \(2^{61}\), checking both signs of \(u_0\). At each place use \(1396\) distinct diagonal interpolation nodes and the **padded** scalar resultant. If one input drops degree at a node, keep its prescribed Sylvester degree using the correct signed leading-coefficient power of the other. If both drop, the prescribed determinant is zero. Balanced Lagrange interpolation reconstructs the whole finite polynomial.
4. The product modulus exceeds twice the coefficient bound, so centered two-coordinate CRT determines the full exact coefficient vector. Only the rational scalar normalization is undone. Its independent reduction at \(p=1009,t=285\) equals the direct complete small-prime padded resultant and retains degree 1365 with nonzero constant. This gives a unit leading coefficient at that place.

The exact joint leading locus \(\Lambda\) is the monic gcd in \(\mathbb Q(t)[\gamma]\) of the two \(r^{30},r^{15}\) coefficients of \(S_0,B_8\), respectively:
\[
 \Lambda(\gamma)=\gamma^3+(12t/7-10/7)\gamma^2+(1-7t/5)\gamma
                      +37t/140-157/840.
\]
In the exact original coefficient field,
\[
                  \Gamma=n_\beta^{18}\,\Lambda\,Z,\qquad \deg Z=1290 .
\]
The exact factorization is verified by multiplication. Only \(n_\beta^{18}\) is removed on a source guard. The two remaining pieces, their direct reductions and their coprimality are independently checked at \(1009\). Thus an actual reduced gamma in a \(\bar\Lambda\) field really comes from \(\Lambda(\gamma)=0\), not a speculative degree drop. There the original \(r\)-parents are genuine degrees \(29,14\) and the reduced degrees are full with gcd one. Both simple \(\bar\Lambda\) factors (degrees one and two) are thereby excluded, with \(r\) integral even in this exceptional case. The entire \(Z\) branch is retained with its full degree, including every large finite component.

## All regular fibers and true signed tail

There are \(22\) simple \(Z\) fields. Here the two \(r\)-parents remain full degrees \(30,15\) and have linear gcd. The two \(s\)-parents \(Q_4,B_5\) remain degrees \(2,9\) with linear gcd. Every \(y\) parent \(Q_5,F_5,A_5,T_5\) retains degree two. Sixteen fields have gcd one in \(y\); the other six have linear gcd and respective residue degrees \(1,2,7,34,47,821\). Then \(L\) is checked to be a unit in each; the signed tests use \(c=x-N/L\), with the true quartic checked at this value.

The [actual literal sixth affine gate](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole7-arithmetic-j0-closed/README.md#true-sixth-condition-affine-after-its-four-actual-pads) uses the true predecessor amplitudes, never zeros \(h_6\), and has unit leading coefficient in each of those six fields. It recovers \(\omega=c_6\) without substituting \(r\). With \(N_4(X)=\prod_{i=2}^5(X-c_i)\) and \(E=N_4(X)(X-x)(X-c)\), the actual ordinary nonhole product is
\[
                     D_7=E(X)(X-\omega).
\]
There is **no** physical eighth factor and no ordinary-eighth shape is imposed. The [corrected signed rule](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-signed-nodal/README.md) pays \(I_r(D_7)=0\) and constant signed divided difference. Let
\[
 \mathcal J(P)=H(r)I(P)-I(H)P(r),\quad j_i=\mathcal J(X^iE),
 \quad m_i=\mathcal J(X^iH),\quad e_5=[X^5]E .
\]
The three rows acting on \((\omega,1)^{\mathsf T}\) are
\[
 (-j_0,j_1),\qquad (h_4j_1,m_4-h_4j_2),\qquad
 (-m_4+h_3j_1+h_4j_2,e_5m_4+m_5-h_3j_2-h_4j_3) .
\]
The higher formal integrals in these coefficient identities are divided-difference coefficients, not claims of ordinary precision eight or nine. The first pair has nonzero determinant in every remaining field. As a separate check, at the uniquely recovered actual \(\omega\) all three values are nonzero, as is the independent terminal value
\[
 H(c)N_4(c)(c-\omega)+H(x)N_4(x)(x-\omega).
\]
The terminal equality is licensed by actual \(b_9=b_{10}\) and the signed barycentric law on the two distinct endpoint sites; no weight of physical eighth is inverted.

These checks apply to any characteristic-zero candidate. Its necessarily algebraic gamma is integral from the full-degree diagonal at the specified simple place of \(\mathbb Q(t)\). For either exact leading branch its applicable full-degree parent gives integral \(r\), then \(Q_4,Q_5\) give integral \(s,y\) in the relevant regular fields, and the genuine slope \(L\) and literal affine condition supply integral \(c,\omega\) where needed. Each step may extend the place to a finite coefficient extension. No reduction of hidden tableau entries or weighted good reduction is assumed.

## Replay and remaining chart

Run `python3 check_silent_seventh_closed.py` with `python-flint==0.9.0`. It rebuilds everything including the bounded CRT (about \(13\) seconds in the verified run); no coefficient dump, cache, archive or network is needed. Three native scalar lemmas were checked on Lean and matching Mathlib `4.36.0`. The spectral scalar extraction and full arithmetic are source-level. Together with the [regular star and arithmetic fixed-gap closure](../sdirk-eight-silent-one-eight-reverse-live-affine-shared-quintic-hole7-arithmetic-regular-star8-closed/README.md), the remaining regular arithmetic-front actual seventh branch is ordinary arithmetic eighth with \(u\notin\{1,2\}\). The unrestricted strict SDIRK8 interval remains **10–11**.
