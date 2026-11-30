# The exceptional arithmetic spacings one and two do not occur at strict SDIRK7 width eight

Over characteristic-zero fields, in the already required all-active A/A chart, neither actual chronological spacing can be \(1\) or \(2\). In particular the remaining real problem has two unequal, genuinely quadratic border seed profiles. This reduces the real equality problem without changing its unrestricted stage interval.

Use the notation and chart guards of the [two-ended cuts](../strict-sdirk7-eight-real-visible-ghost/README.md), the [completed A/A entrance](../strict-sdirk7-eight-real-one-zero-tap/README.md), the [six nonzero border seed entries](../strict-sdirk7-eight-real-clean-third/README.md), and the [center-free pencil](../strict-sdirk7-eight-real-equal-spacing/README.md). Since the balanced all-active reverse preserves ordinary order, it is enough to fix the forward spacing \(u=1\) or \(u=2\). Equal spacings have already been ruled out. None of the arguments below divides by the middle pivot or a fourth-read coefficient.

Let \(H_s(X)=H_{\rm A}(s;X)\). For \(j=3,4\) form the determinant \(D_j(a,b,z)\) of the three columns
\[
 [H_a(X)^2,\ H_a(X)H_b(z-X),\ L_j(X)]
\]
at the literal three sites \(X=1,1+a,1+2a\), using the scaled shifted Legendre polynomials. Unnormalizing the seed polynomials from the rank proof multiplies both terms below by the same nonzero factor, so strongly necessary is
\[
 D=D_3(u,v,z)D_4(v,u,z)+D_4(u,v,z)D_3(v,u,z)=0.
\]
Use it together with the true \(Q=\langle F,G\rangle_0=0\), where \(F=(J-I)H_u,\ G=(J-I)H_v\). Specialize the actual pair before taking any resultant. For \(u=1\), remove \(z\) from \(Q\); for \(u=2\) no common \(z\) factor occurs. For both fixed spacings remove \(v^3\kappa(v)d(v)\) from \(D\); for \(u=2\) also remove \((v-2)^2\), allowed by the separate equal-spacing exclusion. These are exact polynomial divisions. Up to rational scalars the resulting degree pairs in \((v,z)\) are \((3,4),(11,10)\) for spaced 1 and \((3,4),(9,6)\) for spaced 2.

The exact full \(z\)-resultants have \(v\)-degrees \(74,54\), and, up to scalars, are respectively
\[
 v^2(v-1)^4(v-2)^5 f_{63}(v),\qquad
 (v-1)^2(v-2) f_{51}(v).
\]
The replay computes the resultants and checks these exact divisions and retained degrees. No irreducibility assumption on the rational residuals is needed. \(v=0\) and \(v=u\) are already excluded; on the unequal pair \(\{1,2\}\), the **exact** joint \(z\)-gcd of the true divided pair is one, checked in both orientations. A specialization degree drop has not been canceled as a symbolic leading denominator.

For each residual, work over \(O=\mathbb Z_{(11)}\). The full \(v\)-degree and the leading coefficient in \(z\) of the selected \(Q\) both persist: the latter is nonzero in every residue field of the full residual. Form the finite free algebra on \(v,z\) with the unit-normalized monic residual and unit-normalized monic \(Q\); \(D\) selects joint points. In each geometric residue component the exact finite-field \(z\)-gcd is linear. The roots of the degree-63 residual have residue degrees \(1,1,1,2,5,21,31\) without listing a repeated component twice; the degree-51 residual has degrees \(2,2,22,25\). Every joint root has nonzero \(z\) and all interpolation guards. At that joint \(z\), construct the nine \(2\times2\) minors of the actual affine border matrix in \(\sigma\). All have degree at most two. Their nine-by-three coefficient matrix has rank three in **every** residue field. It cannot annihilate the column \((1,\sigma,\sigma^2)\) for any \(\sigma\), including one in a larger field.

For the lift, a guard and \(D\) generate the unit ideal modulo 11 in the finite algebra, since no geometric joint point kills the guard. Multiplication on the finite free algebra therefore yields a full-size unit minor modulo 11, lifting surjectivity to \(O\) and to the rationals. Thus interpolation denominators are legitimate in the selected rational algebra. After clearing these guards, the list of all three-row coefficient determinants, together with \(D\), likewise has no common geometric residue point. The same lift excludes a characteristic-zero joint point with all coefficients of rank at most two, regardless of the reduction of the hypothetical \(\sigma\). Repeated factors in a residue algebra do not affect this ideal argument; every maximal residue field is checked. This is not an argument from a missing \(\mathbb F_{11}\)-rational tableau or from overlap of separate projections.

Run `python3 -B check-exceptional.py` with Python 3 and SymPy and the adjacent endpoint-match, equal-spacing and their predecessor sources. `QuadraticPencilScalar.lean` proves the rank-three obstruction leaf in module-style Lean. The exact resultants, finite fields and the connection to actual order seven are checked/written here, not a native unconditional HasOrder theorem.
