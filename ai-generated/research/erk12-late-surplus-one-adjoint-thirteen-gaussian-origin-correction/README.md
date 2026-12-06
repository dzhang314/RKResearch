# Corrected origin verification and transfer to a Gaussian first clean abscissa

**Correction.** On the changing-origin branch the constant fifth-grade defect has values \(g_z=z(z-2)v_z\). Thus \(v_b=g_b/[b(b-2)]\) at the last ordinary Gaussian. This is the formula stated in the [earlier proof](../erk12-late-surplus-one-adjoint-thirteen-resonant-gaussian-origin-exclusion/README.md), but that packet's replay, manifest 95ac3cff8b3d3d71196ca1557111b580e94ba2c92c8057f8b9e03a89329be2bc, used \((b-1)(b-2)\) in reconstructing \(v_b\). That value enters the fifth-grade profile if the second origin class occurs after the last Gaussian. With the correct denominator, **all 60 original cases still have a full-degree quadratic and two full-degree cubics of joint gcd one**. The original conclusion, and conclusions using it, do not change. The published historical file need not be altered.

**Extension.** In the same real nineteen-stage, thirteen-clock minimal-donor chart the second cubic-varying label cannot be the origin if the first nonzero clean abscissa \(s\) is Gaussian, either. Its Gaussian index is outer: at the midpoint \(e=2s=t\) would be fixed. Here \(e\) is non-Gaussian by the [Gaussian-resonance exclusion](../erk12-late-surplus-one-adjoint-thirteen-gaussian-resonance-exclusion/README.md); alternatively the normalized three-node rule shows directly that double an outer Gaussian abscissa is never another Gaussian abscissa.

We use the original proof's two chronological alternatives without changing any tableau. The normalized Gaussian label that is known from the outset is now \(j=1\) instead of \(j=2\). The five nonfixed clean labels are \(1,2,a,b,x\) with \(a,b\) the two other Gaussian sites and \(x\) non-Gaussian. The actual origin cannot change before four distinct nonzero clean labels have appeared by the original cubic/quartic induction. These four are aligned. All five precede the first positive fixed row, because \(z(z-2)v\) agrees with \(zB(z)\) beforehand if only four have appeared, even at a changed origin, and the truthful fixed row would then integrate the latter to zero. Here \(B(z)=z^2(z-2)^2/4\). The regular-Gaussian nonalignment theorem makes the last label the ordinary Gaussian \(b\); \(s\) is aligned at label 1. The second origin class also precedes the first positive fixed row: without it the sole mismatch would be at \(b\), forcing the ratio of two physical fixed-field abscissae to have degree three over the rationals, contrary to their common quadratic tower.

For the two choices \(j=1,2\) the amended Gaussian averages can be written at once. Let \(S(z)=zB(z)\), \(K(z)=J(z)+D_0(z)P(z)\) as previously defined, and \(\omega_j,\omega_a,\omega_b\) be the proportional Gaussian weights. Then
\[
   g_b=-\frac{\omega_j S(j)+\omega_a S(a)}{\omega_b},\qquad
   v_b=\frac{g_b}{b(b-2)} .
\]
If the origin changes before \(b\), the coefficient \(\lambda\) in \(\psi=\chi+\lambda(Z-2I)\mathbf v\) is \(7/4\). Otherwise all cubic inputs at \(b\) are still aligned, so with \(\chi_b=J(b)+D_0(b)v_b\),
\[
 \lambda=-\frac{\omega_jK(j)+\omega_aK(a)+\omega_b\chi_b}
                  {\omega_jB(j)+\omega_aB(a)+\omega_b(b-2)v_b}.
\]
The replay checks the denominator and the original four-by-four interpolation determinant for each assignment. On the aligned labels write \(T=K+\lambda B\); on \(b\), \(\psi_b=-(\omega_jT(j)+\omega_aT(a))/\omega_b\). The remaining argument is precisely the original fixed-marker and two corrected primitive determinants. The characteristic-zero residual bounds after removing the known collisions are \(2,3,3\); the reduced polynomials have these full degrees with joint gcd one for all 40 new choices as well. No unknown stage coefficient is assumed integral. This is a scoped exclusion, not a stage-bound improvement.

Run the shared verifier and the exact Python replay with SymPy and python-flint.
