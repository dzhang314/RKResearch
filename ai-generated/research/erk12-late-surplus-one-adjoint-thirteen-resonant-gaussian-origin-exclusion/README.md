# A Gaussian resonant label requires the second cubic disagreement at a positive fixed abscissa

**Theorem.** In the remaining real thirteen-clock, nineteen-stage minimal-donor chart, if \(e=2s\) is Gaussian then the second cubic-varying label must be a **positive fixed abscissa**. The [nonfixed case is excluded](../erk12-late-surplus-one-adjoint-thirteen-resonant-gaussian-nonfixed-exclusion/README.md). This argument eliminates zero among the seven fixed possibilities. It makes no assertion about the six remaining positive fixed alternatives or the unrestricted nineteen-stage problem.

Suppose the second disagreement occurs at the origin. At this rank-two fixed fibre its two cubic classes are \(0,k\), \(k\ne0\). Every sixth-grade defect is a multiple of \(v\) there, by the nonzero localized fixed mass annihilating all defects. Every positive fixed stage is individually truthful. In units of \(s=e/2>0\), the five nonfixed clean labels are \(1,2\), the two ordinary Gaussian abscissae, and one further non-Gaussian \(x\). Write \(B(z)=z^2(z-2)^2/4,\ P(z)=z^2(z-2)/4,\ J_0(z)=z^3(3z^2-15z+20)/48,\ D_0(z)=-(z-2)(z+7)/4,\ K=J_0+D_0P\).

## Both origin classes and all five nonfixed labels come before any positive fixed row

The origin begins with \(v=0\) and cannot change until the fourth distinct nonzero clean label has appeared. Before the third the scalar moment of \(X(X-1)(X-2)\) gives \((z-2)v=B(z)\), including at zero. Once the third label \(l\) appears, it is nonvarying with \(v=P(l)\), and the [original three-predecessor quartic identity](../erk12-late-surplus-one-adjoint-solitary-offgauss-four-clean/README.md) on a repeat at \(z=0\) still forces \(v=0\). Induction up to the first such purported change proves the claim, allowing arbitrary changing classes at 2. Hence the first four distinct nonzero clean labels are aligned and have \(\chi=K(z)\); on 2 both classes have \(\chi=1/3\).

The first positive fixed row \(y\) cannot have at most four distinct nonzero clean predecessor labels. On all their physical occurrences \(z(z-2)v=zB(z)\), including repeats at 2. The same equality holds at **every** origin occurrence, even if its cubic has since changed, because both sides vanish at \(z=0\). The fixed row has zero total coefficient on the dirty site, is truthful on scalar polynomials through degree five, and annihilates the fifth-grade input \(Z(Z-2I)\mathbf v\). This would force \(\int_0^y zB(z)\,dz=0\), strictly impossible for \(y>0\). Thus all five labels occur before the first positive fixed stage.

By the [regular-Gaussian theorem](../erk12-late-surplus-one-adjoint-thirteen-regular-gaussian-exclusion/README.md), some ordinary Gaussian must have \(v\ne P\). It can only be the fifth label \(b\); the other ordinary Gaussian \(a\) and the extra numerical label \(x\) occur, in either order, third and fourth. If the nonzero cubic class at the origin were still unobserved before \(y\), then the fixed row would see a single mismatch only at the ordinary Gaussian \(b\). At its first occurrence \(\chi_b=J_0(b)+D_0(b)v_b\) because all predecessors were aligned. The [single-mismatch fixed-row obstruction](../erk12-late-surplus-one-adjoint-solitary-single-gauss-prefix/README.md) then forces the ratio of the physical ordinary Gaussian \(sb\) to the physical fixed \(sy\) to have degree three over \(\mathbb Q\); both lie in a common quadratic tower. Therefore the second origin class occurs before the first positive fixed row as well.

## The marked profiles have no free parameter besides the last non-Gaussian clock \(x\)

Now \(g=Z(Z-2I)\mathbf v\) is constant on all fibres and has zero Gaussian mean. Its scalar polynomial on \(1,2,a,x\) is \(S(z)=zB(z)\). At \(b\) its actual value is \(g_b=-\omega_aS(a)/\omega_b\), so \(v_b=g_b/(b(b-2))\) is known. Let \(\psi=\chi+\lambda(Z-2I)\mathbf v\) be the other fifth-grade fibrewise-constant defect. At the origin this constant is zero, since every defect there is a multiple of the varying cubic. There are two possible values of \(\lambda\):

* If the first nonzero origin read precedes the first \(b\), its predecessors were aligned and \(\chi_0=D_0(0)v_0\) there, just as on the earlier zero class. Constancy gives \(\lambda=D_0(0)/2=7/4\).
* If it comes after \(b\), then \(\chi_b=J_0(b)+D_0(b)v_b\) on the ordinary Gaussian. The Gaussian mean gives
\[
        \lambda=-\frac{\omega_e/3+\omega_a K(a)+\omega_b\chi_b}
                         {\omega_a B(a)+\omega_b(b-2)v_b}.
\]
The denominator is \(\omega_a B(a)(b-a)/b\ne0\).

In both cases \(\psi\) agrees with \(T(z)=K(z)+\lambda B(z)\) on \(1,2,a,x\); the Gaussian mean fixes \(\psi_b\). Both \(\psi\) and \(g\) vanish on the changing origin, so their polynomials \(T,S\) agree with their true values there as well.

On the five nonfixed clean labels let \(D\) multiply by their numerical abscissae. The constant grade-six space is \(W=\operatorname{span}(g,Dg,\psi,D\psi)\); its other global generator \(\mathbf d\) is supported on the dirty fibre. The fixed marker \(F(sz)\), \(F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1)\), is constant on both varying fibres, including the origin, and belongs to \(W\) on these five labels. The two primitives formed by interpolating \(g,\psi\) on these labels and zero at the origin also lie in \(W\): the [corrected scalar moment discrepancy](../erk12-late-surplus-one-adjoint-thirteen-two-fibre-primitive-exclusion/README.md) takes the primitive values on the observed prefix, and **both actual origin classes** appear there with the same primitive value zero. Constancy thus extends to the whole local two-dimensional origin fibre. The same argument applies at 2.

As in the [four-known-node determinant argument](../erk12-late-surplus-one-adjoint-thirteen-gaussian-first-clock-exclusion/README.md), the four rows \((g_z,z g_z,\psi_z,z\psi_z)\) at \(1,2,a,b\) are invertible in every case. Interpolate the values of each candidate marker in those four columns and test its predicted value at \(x\). For the primitive of \(S\) or \(T\), correct its input at \(b\) by the degree-five cardinal polynomial
\[
               \frac{M(z)(z-x)}{M(b)(b-x)},\qquad
                         M(z)=z(z-1)(z-2)(z-a).
\]
After clearing \(b-x\) before integration the two residuals have degree at most seven; the marker residual has degree at most six. All have the exact characteristic-zero factor \(M(x)\) because \(S,T\) agree with the true values at \(1,2,a\) and vanish at zero. Remove it, since all five nonfixed labels are distinct and nonzero.

For five donors, six ordered choices of \(e,a\), and both positions of the changed origin class, the replay finds a full-degree marker quadratic and two cubics with joint gcd one in each of the 60 cases. At the common fixed-field place all known divisions are units; the unit leading quadratic coefficient makes a hypothetical characteristic-zero common root integral at an extending place, impossible by the gcd. This rules out the origin as second varying abscissa.

Run the pinned input verifier and the exact Python replay with SymPy and python-flint.
