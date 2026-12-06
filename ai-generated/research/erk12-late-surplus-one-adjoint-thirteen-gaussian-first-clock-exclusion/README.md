# When the resonant label is Gaussian, the first clean label cannot be the other cubic-varying fibre

**Theorem.** In the remaining real thirteen-clock nineteen-stage minimal-donor chart, let \(s\) be the first nonzero clean abscissa and \(e=2s\) the resonant abscissa. If \(e\) is Gaussian, then the second cubic-varying numerical label is not \(s\). The theorem does **not** assume that the first positive fixed stage is the minimal donor, or prescribe either regular Gaussian cubic. It excludes the coincident-secondary layout of the [earlier finite restriction](../erk12-late-surplus-one-adjoint-thirteen-gaussian-resonant-donor-finite/README.md) and the same layout beyond that restriction.

Suppose the two changing labels are \(s,e\). Both are nonfixed: the Gaussian triple avoids the fixed set and \(s=e/2\) is not fixed in any of the 15 choices. Before the first positive fixed row \(y\), both changing classes on each varying label must already have appeared. The [four-label chronology](../erk12-late-surplus-one-adjoint-thirteen-two-fibre-first-fixed/README.md) rules out only four distinct nonzero predecessors here: \(s/y\) belongs to the fixed Gaussian field of degree dividing eight, but the four-label case would require the second varying clock to be the *third*, not the first. Thus all five nonfixed clean abscissae and all four changing classes precede this first fixed row. We may use the primitive restriction without knowing which fixed abscissa it is.

## One ordinary Gaussian cubic is known and the other is determined by it

Use normalized \(z=c/s\). The cubic at label 1 cannot change before the fourth distinct nonzero clean label has appeared. Before the third new label, the clean scalar moment of \(X(X-1)(X-2)\) forces \((z-2)v=B(z)=z^2(z-2)^2/4\). Once the third label \(l\) is present, its first cubic is \(P(l)=l^2(l-2)/4\). The [original quartic identity](../erk12-late-surplus-one-adjoint-solitary-offgauss-four-clean/README.md) at \(z=1\) forces \(v=P(1)\) on every repeat while the only nonzero predecessor labels are \(1,2,l\), since \(1\ne l\). Therefore the first four distinct nonzero labels really have the initial aligned data \((z-2)v=B(z)\) and \(\chi=K(z)\), including both classes at 2 where \(\chi=1/3\).

At least one of the two regular Gaussian sites must depart from the cubic formula by the [Gaussian exclusion](../erk12-late-surplus-one-adjoint-thirteen-regular-gaussian-exclusion/README.md). The first four labels are consequently \(1,2,a,x\), up to exchanging \(a,x\), where \(sa\) is the aligned regular Gaussian, \(sx\) the remaining non-Gaussian nonfixed abscissa, and the fifth clean label \(sb\) the other regular Gaussian. Use \(J_0(z)=z^3(3z^2-15z+20)/48,\ D_0(z)=-z^2/4-5z/4+7/2,\ K=J_0+D_0P\).

Put \(S(z)=(z-1)B(z)\). The constant fifth-grade defect \(g=(Z-I)(Z-2I)\mathbf v\) equals \(S\) on \(1,2,a,x\). At \(b\), put \(g_b=-\omega_a S(a)/\omega_b\), fixed by the zero Gaussian mean. Consequently \(v_b=g_b/((b-1)(b-2))\) is known and differs from \(P(b)\). The defect \(\psi=\chi+\beta(Z-2I)\mathbf v\), with \(\beta\) the affine slope of \(\chi\) as a function of \(v\) on 1, is constant on both varying fibres.

There are only two possibilities for this slope.
* If the second cubic class at 1 appears before the first \(b\), both its first read and its first-changed read have aligned predecessors. Evaluating \(\chi=J_0(1)+D_0(1)v\) on these two classes gives \(\beta=D_0(1)\).
* Otherwise the first \(b\) still has aligned predecessors and \(\chi_b=J_0(b)+D_0(b)v_b\). The true zero Gaussian mean of \(\psi\) gives
\[
         \beta=-\frac{\omega_e/3+\omega_aK(a)+\omega_b\chi_b}
                        {\omega_a B(a)+\omega_b(b-2)v_b}.
\]
The denominator equals \(\omega_a B(a)(b-a)/(b-1)\), nonzero by distinctness and the nonzero Gaussian weights.

In either case \(T(z)=K(z)+\beta B(z)\) gives the actual \(\psi\) on \(1,2,a,x\). At \(b\) its value is \(\psi_b=-(\omega_e/3+\omega_aT(a))/\omega_b\). Thus \(g,\psi\) at each of the four *known* nodes \(1,2,a,b\) are completely determined; at \(x\) their values are simply \(S(x),T(x)\). The matrix with rows \((g_z,z g_z,\psi_z,z\psi_z)\) at these four known nodes is invertible for every case, as checked at the compatible fixed-field place. This allows every element of their four-dimensional span to predict its value at \(x\) from its four known values.

## A degree-two marker and two degree-three primitive constraints

For a vector of four given values \(v\) at \(1,2,a,b\), solve this four-by-four system for coefficients \(A,B_1,C,D\) and set
\[
                       R_v(Z)=(A+B_1Z)S(Z)+(C+DZ)T(Z).
\]
It gives the predicted value \(R_v(x)\). At \(b\) the polynomials \(S,T\) need not give the actual \(g_b,\psi_b\); the coefficient solve uses those actual values.

Apply this first to the fixed marker \(F(sZ)\) of the [preceding primitive theorem](../erk12-late-surplus-one-adjoint-thirteen-two-fibre-primitive-exclusion/README.md). The residual polynomial has degree at most six. It vanishes at \(0,1,2,a\) identically and must vanish at the unknown \(x\). Divide by \(M(Z)=Z(Z-1)(Z-2)(Z-a)\), whose value at \(x\) is nonzero. This gives a necessary polynomial of degree at most two.

For the two primitive constraints, write \(V=S\) or \(T\), and \(\Delta=g_b-S(b)\) or \(\psi_b-T(b)\) respectively. The degree-five numerical interpolant through the origin and five nonfixed clean nodes is
\[
                 V(Z)+\Delta\,\frac{M(Z)(Z-x)}{M(b)(b-x)}.
\]
Its primitive values on those five labels lie in the same four-dimensional span. Multiply by \(b-x\) before integrating. The integrand is
\[
            bV(Z)+\Delta ZM(Z)/M(b)
                 +x\bigl[-V(Z)-\Delta M(Z)/M(b)\bigr].
\]
Integrate the two coefficient polynomials from zero, predict their values as above from the four known nodes, and subtract the predicted values. At \(Z=x\) their combined residual has degree at most seven in \(x\): both primitives have degree at most six and their fitted polynomials have degree at most six. The four structural factors \(M(x)\) divide it exactly. This yields two further necessary polynomials of degree at most three. No denominator involving the unknown clock remains.

For all five donors, both ordered choices of the early regular Gaussian for each of the three resonant Gaussian choices, and both positions of the first changed class on 1 (60 cases), the verifier obtains a full-degree quadratic and two cubics with joint gcd one at the common good place. All known-node divisions and the base interpolation determinant are units there. The preserved degree of the quadratic makes any characteristic-zero common root integral at an extending place, so the unit gcd excludes all assignments. This uses the genuine stage-label chronology; it does not assert anything about tableaux outside the stated chart.

Run the pinned input verifier and the exact Python replay with SymPy and python-flint.
