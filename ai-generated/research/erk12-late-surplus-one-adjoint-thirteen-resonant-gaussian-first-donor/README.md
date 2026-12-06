# In the remaining resonant-Gaussian two-fibre chart the first positive fixed stage must be the minimal donor

**Theorem.** In the real nineteen-stage thirteen-clock minimal-donor chart with both varying cubic labels nonfixed and with the resonant label \(e=2s\) Gaussian, the first positive fixed abscissa is necessarily the physical donor \(t\), appearing at stage ten. Therefore the [dirty-half-clock and finite numerical abscissae theorem](../erk12-late-surplus-one-adjoint-thirteen-gaussian-resonant-donor-finite/README.md) now holds throughout this branch, without assuming the donor comes first. We do not assert that any such finite list supports an order-twelve tableau.

The [original nine-stage prefix](../erk12-late-surplus-one-adjoint-thirteen-resonant-gaussian-prefix/README.md) is \(0,f/s,1,2,2,h,h,a,b\) in normalized units, and the ordinary Gaussian sites \(a,b\) both have nonaligned cubics. Put \(B(z)=z^2(z-2)^2/4\) and \(J_0(z)=z^3(3z^2-15z+20)/48\). Let \(g=(Z-hI)(Z-2I)\mathbf v\) and \(\psi=\chi+(h+7)(Z-2I)\mathbf v/4\) be the actual two constant fifth-grade defects. The slope on \(h\) is fixed since its two cubic classes appeared before the fourth nonzero clean label.

## A fifth-grade value free of the two unknown ordinary Gaussian cubics

Put \(k=\psi-g\) and \(S(Z)=J_0(Z)-5(Z-h)B(Z)/4\). At the sites \(1,2,h\), the numerical values of \(k\) agree with \(S\): at the first \(h\) the cubic is aligned, and \(k\) is constant on that fibre. At the first \(a\), the three-label incoming scalar quartic identity (1) of the prefix theorem gives
\[
                 \psi_a=J_0(a)+g_a-\tfrac54(a-h)B(a).
\]
Consequently \(k_a=S(a)\) even though \(v_a\ne P(a)\). The only difference from \(S\) is at \(b\), where
\[
               k_b=-\bigl(\omega_e/3+\omega_a S(a)\bigr)/\omega_b .
\]
Both \(k_e=1/3\) and the Gaussian mean are exact. Thus the five values of \(k\) are known functions of \(h\), independent of the undetermined \(u=g_a\). The other defect restricts in the ordered coordinates \((1,2,h,a,b)\) to
\[
                    g=\bigl((1-h)/4,\ 0,\ 0,\ u,\ -u\omega_a/\omega_b\bigr).
\]

## Use a truthful fixed row to recover \(h\), then \(u\)

Let \(y\) be the normalized clock of the first positive fixed stage, and suppose it is not \(t/s\). The fixed row integrates scalar polynomials through degree five and annihilates \(g,k\). Its total incoming weight at \(f\) is zero, and all other earlier labels are the five nonfixed clean labels and the origin. Hence both degree-five interpolants of \(k,g\) through the origin and these five sites integrate to zero on \([0,y]\).

For \(k\), put \(M(Z)=Z(Z-1)(Z-2)(Z-a)\) and \(\Delta=k_b-S(b)\). Its interpolant is
\[
                 S(Z)+\Delta\,\frac{(Z-h)M(Z)}{(b-h)M(b)} .
\]
After multiplying by \(b-h\), the vanishing integral is a polynomial of degree at most two in \(h\): \(S,\Delta\) are affine in \(h\), and \(a,b,y\) are fixed field elements. At all 150 assignments this polynomial has full degree two at the compatible place and two distinct roots in the quadratic residue-field extension. Neither root collides with \(0,1,2,a,b\).

For either candidate \(h\), let \(w_z\) be the integral on \([0,y]\) of the Lagrange cardinal polynomial belonging to \(z\) among the five nonzero labels, with value zero at the origin. The other vanishing integral determines
\[
                 u=-\frac{w_1(1-h)/4}{w_a-w_b\omega_a/\omega_b}.
\]
This denominator is a unit at every one of the 300 residue roots. Finally let \(D=\operatorname{diag}(1,2,h,a,b)\). The original fixed marker \(m_z=F(sz)\), \(F(X)=X(132X^5-330X^4+300X^3-120X^2+20X-1)\), belongs to the constant grade-six space \(\operatorname{span}(g,Dg,k,Dk)\). This uses neither positivity of individual stage coefficients nor any claim that the ordinary numerical abscissae alone determine a tableau. At the 300 recovered pairs the determinant with rows \(g,Dg,k,Dk,m\) is nonzero.

For the five donors, six ordered choices of \(e,a\), and five distinct alternatives to the donor among the nonzero fixed clocks, the verifier checks every specialization in the proved degree and all preceding guards. The preserved quadratic degree makes a putative \(h\) integral at an extending place. All Lagrange denominators and the amplitude divisor are units there, so \(u\) is integral too, and the nonzero reduction of the determinant precludes a characteristic-zero solution. This excludes all non-donor first fixed rows.

Run the shared input verifier and the exact Python replay with python-flint and SymPy.
