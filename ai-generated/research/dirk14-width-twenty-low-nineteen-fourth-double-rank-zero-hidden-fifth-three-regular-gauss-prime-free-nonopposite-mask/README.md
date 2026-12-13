# Nonopposite Gauss exclusion without a residue selector

**Scope.** This is an additive written alternative for the noncentral
nonopposite part of the exact original regular two-clean Gauss chart
closed in the
[physical mask theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-gauss-explicit-mask-complete/README.md).
It uses that theorem's actual grade-six mask and only the written
Galois calculation, §§1–2 of the
[ordered orbit theorem](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-gauss-p643-nonopposite-orbit-transfer/README.md).
It does not use the finite-field residue exclusion or any selector
receipt. Together with the other three cases of the physical mask
theorem this gives a written-only closure of the same scoped chart.
The earlier exact-arithmetic alternative is retained.

## 1. A cubic in the second clean root

Let \(a,t\) be the original ordered Gauss clean clocks
and \(A=2a-1,\ T=2t-1\) their centered versions.
Assume \(A,T\ne0\) and \(T\ne A,-A\). The true physical
mask at the explicit first clean gives
\[
      0=\int_0^a X\,\frac{L_7^{\mathrm{mon}}(X)}
                            {(X-a)(X-t)}\,dX.
\tag{1}
\]
This is precisely the mask read of the parent, including its
literal origin zero, zero raw-8 diagonal and pure-axis tap,
and actual later second clean. No new stage condition is needed.

Put \(C(Z)=429Z^3-693Z^2+315Z-35\).
Writing \(K_A(Z)=C(Z)/(Z-A^2)\), we have
\[
       K_A(Z)=429Z^2+(429A^2-693)Z
                     +(429A^4-693A^2+315)
\]
by polynomial division at \(C(A^2)=0\).
For any nonopposite noncentral \(T\) one has \(K_A(T^2)=0\).
After centering \(Y=2X-1\), the centered numerator is proportional
to \(Y(Y^2-A^2)K_A(Y^2)\), and the two denominator factors
are proportional to \((Y-A)(Y-T)\). The exact difference quotient
of the quadratic \(K_A\) therefore gives
\[
 \frac{Y(Y^2-A^2)K_A(Y^2)}{(Y-A)(Y-T)}
   =Y(Y+A)(Y+T)\,[429(Y^2+T^2)+429A^2-693] .
\]
There is no division by a numerical evaluation. Since
\(X\,dX=(1+Y)dY/4\), equation (1), after its common
nonzero normalization, says \(P_A(T)=0\), where
\[
 P_A(Z)=\int_{-1}^{A}(1+Y)Y(Y+A)(Y+Z)
                   [429(Y^2+Z^2)+429A^2-693]\,dY .
\]
This is a polynomial over \(\mathbb Q(A)\) of degree at most
three in \(Z\). Its cubic coefficient is
\[
 \begin{aligned}
 429\int_{-1}^{A}(1+Y)Y(Y+A)\,dY
 &=429\left[Y^4/4+(1+A)Y^3/3+A Y^2/2\right]_{-1}^{A}\\
 &=429\left(7A^4/12+5A^3/6-A/6+1/12\right).
 \end{aligned}
\]
The upper and lower values of the primitive are respectively
\(7A^4/12+5A^3/6\) and \(-1/12+A/6\).
Thus the leading coefficient is nonzero: it is a nonzero
rational polynomial of degree four evaluated at a root of
the irreducible degree-six polynomial \(C(Y^2)\), Eisenstein at 7.

## 2. Four scalar conjugates contradict that degree

The ordered-pair action already proved implies that the
stabilizer of the fixed \(A\) permutes transitively the four
noncentral nonopposite choices of \(T\): send \((A,T)\)
to \((A,T')\) in the one ordered orbit, so the first
coordinate is fixed. Apply such automorphisms only to
the scalar algebraic equality \(P_A(T)=0\); all coefficients
of \(P_A\) lie in \(\mathbb Q(A)\) and are fixed.
This forces \(P_A\) to vanish at four distinct \(T'\),
contradicting its exact degree three. It does not
conjugate any original real tableau coefficient or posit
a tableau at any conjugate root.

The other three ordered classes are excluded by the
explicit primitives of the physical mask theorem.
This supplies the same full exact-chart conclusion without
using the earlier modular evidence. No arithmetic replay
or new role check was performed.
