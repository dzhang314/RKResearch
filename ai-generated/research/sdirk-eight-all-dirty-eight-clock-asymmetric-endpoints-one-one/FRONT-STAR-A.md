# 2026-11-28: D/S (1,1), true front star and the front D visible in the rear

Use the [oriented D/S count ledger](../sdirk-eight-all-dirty-eight-clock-asymmetric-endpoints-two-one/ORIENTATION-LEDGER.md) at all-dirty exactly eight labels, in characteristic zero. The first physical endpoint is D \(a=-h\), the other endpoint S \(b=h\), \(m=1+h\ne0\), and the remaining D is \(d\). In this subchart the front triple sees only its first D and has a true star, while the rear triple sees the **same** D \(a\) and another S \(y\) besides \(b\). **All three genuine rear phase roles are impossible.** This is not the other visible-D case at (1,1), nor the arithmetic-front case.

At the front star use actual offsets \(w,2-w\), product \(U=w(2-w)\), and \(\chi=1+U\). The actual clock polynomial is \(P(t)=(t-a)^2-2(t-a)+U\), and both normalized defects are \(\chi/2\). Their three-row defect interpolant is particularly simple:
\[
       T(t)=\kappa(t-a)/2=(1+2(t-a)-(t-a)^2)/2.
\]
This uses both genuine literal star orders and makes no assumption on a later clock. At the two front singleton roots the true graph \(g=N/M\), with \(N=(L_3-fL_4)/[(t-a)(t-d)]\) and \(f\) interpolated on the two D, gives \(\widehat M=\chi M=2(N\bmod P)\). All its coefficients are affine in \(U\). The same is true of \(\widehat F=\chi F_*\), where \(F_*\) interpolates the first three \(L_4/g\) readings: explicitly take \(2 L_4\bmod P\) then add the exact multiple of \(P\) enforcing \(\widehat F(a)=2 \chi L_4(a)\). The divisor for that fit is \(P(a)=U\ne0\). Neither the actual curve's \(F\) nor its ratio \(f\) is assumed odd or nonconstant; \(F_*\) here is only a paid head interpolant.

Since the observed D \(a\) has both physical copies in the end triples, \(J=B\lambda=-2L_4(a)/r_a\). Set \(L_a^\ast=2N(b)\), \(M_b=\widehat M(b)\). The actual endpoint S gives \(\lambda=L_a^\ast\chi/M_b\); these are genuine units. Thus the scaled fitted coefficients are
\[
          M_b\bar A=L_a^\ast\widehat F-J M_b T,
          \qquad M_b\bar M=L_a^\ast\widehat M.
\]
For rear A2 (D second in arithmetic), \(y=-3h\); for A3 (D third), \(y=0\); for star, \(y=3h-2\), with both physical orders included. Impose the actual graph at \(y\), both rear S U reads, and the uniform trace. Cleared by \(M_b\), all four rows are affine in \(U\). Their denominator and noncollision guards are checked. In particular the norm of the affine remainder of \(N\) modulo \(P\) is nonzero, because both actual front star sites have nonzero \(N\).

There is an additional necessary pure row before involving \(d\). The two actual rear S U rows are affine in \(\lambda\), when \(\bar A=\lambda F_*-J T\). For rear A2 or star the rear measured \(r_a=T(b)\), and \(L_4(a)=L_4(b)\), so the endpoint U intercept in \(\lambda\) is exactly zero. The coefficient must vanish since actual \(\lambda\ne0\), and the exact guarded equation is **only in \(h\)**, independent of the star product: \((h-1)Q_4(h)=0\) for rear A2 and \(Q_4(h)=0\) for rear star, where \(Q_4=h^4-6h^3+16h^2-16h-4\). For rear A3, instead take the pure determinant of the two affine U rows; it is affine in \(U\), bidegree \((17,1)\) in \((h,U)\) after true guards.

Eliminate \(U\) by exact two-by-two determinants, retaining independent rows as literal necessary equations. In rear A3 two exact \(d\) projections have \(h\) degree 68 and 113; their guarded gcd has just one linear and one quadratic factor. In the exact fields of all retained \(h\) factors, check the original projected d polynomials. For rear A2, the quartic gives unit gcd, and the \(h=1\) field has a single line forcing \(N(b)=0\). For rear star the quartic gives unit gcd. The A3 fields both give a line forcing \(d=y=0\), a forbidden D/S collision. The checks use exact characteristic-zero fields, not reductions; they retain affine leading loss and make no ordering assumption.

Run **`python check_front_star_a.py`** using SymPy 1.14 and Python-FLINT 0.8. This is an exact scoped source proof, with no fourth-row assumption and no unrestricted numerical stage-floor change.
