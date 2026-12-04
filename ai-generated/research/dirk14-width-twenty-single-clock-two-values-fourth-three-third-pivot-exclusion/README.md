# The third exterior pivot excludes fourth pure rank three for two defect values at one clock

**Theorem.** Consider an original real ordinary lower triangular 20-stage Runge–Kutta tableau of order at least fourteen with true numerical ranks \((e_6,e_7,e_{11})=(13,14,20)\). If its genuine quadratic defect has exactly two distinct nonzero values at a sole numerical clock, its fourth pure rank is not three. The proof does not use the superseded cubic compatibility argument. It uses one more actual exterior receiving row and a two-input primitive determinant there. No unrestricted stage bound is claimed.

Write \(g=Ac-c^{\odot 2}/2\), \(h=Ag\), and let \(a=c_1=a_{11}\) be the sole nonzero-defect clock. The [full-eleven ingress](../dirk14-width-twenty-unmarked-full-eleven-quadratic-support-three/README.md) gives \(a\ne0\), \(g_1=a^2/2\), all individual original weights zero on the nonzero-defect classes, actual \(b_s\ne0\), and \(L_7(c)\in F_7\). Grade is tree size minus one. In this argument \(J\) is the scalar primitive with \(JP(x)=\int_0^x P(t)\,dt\). For an actual rooted linear combination whose scalar profile is \(P\), the profile of its unary extension is \(JP\), and its discrepancy from that profile belongs to the next true pure grade.

## 1. Fourth pure rank three gives three genuine pure indicator classes

Let \(z\) be the first exterior physical clock. Such a row exists since \(b_s\ne0\). Its literal strict prefix has clock \(a\), with constant rooted weights \(a^j\) at grade \(j\) by the row sums. If \(z=a\), its defect would still equal \(a^2/2\). If \(z=0\), \(Ac=0\) forces zero total strict tap to the \(a\)-rows, and row sum gives zero diagonal. Every positive-grade rooted weight, and thus every pure value, would be zero there, contrary to \(L_7(0)\ne0\). So \(z\ne0,a\). At \(z\), \(Ac=z^2/2\) and its row sum give the actual strict tap \(z^2/[2(z-a)]\) to the mask. Thus \(h_z=(a^2/2)z^2/[2(z-a)]\ne0\) and \(F_3=\operatorname{span}(g,h)\).

Let the two actual nonzero values of \(g\) be \(d_0,d_1\). Their indicators \(\chi_0,\chi_1\) are linear combinations of \(g,g^2\) at true grade four. If \(f_4=3\), then \(F_4=\operatorname{span}(g,g^2,h)\). The exterior restriction has just the line of \(h\), so \(Ch\in F_4\) and \(h_z\ne0\) imply that \(h\) is exterior-supported only at the clock \(z\). Also \((C-zI)h\) is a combination of the two mask indicators, so \(h\) is constant on each mask. The whole \(F_4\) is clock invariant, hence equals \(U_f\) by the [three-dimensional invariant cap](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md). The genuine \(h^2\in F_6\) has support at only the two clocks \(a,z\). A nonzero moving polynomial in \(F_6/U_f\) has degree at most two on at least five effective labels, so would be locally nonzero at at least three clocks. Thus \(h^2\in U_f\). On the exterior, \(h^2\) is therefore proportional to \(h\), so every nonzero exterior value of \(h\) equals the first one, \(h_z\). The exterior support is one actual indicator \(\psi\), at clock \(z\), and \(U_f=\operatorname{span}(\chi_0,\chi_1,\psi)\). No weight assumption on individual rows of \(\psi\) is needed.

## 2. The first row outside the three indicators fixes two Gaussian nodes

Until the first exterior row at a clock different from \(z\), all rows use one of the two masks at \(a\) or the exterior clock \(z\). In fact every earlier exterior row at \(z\) belongs to \(\psi\): the true discrepancies of \(Ac^2,Ac^3\) there have the fixed values
\[
               z^2(z-3a)/6,\qquad z^2(z^2-2az-2a^2)/4.
\]
These follow from the literal two-clock input identities and \(Ac=z^2/2\); they cannot both vanish since the second is nonzero at \(z=3a\). Both discrepancies belong to \(F_4\), which is supported on the three indicators. This also covers \(z=3a\) without dividing by a cubic coefficient. The three prefix classes have linearly independent numerical profiles \(1,c,g\) because \(z\ne a\) and \(d_0\ne d_1\). Their aggregate taps are fixed by class, as the actual \(A1,Ac,Ag\) right-hand sides are class-constant. Induction on rooted weights therefore makes all rooted weight vectors class-constant throughout that prefix.

Let \(y\) be the first exterior clock different from \(z\), which exists by the exact positive degree-twelve scalar square tests. It is not zero: at a first such origin \(Ac,Ac^2,Ag\) are zero because \(g=h=0\) there. The independent \(c,c^2,g\) on the same three strict-prefix classes force the actual strict aggregates zero, where the independence uses \(a,z\ne0\). Row sum makes the diagonal zero, and the rooted class constancy gives the same forbidden \(L_7(0)\) consequence.

Take the actual scalar input \(P(c)\), \(P(x)=(x-a)(x-z)\). It is strictly zero before \(y\). Its actual \(K_A P(c)\), \(K_A=CA-AC-A^2\), lies in \(F_4\) by \(xJ-Jx=J^2\), and has zero value at \(y\), which lies outside the three indicators. Thus \(-a_{ii}^2P(y)=0\). Regardless of whether the actual diagonal or \(P(y)\) is zero, both \(AP(c)\) and \(A(CP(c))\) are zero at \(y\). Their true pure errors vanish there as well. The two resulting exact primitives are
\[
          JP(y)=J[xP](y)=0,\qquad a+z=y,\qquad az=y^2/6 .
\]
In particular \(P(y)=y^2/6\ne0\), so this row is explicit. Its aggregate taps to the physical \(a\) and \(z\) classes are both \(y/2\), by its row sum and \(Ac=y^2/2\). As \(Ag(y)=0\), the nonzero total \(a\)-tap must use both actual nonzero-defect classes; hence each has already debuted.

On the two mask classes write \(h=p g+B\) for the unique affine fit to their two different \(g\) values. At \(y\), the true \(Ah\in F_4\) vanishes. Its contribution from the two masks is \(B y/2\), since the \(g\) moment vanishes, and its contribution from \(\psi\) is \(h_z y/2\). Therefore \(B=-h_z\). This is a compatibility identity, not a contradiction at \(y\).

## 3. At the third exterior pivot two exact primitives cannot share its diagonal

There is a first row outside the three indicators with a clock \(r\ne y\), since the scalar moments do not admit support on just \(a,z,y\). Before it all physical rows are in the three indicator classes or the exterior class at \(y\). The four input profiles \(1,c,g,h\) are independent on these four classes: subtract \(p g\) from \(h\) to give respective values \((-h_z,-h_z,h_z,0)\) on the two masks, \(\psi\), and the \(y\)-class. The literal determinant, with those row and column orders, is \(-h_z y(d_0-d_1)\ne0\). Their four actual right-hand sides \(A1,Ac,Ag,Ah\) are class-constant: \(Ac=c^2/2+g,\ Ag=h\), and \(Ah\in F_4=U_f\). Thus their aggregate taps, and then every rooted weight by induction, are constant on each class throughout the strict prefix of \(r\).

Nor can \(r=0\). In that event \(Ac,Ac^2,Ag,Ah\) all vanish there, the last three by \(g=h=0\) there and the identified pure supports. The strict input profiles \(c,c^2,g,h\) on the same four classes are independent, their determinant being \(-2az h_z y(d_0-d_1)\) with the same convention. No current diagonal enters these four equations. Hence all strict aggregates vanish and the row sum gives zero diagonal. The entire positive-grade rooted input vanishes there by the just-earned literal class constancy, again contradicting \(L_7(0)\ne0\).

The two genuine grade-three inputs \(AP(c)\) and \((C-yI)P(c)\) are now zero strictly before \(r\). For the first input, on each of the three indicators this follows by evaluating at its earliest physical row, when the input \(P(c)\) is identically zero through that row. All three first rows precede \(y\); the resulting \(AP(c)\) is constant on each indicator globally because its scalar profile is \(JP\) and its pure discrepancy is in \(F_3\subset U_f\). On every earlier exterior \(y\)-row \(AP(c)=JP(y)=0\), with zero pure correction. The clock factors give the full strict zeros for the second input. At \(r\), which is outside the indicators, the pure corrections of both grade-four outputs vanish, so its same actual diagonal \(\lambda\) gives
\[
             \lambda JP(r)=J^2P(r),\qquad
             \lambda(r-y)P(r)=J[(x-y)P](r).
\]
Eliminate \(\lambda\) without dividing by either input value. With \(P(yt)=y^2(t^2-t+1/6)\), the determinant is exactly
\[
        J^2P(r)(r-y)P(r)-J[(x-y)P](r)JP(r)
                          = y r^2(r-y)^4/72 ,
\]
which is nonzero because \(y,r\ne0\) and \(r\ne y\). The argument allows \(r\) to equal \(a\) or \(z\) numerically if its physical row is outside their indicator supports. This excludes \(f_4=3\) under the stated two-value hypothesis, independently of the separate fourth-rank-four exclusion.

## Replay

Both modes verify the two-clock primitive values, the two genuine chronology profile determinants, the exact Gaussian equations and the third-pivot determinant. The direct path uses rational coefficient arithmetic for the determinant, not symbolic factorization. The mathematical argument uses only the original tableau and the pinned true spaces, not an abstract smaller tableau or the invalid two-pivot cubic exclusion.
