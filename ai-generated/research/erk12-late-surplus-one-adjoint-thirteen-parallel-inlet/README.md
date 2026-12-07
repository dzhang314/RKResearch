# The eighth and ninth original stages must be independent parallel advances

**Theorem.** In the [thirteen-abscissa nine-row inlet](../erk12-late-surplus-one-adjoint-thirteen-nine-original-stage-inlet/README.md) of the real neutral aligned full-spread late-surplus nineteen-stage order-twelve chart with one length-one adjoint escape and a single-clock second adjoint, \(a_{9,8}=0\). Both stages 8 and 9 therefore use only the first seven original stages. Their cubic defects are nonzero, and both \(a_{10,8}\) and \(a_{10,9}\) are nonzero. Furthermore the normalized abscissa \(Y\) of stage 10 determines that of stages 6–7:
\[
                       x=\frac{Y(Y-2)(2Y-5)}{3Y^2-15Y+20}.
\]
One explicit rational formula below reconstructs a necessary common parameter of the two parallel cubic values from their abscissae. These are original-stage identities, not a complete thirteen-abscissa exclusion or an improvement of the unrestricted real 19–20 interval.

Use the established normalized first nine labels \(0,f/s,1,2,2,x,x,y,b\) and their two different cubic classes at \(2,x\). As before \(L=A/s,\ Z=C/s\), \(P=X^2(X-2)/4,\ B=(X-2)P,\ K=-X^2(6X^2-23X+21)/12\), \(I_F(z)=\int_0^z F(X)dX\). Let \(\mathbf S\) equal \(B(z_i)-(z_i-2)v_i\) on clean rows and zero on dirty rows; set \(\mathbf U=L\mathbf S\). Define the scalar quartic \(Q=X(X-1)(X-2)(X-x)\) and its genuine input \(\mathbf Q\) as in the nine-row proof, by masking out the dirty fibre. The actual clean moment formula gives
\[
                   L\mathbf Q=(Z-xI)\mathbf S-\mathbf U.            \tag{1}
\]
Indeed \(Q=(X-x)B'\), hence \(I_Q=(X-x)B-I_B\). For the original clean fourth moment, the coefficient on the cubic after its \(4\chi/5\) contribution is \((5x-4z+7)(z-2)/5\). This agrees with the right side via \(U=I_B-4[\chi+(z+7)(z-2)v/4]/5\). On the purely dirty rank-one fibre all terms vanish by the original second stage.

## One missing direction after the first seven rows

The coefficient at the first dirty stage fixes the \(\mathbf d\)-component in the restriction of \(F_6\). On clean rows a vector in \(F_6\) has the form \(vR_3(z)+\chi D_1(z)\). The two early distinct cubics at 2, with equal \(\chi\), force \(R_3(2)=0\) if both evaluations vanish; write \(R_3=(X-2)A_2\). On the first aligned cubic at \(1,2,x\) the evaluations are those of \(T=BA_2+KD_1\). The [earlier interpolation proof](../erk12-late-surplus-one-adjoint-fourteen-all-solitary-exclusion/README.md#a-second-independent-column-will-exceed-the-rank) identifies these polynomials with \(X^2\mathcal P_4\). Vanishing on \(1,2,x\) leaves the span of \(T_0=X^2(X-1)(X-2)(X-x)\) and \(XT_0\). At the second \(x\)-class the cubic changes by \(\Delta/(x-2)\) with \(\Delta\ne0\), and \(\chi\) changes by \(-(x+7)\Delta/4\) because earlier \(S\) was zero. After division by \(\Delta\), the new reads on these two polynomials are respectively
\[
                         x D(x),\qquad 2x D(x),\qquad D(X)=3X^2-15X+20.
\]
The replay computes these from \(BA_2+KD_1=T\); \(D\) has negative discriminant. Since \(x\ne0\), exactly one kernel direction remains. Its polynomial \((X-2)T_0=4B(X)(X-1)(X-x)\) lifts to a nonzero multiple of the actual vector
\[
                          \mathbf H=(Z-I)(Z-xI)(Z-2I)\mathbf v.     \tag{2}
\]

## Strict triangularity forces the individual zero

For either quartic input \(\mathbf V=\mathbf S,\mathbf Q\), its integration-by-parts discrepancy
\[
                          (ZL-LZ-L^2)\mathbf V
\]
has grade at most six and scalar model zero. Both discrepancies vanish on the first seven physical rows: \(\mathbf Q\) is zero on all seven, and the only nonzero \(\mathbf S\) there occurs on the **last** of the seven. Therefore both discrepancies belong to the one-dimensional line (2).

At stage 8, equation (1) and \(L\mathbf Q=0\) give \(U_y=(y-x)S_y\). The only possible earlier nonzero \(S\) was at \(x\), and every earlier \(U=0\), so the first discrepancy there equals \((y-x)U_y=(y-x)^2 S_y\). If \(v_y=0\), (2) would vanish there, whereas this discrepancy would be \((y-x)^2B(y)\ne0\). Thus \(v_y\ne0\) and \(H_y\ne0\). The discrepancy for \(\mathbf Q\), on the other hand, is zero at 8 since \(\mathbf Q,L\mathbf Q\) vanished on all predecessors. This makes it zero **everywhere**. At stage 9 the only possible nonzero earlier \(Q\) is at the physical row 8, and all earlier \(L\mathbf Q=0\). Thus
\[
                       0=(b-y)L_{9,8}Q(y),\qquad a_{9,8}=0 .
\]
Here \(b\ne y\) and \(Q(y)\ne0\). This is an individual coefficient, not a pool. In particular \(L\mathbf Q=0\) also at 9, and so on all nonfixed classes ever after: the other classes were already determined in the first seven.

At the first positive fixed stage \(Y\) this gives \(I_{I_Q}(Y)=0\) by grade-six truthfulness. Its exact expression, after division by \(Y^3\), is linear in \(x\), with coefficient \(-D(Y)/60\ne0\); its solution is the announced rational formula. Further,
\[
 I_Q(Y)=L_{10,8}Q(y)+L_{10,9}Q(b),\qquad
 YI_Q(Y)=I_{XQ}(Y)=yL_{10,8}Q(y)+bL_{10,9}Q(b).
\]
If \(I_Q(Y)=0\), both coefficients would be zero. Every earlier nonzero \(U\) lies on those two stages, contradicting \((L\mathbf U)_{10}=I_{I_B}(Y)>0\). Since \(Y\ne y,b\), these two equations now force **both** coefficients nonzero.

## The two cubic values share a rational law

Write \((ZL-LZ-L^2)\mathbf S=\lambda\mathbf H\). At each of \(z=y,b\), the row sees only the first seven stages. Thus its discrepancy is \((z-x)^2 S_z\), as at stage 8. Cancel \((z-x)(z-2)\) to obtain
\[
              [(z-x)+\lambda(z-1)]v_z=(z-x)P(z),\qquad z=y,b.      \tag{3}
\]
The right side is nonzero, so both cubics and both displayed linear denominators are nonzero. If \(\lambda=0\), then \(S_y=S_b=0\), and (1) makes \(U_y=U_b=0\), again contradicting \(I_{I_B}(Y)>0\).

For an additional constraint, use the corrected sixth-grade \(\mathbf G_0\) in the [first-discrepancy calculation](../erk12-late-surplus-one-adjoint-thirteen-secondary-cubic-required/README.md#two-ranks-on-a-single-fibre). On the changed \(x\)-class it equals \(\Delta x(x-2)/4\). Consequently the vector
\[
                 \mathbf G_0-\frac{x-2}{4D(x)}\widehat T_0
\]
vanishes on all seven original inlet rows; the hat means the actual lift \(v(z-2)A_2+\chi D_1\) of \(T_0=BA_2+KD_1\). This vector is another multiple of (2). On either parallel read put \(\delta=(z-2)v_z-B(z)\), \(h=5(z-x)\delta/4\). By (1), \(\chi=K(z)-(z+7)\delta/4+h\). The only input error of \(L\chi\) before this row is on the changed \(x\)-class, where \(\chi-K=-(x+7)\Delta/4\); its original coefficient is \(4h/(5\Delta)\) by \(U=-4h/5\). Substitution into \(\mathbf G_0\) gives \(z(z-2)\delta/4+(-5z+6-x)h/5\). By (3), dividing the corrected vector above by \(H_z\) now gives
\[
 \frac{\lambda x}{4(z-x)}-\frac{\lambda(3x-8)}{D(x)}
                       +\frac{\lambda-x+2}{(z-2)D(x)} .
\]
This ratio must agree at \(y,b\). Since they are distinct, clearing the nonzero factors yields
\[
 \lambda xD(x)(y-2)(b-2)+4(\lambda-x+2)(y-x)(b-x)=0 .             \tag{4}
\]
In particular the coefficient of \(\lambda\) in (4) cannot vanish: the remaining constant is a nonzero multiple of \((x-2)(y-x)(b-x)\). Hence the three numerical abscissae \(x,y,b\) uniquely determine \(\lambda\) and then both cubics in (3). All derivations concern actual original stages of the tableau; no choice of the two variable early cubic amplitudes was imposed. The written proof and exact symbolic checks are not a new Lean endpoint.
