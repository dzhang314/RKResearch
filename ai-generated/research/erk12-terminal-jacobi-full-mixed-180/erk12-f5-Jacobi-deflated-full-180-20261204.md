# The deflated last-seven gate and a tableau paying all 180 full \(5+6\) roots

A real nineteen-stage exterior F5 continuation now pays **all 180 full original order-twelve trees with immediate children of sizes five and six**, not just the 180 double-error products. It keeps the actual canonical \(D_0,\ldots,D_4,N\) and pays the full fifth adjoint on size-six sources. It nevertheless remains **strict ordinary order ten**: the first order-eleven short unary extension with three leaf marks is still nonzero, so there is no stage-bound claim.

## The additional finite scalar gate

Continue the terminal-zero Jacobi geometry, with \(p=(1-T)k_5(T)\), \(L_i=A_*p(T_i)/(T_i-\zeta)\) on honest clocks, the retained endpoint \(L_w=0\), and exact scalar interpolation \(\lambda_i p(T_i)P'_{11}(T_i)=\varepsilon f(T_i)\). Write \(m\) for the fifth chronological honest clock, \(P_4\) for the polynomial on the first four, \(P_6\) for the polynomial on the last six, and \(P_7=(T-m)P_6\), so \(P_{11}=P_4P_7\). Let \(H=E(T^3K)\) as before. The actual size-six input
\[
 G\coloneqq E[(T-1)P_4(T)]
\]
lies in \(E(KP_3)+\mathbb R EJK\), and satisfies
\[
 G=H+6P_4(0)EJK+Eh,\qquad h\in KP_2.
\]
This follows by dividing its polynomial by \(K\) and subtracting \(T^3+6P_4(0)JK/K\); the poles at zero cancel and the remaining degree is at most two. In particular it is not just a formal scalar compression without an original profile.

With \(W_{ij}=\lambda_i B_{ij}\), define for each of the last seven honest donor clocks
\[
 S_j\coloneqq \sum_{i>j}\frac{W_{ij}}{\lambda_j}\frac{L_i}{A_*},
 \qquad U_j\coloneqq \sum_{i>j}\frac{W_{ij}}{\lambda_j}T_i^5-\frac{T_j^6}{6}.
\]
The six latest such columns were already fixed. The challenge is the column at \(m\), which has exactly seven recipients including the retained endpoint. Every allowed tableau paying the true mixed products must have \(L^{\mathsf T}WG=0\). The first four honest columns disappear because their \(G\) values are zero; the rough contribution is zero by the paid unmarked \(L^2\) moment. At the seven other honest donors, \(\lambda_j G_j=-\varepsilon f(T_j)/(k_5(T_j)P'_7(T_j))\). Set \(Q_j=f(T_j)/(k_5(T_j)P'_7(T_j))\). Thus the row for \(L/A_*\) fixes the extra moment in the column at \(m\):
\[
       S_m=-\sum_{j>m}Q_jS_j/Q_m .
\]
Together with the actual five ordinary moment rows and \(N\), this is a square, guarded seven-recipient problem. If the whole fifth adjoint is paid, its read on \(G\) is zero, so the additional gate \(\mathcal G_7=-\sum_j Q_jU_j=0\) is necessary. This involves just the last seven honest clocks, not the remaining early weighted controls. Along with the six-column fifth gate and \(D_5H=0\), it also suffices for the other two missing directions \(D_5EJK,D_5L\): use \(P_4(0)\ne0\) and the older \(V\) interpolation, respectively.

## Why deflation matters

Write \(f(T)=(T-\zeta)^2q(T)\), \(q\in P_2\), and \(M=m-\zeta\). The mixed six-column gate already says \(\sum_{j>m} f(T_j)S_j/[k_5(T_j)(T_j-\zeta)P_6'(T_j)]=0\); the sixth-order fifth-adjoint version says the same with \(U_j\). Hence subtracting the value at \(m=\zeta\) from the two last-six sums over \(Q_j\) gives, for either \(S\) or \(U\),
\[
       \sum_{j>m} Q_j(\cdot)_j
        =M\sum_{j>m}
          \frac{f(T_j)(\cdot)_j}{k_5(T_j)(T_j-m)(T_j-\zeta)P_6'(T_j)}.
\]
In the column at \(m\), put \(\widehat\omega_i=M W_{im}/\lambda_m\) and \(Q_*=q(m)/(k_5(m)P_6(m))\); then \(Q_m=M^2Q_*\). The scaled right side of its \(L/A_*\) row is minus the displayed last-six sum for \(S\), after dividing by \(M\), and then divided by \(Q_*\). In the pure and \(N\) rows the genuine simple poles are removed explicitly by multiplying their normalized cofactor values by \(M\). This furnishes the exact deflated scalar target
\[
 \frac{\mathcal G_7}{M}
 =-Q_*\left(\sum_{i>m}\widehat\omega_iT_i^5-\frac{M m^6}{6}\right)
  -\sum_{j>m}
          \frac{f(T_j)U_j}{k_5(T_j)(T_j-m)(T_j-\zeta)P_6'(T_j)} .
\]
The apparently vanishing undeflated equation at \(m=\zeta\) would kill the honest weight, so that point was never counted as by itself a valid construction. The outward replay keeps \(m-\zeta\), all honest masses, and every physical pivot away from zero and separately compares the deflated gate with the actual reconstructed \(W\).

## Certified real solution and original order checks

The rational gauges are \(a=6/25,\,v=0.80319038526281386,\,t=0.81712160722954952\). The moved early sites are \(b\approx0.7070092325743505\), \(x=-b/(2(1+b))\), and \(y\approx1.0203721671055541\), with the actual early compatibility equations. The shape is \(q=(T-\kappa)(1+\xi T)\), \(\kappa\approx0.2286017282192496,\ \xi\approx-1.1993734497538827\). A ten-variable interval contraction in the literal chronology pays the six- and seven-column targets jointly with the earlier scalar and late-column conditions. The solver uses the two weighted degrees for \(L^{\mathsf T}WH\), \(L^{\mathsf T}WEJK\) and the remaining one for \(D_5H\), leaving \(D_3BH\) unmodified. The \(L^{\mathsf T}WL=0\) and remaining fifth marks follow from the exact two tail identities and are rechecked on the reconstructed matrix.

For a root with child sizes five and six, expanding its elementary weight around the two exact scalar values gives the two single-error terms and the double-error product. The double-error terms vanish by the true mixed three-direction equations. The size-six single-error term uses \(D_5S_6=0\) and the earlier lower marks; the size-five one uses \(D_6\) on \(S_5=E(KP_2)+\mathbb R e_r\). The latter follows from exact scalar integration by parts, the \(B\,E(KP_2)\) equations and the sixth \(L\) moment. The physical signed pair does not produce another term at these grades: the mirror difference of the primitive is the \(\nu\) read of the corresponding compensated source, which vanishes on the paid lower spaces. For the fifth and lower cofactor rows, killing \(E(KP_3)\), \(EJK\), and \(L\) follows from barycentric interpolation and the factors \(T(T-\zeta)\); for \(D_5\) the last two are the individually verified, newly paid read directions. The scalar product uses degree eleven, already earned.

The standalone outward replay `erk12-f5-Jacobi-deflated-full-180-20261204.py` verifies all 1,205 originals through order ten and all 180 full size-\(5+6\) roots in both normalized and unscaled recursions, plus all 180 primitive products. Order eleven passes 1,482 of 1,842 roots. Its first missing actual order-eleven condition, the root with three leaves and the unary size-six bush, is \(42D_3BH\in(0.00011708991,0.00011708992)\), making the method strictly order ten.
