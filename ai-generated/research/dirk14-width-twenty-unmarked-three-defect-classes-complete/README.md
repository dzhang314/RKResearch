# Three defect classes at two or three clocks are impossible in the real DIRK14 (13,14,20) cell

**Theorem.** No original real ordinary lower triangular 20-stage Runge–Kutta tableau of order at least fourteen has genuine numerical ranks \((e_6,e_7,e_{11})=(13,14,20)\) and exactly three actual nonzero quadratic-defect classes distributed over two or three distinct numerical clocks. A class is a specified pair consisting of a numerical clock and a nonzero value of \(g=Ac-c^{\odot2}/2\). In the two-clock case, two classes share one clock. No restriction is made on the real diagonal entries, the signs of weights, the original pure fourth rank, or the weighted moving quotient.

The prior [complete three-class fourth-rank-four exclusion](../dirk14-width-twenty-unmarked-three-masks-zero-moving-complete/README.md) handles \(f_4=4\), including both weighted coupling cases. The only additional argument needed here is to clear a grade-five head on the actual masks when \(f_4=3\), **without** assuming nonzero moving coupling. In fact the following proof works at both fourth ranks.

## 1. Earn actual clearing without using the weighted coupling

Let \(U_f\) be the actual span of the three indicator vectors \(\chi_\nu\) of the nonzero-defect masks, supported at their clocks \(a_\nu\). The [mask theorem](../dirk14-width-twenty-unmarked-full-eleven-quadratic-masks/README.md) puts them in \(F_4\), pays \(f_4\in\{3,4\}\), and gives the true bands
\[
                  F_{5+j}=U_f+w\mathcal P_{1+j}(C),\qquad j=0,1,2 ,
\]
with one actual moving representative \(w\in F_5\); none of these facts assumes it constant on the masks. Their weights are individually zero. The original last weight is nonzero by the narrower-width bound, and the [original full-eleven ingress](../dirk14-width-twenty-unmarked-full-eleven-quadratic-support-three/README.md) gives \(D_1=D_2=0\) and \(c_s=1\). The actual last row is therefore exterior to the masks. The true \(L_7(c)\in F_7\) has exterior expression \(L_7(c)=w S(c)\), \(\deg S\le3\), so \(w_s\ne0\) by \(L_7(1)=1\).

Suppose that \(w\) is not constant on some mask. The actual rooted product \(g\odot w\) is pure of grade at most seven, so it is \(u+wQ(c)\) for \(u\in U_f\), \(\deg Q\le3\). If \(Q=0\), division by the fixed nonzero defect value on each mask makes \(w\) constant there, contrary to the assumption. On the exterior \(g=u=0\), so \(Q(c_i)=0\) wherever \(w_i\ne0\). In particular \(Q(1)=0\). Define the real scalar polynomial \(H(x)=Q(x)/(x-1)\), of degree at most two, and the actual numerical weight-space element
\[
                     Z=Q(c)-\sum_{\nu=1}^3 Q(a_\nu)\chi_\nu \in E_4 .
\]
Its scalar profile is \(Q\), since the subtracted indicators are genuine pure elements. This choice, unlike subtracting \(g\), makes it vanish on **all** three masks, whether or not \(w\) varies on each one. It also vanishes at every exterior \(w\)-live row.

There is an exterior row where \(Z_i\ne0\), for otherwise \(\sum_i b_i Q(c_i)^2=0\) by the zero mask weights, contradicting the exact positive ordinary integral \(\int_0^1 Q(x)^2\,dx\). Let \(i\) be its first actual physical nonzero entry, with clock \(z=c_i\). Thus \(w_i=0\), \(i\) is exterior, and \(L_7(z)=0\) by the actual exterior relation. In particular \(0<z<1\): the degree-seven shifted Legendre polynomial is orthogonal to all degrees at most six on \([0,1]\), so if it had fewer than seven sign-changing interior roots, their monic product would make its weighted integral nonzero with constant sign.

The original commutator \(K_A=CA-AC-A^2\) sends the grade-four input \(Z\) to \(F_6\) since its scalar counterpart \(xJ-Jx-J^2\) is zero. Every true \(F_6\) value is zero at the exterior row \(i\) where \(w_i=0\). At that row \(K_A Z=-a_{ii}^2 Z_i\), using exact zero input strictly before it and triangularity. Hence \(a_{ii}=0\). Now \(H(C)Z\in E_6\) has zero strict prefix as well, so its actual \(A\) output at this row is zero. But that output has scalar profile \(J[HQ]\) and pure discrepancy in \(F_7\), again zero at \(i\). This requires
\[
                    0=J[HQ](z)=\int_0^z (x-1)H(x)^2\,dx<0 .
\]
Here \(0<z<1\) and the nonzero polynomial \(H\) does not vanish identically on that interval. The division by the literal \(x-1\) is therefore what keeps the scalar multiplier within two true grades; taking \(Q\) itself as multiplier would exceed the paid primitive budget at \(f_4=3\).

Thus the actual \(w\) is constant within each of the three masks. Subtract its three constant mask values using the genuine indicators. This clears the head in all the bands without changing \(bw\), and does not presume any raw stage fold or cancellation of individual nonzero weights.

## 2. Exhaust the original fourth ranks

* If \(f_4=3\), \(F_4=U_f\) and the just-earned clearing supplies exactly the remaining premise of the [cleared fourth-rank-three exclusion](../dirk14-width-twenty-unmarked-full-eleven-cleared-masks-grade-four-three-stop/README.md). Its distinct-clock and split-clock arguments are both independent of moving coupling.
* If \(f_4=4\), the [closed fourth-rank-four chart](../dirk14-width-twenty-unmarked-three-masks-zero-moving-complete/README.md) supplies both exits directly.

This covers every fourth rank for the original three-class configuration at two or three clocks in \((13,14,20)\). A single physical clock supporting three values is not a hypothesis of the mask theorem used here and is outside this proof, as are one- and two-class alternatives, other rank windows, and the unrestricted stage minimum. The real interval remains \(20\)–\(21\). This is a mathematical proof with exact arithmetic replay, not a Lean-native whole-tableau theorem.

## Replay

The join reuses the pinned verifier, plus a short exact check of the sign identity and the grade budget. The two modes use symbolic polynomial arithmetic and rational moment coefficient arithmetic respectively.
