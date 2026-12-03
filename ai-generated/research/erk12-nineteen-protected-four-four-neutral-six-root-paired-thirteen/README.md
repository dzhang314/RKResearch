# A fixed paired-last tail cannot put the first positive score at 13 in the neutral six-root chart

**Result.** Retain real strict ordinary nineteen-stage ERK12 at the original protected full-spread flags
\[
 bA=bY,\quad (bA)_{18}\ne0,\quad(f_5,f_6)=(5,7),\quad F_6=F_5+CF_5,
 \qquad(\dim L_4,\dim L_5;r,q)=(4,5;4,4),
\]
escaping \(w=Ad\notin U,\ d=Ac-c^2/2\), actual \(BF_6\subset K\), and the [neutral six-root case](../erk12-nineteen-protected-four-four-neutral-six-root-fixed-scores/README.md) \(R=F-QP\not\equiv0\). In the remaining [paired-last first-13 case](../erk12-nineteen-protected-four-four-neutral-six-root-first-thirteen/README.md#4-paired-last-case-leaves-a-different-exact-finite-restriction), the fixed trailing score orientations are impossible. No clock or tap of the actual raw 11 is used. First score 12 or earlier is outside this result.

## 1. Genuine reflected moments at the actual five scores

Use the strict comparison omitting only original 18; bars are suppressed on its rows and matrix below. Write the suffix of retained positive fixed scores in **reverse physical order** \(a,b,c,d,x\), so their original indices are respectively 17,16,15,14,13. These letters denote reflected clocks, not numerical ordering or weights. All the actual raws preceded \(x\) by the first-13 count, and the only later retained row beyond these five scores is the literal terminal. Each positive score has \(b_y>0,s_y\ne0\) by the [signed-score proof](../erk12-nineteen-protected-four-four-neutral-six-root-fixed-scores/README.md).

The actual last raw 12 at a positive fixed mate gives the earlier [moment relation](../erk12-nineteen-protected-four-four-neutral-six-root-first-thirteen/README.md#4-paired-last-case-leaves-a-different-exact-finite-restriction): its clock is \(x\), and after a common nonzero choice of the scale of \(s\) the moments of \(1/(V_yT'(y))\) are \(m_j=x^j/(j+1)\) for \(1\le j\le5\), with \(V_y=-s_y/b_y\). Let \(T\) be the common five-score hull and \(T_y=T/(Y-y)\). The unique weights of these five anchored moments give the exact ratios
\[
                     S_y:=s_y/b_y=-\frac{xy}{J[YT_y](x)} .
\]
This identity follows either by integrating the anchored cardinal \(Y T_y(Y)/(yT_y(y))\) over \([0,x]\), divided by \(x\), or by the same moment uniqueness. The constant \(x\), each \(y\), and every fixed difference are nonzero. The actual signed ratios are nonzero, and the arithmetic below separately checks all their integral denominators at the split places.

Let \(l=(hA\iota)/Y_{18}\), using original \(Y_{18}\ne0\), and let \(\beta=bY\) on the comparison. The proved [original projected relay](../erk12-nineteen-protected-four-four-neutral-six-root-late-suffix/README.md#2-paid-reflected-relay-and-physical-suffix) gives
\[
             \beta A=bY^2/2+l,\qquad
             (\beta Y)A=bY^3/3+(2a/3)l,\qquad l\in s P_1(Y).
\]
At the literal last score \(a\) both left sides are zero; at the next score \(b\) only \(a\) can contribute. Thus, writing \(U_y=l_y/b_y\), where \(b_y\) is the score weight and not the label \(b\),
\[
            U_a=-a^2/2,\qquad U_b=b^2(b/a-3/2).
\]
This is obtained by eliminating the one actual tap at \(b\) from the two displayed identities; no division by \(3a-2b\) is made. Since \(l/s\) is affine and \(a\ne b\), the full \(U_y\) is
\[
             U_y=S_y\,I_{a,b}\big(U_a/S_a,\ U_b/S_b\big)(y).
\]
Here \(I_{a,b}\) is the unique two-value affine interpolant.

## 2. Two further actual grade-seven marks and the fourth-score determinant

There are genuine degree-two corrections \(R_2,D_2\) on the comparison:
\[
          (\beta Y^2)A=bY^4/4+sR_2(Y),\qquad
                            lA=sD_2(Y).
\]
The first original residual \(b_{\rm old}Y^3 A_{\rm old}-b_{\rm old}Y^4/4\) kills \(E_7\) by true original total grade eleven; it belongs to \(L_4=K+sP_2\). The comparison correction is an additional scalar multiple of \(hA\iota\), also in \(sP_2\), because \(\iota\pi=I-e_{18}h/h_{18}\). For the second, \((hA)_{18}=0\) by strictness, so \(lA=hA^2\iota/Y_{18}\) and the original \(hA^2\) annihilates \(E_7\). These facts do not assume degree-two behavior of an unearned reverse primitive.

At any suffix receiver \(y\), let \(q_z=\beta_z A_{z,y}/b_y\) for its later retained positive score-donors \(z\); the literal terminal gives zero to all four source rows. The four actual equations are
\[
\begin{split}
 \sum q_z &= T_0(y):=y^2/2+U_y,\qquad
 \sum zq_z =T_1(y):=y^3/3+(2a/3)U_y,\\
 \sum z^2q_z &=y^4/4+S_yR_2(y),\qquad
 \sum (U_z/z)q_z=S_yD_2(y).
\end{split}
\]
At \(a\) there is no donor; at \(b\) the sole \(q_a\) is \(q_{a,b}=T_0(b)\); at \(c\) only \(a,b\) occur, with
\[
 q_{b,c}=\frac{T_1(c)-aT_0(c)}{b-a},\qquad
 q_{a,c}=T_0(c)-q_{b,c}.
\]
These three rows fix both polynomials \(R_2,D_2\) by quadratic interpolation at \(a,b,c\), using the last two equations and the nonzero \(S\)-ratios. At actual \(d\) the only donors are \(a,b,c\), so the following matrix must be singular:
\[
 \begin{bmatrix}
 1&1&1&T_0(d)\\
 a&b&c&T_1(d)\\
 a^2&b^2&c^2&d^4/4+S_dR_2(d)\\
 U_a/a&U_b/b&U_c/c&S_dD_2(d)
 \end{bmatrix}.
\]
Indeed it has the right-kernel vector \((q_{a,d},q_{b,d},q_{c,d},-1)\) whether or not any tap is zero or its three donor columns are independent. All rows were traced to original rooted grade payments.

## 3. Exact fixed-tail replay

Run `node replay.js`. The five roots of \(132Y^5-330Y^4+300Y^3-120Y^2+20Y-1\) are the actual reflected fixed set, invariant under reflection. At prime 653 and 1373 the leader 132 is a unit and the five roots reduce to distinct nonzero, nonunit split residues. For every possible first score \(x\) and permutation of the other four scores \(a,b,c,d\), the code computes the expressly calibrated determinant; there are \(120\) orientations. The determinant products are \(163\) and \(960\). The respective products of the 25 anchor-integral denominators \(J[YT_y](x)\) are \(492\) and \(21\); all other denominators are the rational grade constants, fixed nonzero sites or fixed nonzero differences, and these signed ratios. Hence every original determinant can reduce at a place of the fixed splitting field. An original zero determinant would reduce to zero, independent of any unobserved original tableau clock, signed coefficient or tap. The result is written plus exact fixed-field arithmetic, not Lean or a wider width bound.
