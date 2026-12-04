# The mixed weighted origin between fourth and fifth is impossible at rank sixteen

**Exclusion and scope join.** Consider an actual real ordinary width-20 order-14 lower-triangular tableau in the nonzero-moving, non-\(C(2)\), cleared three-mask \(f_4=4\) cell, with \((e_6,e_7,e_8,e_9,e_{11})=(13,14,15,16,20)\), invariant adjoint rank three, no irregular poles, and a repeated exterior terminal. After the full literal causal same-head class projection, the unique retained weighted origin cannot occur between the fourth and fifth distinct proper weighted witnesses. Together with the [early origin cut](../dirk14-width-twenty-unmarked-three-masks-early-projected-origin-exclusion/README.md) and [same-exponent cuts](../dirk14-width-twenty-unmarked-three-masks-rank-sixteen-origin-uniform-cut/README.md), this closes **all \(e_9=16\)** of the stated repeated-terminal rank-three cell. The \(e_9=17\) branch and other width-twenty cells are not included.

## 1. Which exponent occurs on each actual read

Use the literal projected scalar \(v\), moving head \(h\), diagonal \(X\), operator \(B\), and actual zero-weight mask and exterior pooled guards of the earlier packets. Let \(z_1,\ldots,z_5\) be the first five distinct proper projected numerical labels, and \(V_t(x)=\prod_{i\le t}(x-z_i)\). Both the fourth and fifth diagonals have been proved zero by their actual commutator pivots, independently of the origin. The [two strict marked kernels](../dirk14-width-twenty-unmarked-three-masks-rank-sixteen-origin-uniform-cut/README.md#2-exact-strict-fourth-and-strict-fifth-cuts-including-the-effective-head) show that, after one common head normalization,
\[
                w_i=h_i/v_i=z_i V_4'(z_i),\qquad 1\le i\le4 .
\]
At the fourth kernel in this placement \(JP=\kappa xV_4\) and its mark is \(h q_*\). At the fifth kernel \(JP=\kappa x^2V_5\), but its mark is **\(Xh q_*\)**; one power cancels, and the barycentric atoms of both cuts are \(z_i/w_i\). No difference in the two unmodified Hankel matrices is assumed.

Put \(U_3=V_3,\ V=V_4=(x-z_4)U_3\), \(L_a[x^j]=x^j/(j+a)\). This is only a polynomial calculation after the actual tableau and prefix budgets have been paid. Because the origin is after the fourth, both fourth-pivot scalar inputs \(vU_3(X)\) and \(vXU_3(X)\) are zero strictly before the fourth and have zero output there too. For the first, degree three, the exact projected error is \(h\) times an affine (including \(NU\subset M_5\)); for the second, degree four, it is also \(h\) times an affine. Their scalar primitive formulas are \(JU_3=x L_1U_3\) and \(J[xU_3]=x^2 L_2U_3\). On dividing by the true \(z_i\) in \(w_i=z_i V'(z_i)\) at the first four proper witnesses, these two reads therefore give
\[
 \begin{split}
 W=L_1 U_3&=D V'+E V,\\
 W_2=x L_2 U_3&=G V'+H V,
 \end{split}
 \qquad D,G\text{ affine},\quad E,H\text{ constant}.
 \tag{1}
\]
The first polynomial has degree three, so \(E=-4D'\). Each polynomial identity follows because the difference after matching the affine multiplier on the four proper roots, simple and nonzero, is a constant multiple of \(V\).

At the fifth, the origin has already appeared. Use \(v X V(X)\), zero on the strict prefix including the origin, with true zero output at the explicit fifth. Its error is \(h\mathcal P_2\); the actual zero output and zero primitive at the origin force the multiplier to vanish there. Thus it is \(Xh\) times an affine. Dividing \(J[x V]=x^2 L_2V\) by \(x^2\) at the four proper witnesses now gives
\[
 L_2 V=A V'+B_0 V,\qquad A\text{ affine},\quad
 B_0=1/6-4A' .
 \tag{2}
\]
The second anchored fifth probe \(vX^2 V(X)\) would similarly give \(xL_3 V\) with a quadratic multiplier after the same true origin root. It is not needed in the mixed comparison below, which instead uses both fourth reads. Thus no unanchored fifth probe uses a prefix containing a nonzero origin.

## 2. Exact mixed elimination, including all guards

Let \(K=A'+B_0\) and \(T=x\partial+1\). The definitions imply \(TW=U_3\), \(TW_2=xU_3\); also \((x\partial+2)L_2 V=V\). By (1), \(TW_2-xTW=0\). At a root of \(V\), differentiating (1) and (2) and eliminating the \(xV''\) term gives
\[
             (A+xK)(G-xD)=xA(G'+H+3xD') .
 \tag{3}
\]
For clarity, the coefficient of \(V'\) in \(TW_2-xTW\) is
\(G-xD+x(G'+H-x(D'+E))\);
the coefficient of \(V'\) from (2) after applying \(x\partial+2\) is \(xK+2A\). Multiplying the former by \(A\) and subtracting the latter multiplied by \(G-xD\) yields (3) because \(V'\) is nonzero at all four roots and \(D'+E=-3D'\). Both sides have degree at most three, so (3) is a polynomial identity. This step divides by neither \(A(r)\), \(D(r)\), nor any actual tableau weight.

Write \(a_0=A(0), a_1=A'\), and \(V=\sum_{i=0}^4 v_i x^i\) with \(v_4=1, v_0\ne0\). The latter nonzero value follows from the four proper clocks. Coefficient comparison in (2) gives
\[
             (4-i)\left(a_1+\frac1{6(i+2)}\right)v_i
                      = a_0(i+1)v_{i+1},\qquad 0\le i\le3.
 \tag{4}
\]

* **\(a_0=0\).** The \(i=0\) equation with \(v_0\ne0\) forces \(a_1=-1/12\). The other three left factors are nonzero, so \(v_1=v_2=v_3=0\). Since the nonzero \(z_4\) is a root, \(V=x^4-z_4^4=(x^2-z_4^2)(x^2+z_4^2)\). It has at most two real roots, not the four distinct real proper labels.
* **\(a_0\ne0,\ D'\ne0\).** Equation (3) at zero gives \(G(0)=0\). Put \(g_1=G'\), cancel the common polynomial factor \(x\) in (3), and evaluate again at zero to obtain \(H=-D(0)\). The remaining identity is \(K(g_1-D)=4D'A\). Comparing slopes, using \(D'\ne0\), yields \(-K=4a_1\), hence \(a_1=-1/6\). All four left factors in (4) are then nonzero. The resulting recurrence \(v_i/v_{i+1}=-6a_0(i+2)/(4-i)\) fixes the monic quartic to
  \[
        V(x)=5\int_0^1 (xt-6a_0)^4\,dt .
  \]
  This is a polynomial identity (expand the integral). For any real \(x\ne0\) the fourth power is nonnegative and is positive on an interval because its affine base is not identically zero. The same expression at \(x=0\) is the strictly positive polynomial value \(5(6a_0)^4\); equivalently it is the continuous extension of \((5/x)\int_0^x(t-6a_0)^4\,dt\). Writing the integral on \([0,1]\) proves positivity for either sign of \(x\), with no clock ordering or integration orientation assumption. This contradicts every real root of \(V\).
* **\(a_0\ne0,\ D'=0\).** In (1), \(E=0\) and \(D\) is a nonzero constant because \(L_1 U_3\ne0\). Applying \(T\) gives \(U_3=D(xV''+V')\). At each of the three distinct roots of \(U_3\), substitute \(xV''=-V'\) into the differentiated (2). It gives \((xK+A)V'=0\). The affine polynomial \(xK+A\) vanishes at those three points, so is identically zero. Its value at zero is \(a_0\ne0\), contradiction.

These cases exhaust \(a_0,D'\) without hypotheses on the sign of a diagonal, a weight, or a clock. No division by a clock is used except at an actual proper nonzero numerical witness in (1) and (2).

## 3. Full rank-sixteen placement dispatcher

The weighted origin is unique after the actual same-head merge and cannot coincide with a proper witness. If it precedes the third witness, the earlier root-refund exclusion already applies. If it lies between third and fourth, both strict cuts and the two fifth primitive comparisons use \(a=2\) in the same-exponent packet. If it lies between fourth and fifth, its correct mixed comparison is (1)–(4) above. If it follows the fifth, both cuts use \(a=1\) in the same-exponent packet. Thus no physical placement of the retained origin survives in this exact \(e_9=16\) family. The proof changes no original tableau, and it does not improve the unrestricted real DIRK14 stage interval.

## Replay

Both exact modes verify the eliminated polynomial via different calculations, the slope equation and all guard branches, and the two quartic coefficient recurrences. The actual marked causal trace and fixed prefix hypotheses are the mathematical inputs pinned separately. No compiler or network action is performed.
