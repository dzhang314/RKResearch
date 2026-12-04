# Why every individual output weight is nonzero

Fix a physical stage \(i\). The goal is to find a stage vector \(\mathbf v\) that vanishes at every other stage and has nonzero elementary weight \(\mathbf b^{\mathsf T}\!\mathbf v\). The two Legendre relations give the vector; the order conditions give its elementary weight.

The actual clock–defect pairs are distinct by `clock_defect_pairs_injective`. The native quartic and cubic trace factors give two polynomial equations at every pair:
\[
 U(x,z)\coloneqq L_4(x)-A_2(x)z-Bz^2=0,\qquad
 V(x,z)\coloneqq L_3(x)-D_3(x)z-F_1(x)z^2=0.                     \tag{1}
\]
Here \(L_4(x)=70x^4-140x^3+90x^2-20x+1\) and \(L_3(x)=20x^3-30x^2+12x-1\) are the shifted Legendre polynomials, and the subscripts on \(A_2,D_3,F_1\) give their degree bounds. The coefficient \(B\) may vanish. Write \(y\) and \(w\ne0\) for the clock and defect at stage \(i\).

## A vector supported at stage \(i\)

For a polynomial \(P\), its divided difference at \(y\) is
\[
 \Delta_y P(x)\coloneqq\frac{P(x)-P(y)}{x-y}.                    \tag{2}
\]
This is a polynomial in \(x\), including when evaluated at \(x=y\). Form the two rows of divided differences
\[
 \begin{aligned}
 U_x&\coloneqq\Delta_y L_4-z\Delta_y A_2,
 & U_z&\coloneqq-L_4(y)/w-Bz,\\
 V_x&\coloneqq\Delta_y L_3-z\Delta_y D_3-z^2\Delta_y F_1,
 & V_z&\coloneqq-L_3(y)/w-F_1(y)z.
 \end{aligned}                                                   \tag{3}
\]
The second column uses (1) at \((y,w)\). The rows satisfy
\[
 (x-y)U_x+(z-w)U_z=U(x,z)-U(y,w),\qquad
 (x-y)V_x+(z-w)V_z=V(x,z)-V(y,w).
\]
Hence at every other actual pair, the two rows annihilate the same nonzero coordinate difference. Their determinant is zero there. Use it to define
\[
 S(x,z)\coloneqq U_xV_z-V_xU_z,\qquad
 \mathbf v\coloneqq \bigl(S(c_j,z_j)\bigr)_{j=1}^{s}.           \tag{4}
\]

## Its elementary weight

The polynomial \(S\) has weighted grade at most six, with \(x\) of grade one and \(z\) of grade two. Each monomial in \(S(x,z)-S(x,0)\) contains the pure quadratic defect, so its elementary weight vanishes by a rooted product. Only the scalar trace contributes:
\[
 \begin{aligned}
 \mathbf b^{\mathsf T}\!\mathbf v
 &= -\frac{1}{w}\left[
      L_3(y)\int_0^1\Delta_y L_4(x)\,dx
      -L_4(y)\int_0^1\Delta_y L_3(x)\,dx
    \right]
 =-\frac{1}{2w}.                                               \tag{5}
 \end{aligned}
\]
The two formal integrals are \(70y^3-105y^2+(130/3)y-25/6\) and \(20y^2-20y+11/3\); the bracket is identically \(1/2\). Since \(\mathbf v\) vanishes away from \(i\), (5) is \(b_iv_i\ne0\). Thus \(b_i\ne0\).

The four Lean sources implement this argument with exact divided-difference coefficients and order-condition probes. It requires neither an algebraic closure nor a transversality theorem. The application to the signed fourth-stage incidence is separate.
