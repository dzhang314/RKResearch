# Generic no-mask closure for the complementary old pair

Keep the hypotheses and notation of the complementary-old-pair
note. Thus this is the real fixed-head causal physical chart with
\(M\mathbf g\ne0\), no length-three mean kernel, \(s=g_2\ne0\),
\(b=4-a,t=0\), and both endpoints outside the old labels.
This supplement closes the **zero-mask** branch when the first
row is \(w\) and the second old label \(z\) has \(C(z)\ne0\),
in particular all placements for which \(C(a)C(b)\ne0\).
This includes \(r=a(4-a)=1\); the remaining exceptional values
of \(a\) come only from old evaluations of the cubic
\(\mu=(J-I)K\). Their other clocks and taps are not classified here.

In fact at most one mask is possible in the whole \(M\mathbf g\ne0\)
chart: on old-null inputs the mean map is onto all six means,
because the fresh shares are nonzero. At each mask, (1) of the
companion forces \(v_i=-\gamma k_i\) with \(k_i\ne0\).
Two masks would prevent \(\mathbf v\) from being a unit vector
at just one of them. Therefore there is no multiple-mask
complement to audit. The exactly-one-mask complementary branch
was excluded separately.

## A second two-row constraint with no head moments

Consider a placement with first live row \(w\). The second
row \(z\) is old. Put
\[
 H_w=3sC(w),\qquad A_z=1+(z-w-2)C(z).
\]
The companion gives \(H_w\ne0\),
\(V_w=Q(w)/H_w\), \(U_z-V_z=-C(z)V_z\), and the commutator
constraint
\[
 A_z u_w p_Z(w)+V_w R_T(z)/g_z=0. \tag{A}
\]
Here \(p_Z\) is the quadratic called \(p\) in the companion.
In particular \(u_w p_Z(w)\ne0\), since the nonzero commutator
mean has first entry \(-V_w\ne0\).

Use the clock mark of the literal old-null input
\(K(\mathbf x)-\mathbf g\). It is still old-null, has length
at most three, model \(XK\), and mean \(X\mathbf V\).
One primitive therefore has length at most four and is paid;
we do not mark the primitive again. Let \(p_X\in\mathcal P_2\)
interpolate \(-J(XK)(i)/g_i\) at the old labels. Its primitive
mean is
\[
 E(J(XK))+u(p_X+\theta p_Z).
\]
The first correction removes the old coordinates, and the
remaining old-null pure mean is on the one-dimensional line.
At \(w\) the grouped primitive equals \(wV_w\). At \(z\) the
single fresh strict tap from \(w\) equals \(-C(z)V_z/V_w\)
by the paid transport of \(\mathbf V\); hence the primitive
of \(X\mathbf V\) has value \((z-wC(z))V_z\) there.

The quotient \(B_X\) given by \(J(XK)+Kp_X=QB_X\) is affine.
On the first row, subtraction of \(wV_w\) in the preceding
primitive formula is
\[
 V_w(H_w B_X(w)-p_X(w)-w)+\theta u_w p_Z(w).
\]
On the second row, divide by \(V_z/g_z\ne0\) (no masks) to
get
\[
 \theta R_T(z)=g_z(-p_X(z)-z+wC(z)).
\]
Eliminating \(\theta\) with (A) gives
\[
 A_z[3sC(w)B_X(w)-p_X(w)-w]+p_X(z)+z-wC(z)=0 . \tag{B}
\]
This uses no head moments. The inverse of \(K\) modulo \(Q\)
is \((X^2-4X+r+1)/s\), where \(r=a(4-a)\): at the old labels
its evaluations are \(2,1/s,1/s\). Monic reduction yields
\[
 p_X=-\frac{3(r+2)X^2-4(r+2)X+2r}{12(r-2)},\qquad
 B_X=\frac{3X-1}{6(r-2)}.
\]
Substituting these expressions in (B), its left side is
\[
 \begin{cases}
 1-w,&z=1,\\
 -C(z)(3w-2z-1)/4,&z=a\text{ or }b .
 \end{cases}
\]
For the second identity use \(r=4z-z^2\); it is an exact
rational identity and does not use the replay. Thus \(z=1\)
is impossible, and when \(C(z)\ne0\),
\(z\in\{a,b\}\) with \(w=(2z+1)/3\). There is no exception
at \(r=1\). The remaining formulas are symmetric in the
complementary pair, so rename them \(z=a,b=4-a\) for the
unchanged replay.

## Projection and a third-row constraint

With \(w=(2a+1)/3\), put
\(E_j=\mathcal M(X^j(J-I)(Q(X-w)))\), \(j=0,1\).
They are cubics in \(a\); the terminal condition on the
literal endpoint combination is \(E_0 T=E_1\).
Their cubic Sylvester determinant is separated from zero by
more than \(2^{-18}\), so \(E_0\ne0\) on every surviving
fiber. Thus
\[
 T=E_1/E_0,\quad
 B=\mathcal M(Q(X-w)(E_0X-E_1)),\quad
 U=\mathcal M(XQ(X-w)(E_0X-E_1)),\quad \tau=U/B .
\]
The physical divisor \(B\ne0\) by the single-site scalar
evaluation at \(\tau\); the numerators \(B,U\) have degree
at most six.

The old-null input with mean
\[
 (X-a)\mathbf V+\frac{a-w}{H_w} E Q
\]
has length at most three and vanishes in its first two live
coordinates. Its model is \(f=(X-a)K+(a-w)Q/H_w\).
At the second old live label \(a\), and at the third live
label \(j\in\{1,b\}\), its primitive mean must agree with
its own mean (those rows can read only earlier zero values).
Reconstructing the primitive with its model \(Jf\), as above,
gives at these two rows
\[
 Jf(i)-(i-a)g_i=\theta_* R_T(i).
\]
This holds including \(\theta_*=0\) and any vanishing
evaluation of \(R_T\), and requires no divisions by those
quantities. Write
\[
 L_i=H_w\bigl(J(XK)(i)-a\,JK(i)-(i-a)K(i)\bigr)+(a-w)JQ(i),
 \qquad R_i^{h}=E_0^2 R_T(i).
\]
Then the third-row gate is the single polynomial
\[
 F_j=L_j R_a^{h}-L_a R_j^{h}=0 . \tag{C}
\]
The degree bounds are 14 for \(j=1\) and 17 for \(j=b\):
\(H_w\) has degree at most three in \(a\);
\(L_a,L_b,L_1\) have degrees at most \(7,7,4\),
respectively; and \(R_a^h,R_b^h,R_1^h\) have bounds
\(10,10,6\), respectively. The leading coefficients all
used in the exact cover separate.

To check the companion's first gate on the roots of (C),
the replay uses its polynomial numerator \(G\), clearing
by \(3s^2\mathcal V E_0^3 B\), where
\(\mathcal V=(a-1)(b-1)(b-a)\). Here are exact constructions
for the shared arrays in the replay:
\[
 \begin{gathered}
 D_w^h=E_0B D_w,
 \quad N_i^h=E_0 B N_i,\quad
 g_i^*=s/g_i,\quad h_i=\mathcal V/Q_i(i),\\
 H_a=3sC(a),\qquad G_2=3s+(a-w-2)H_a,\\
 G=3s\mathcal V D_w^h R_a^h
 -G_2\sum_i h_i R_i^h
 \left[D_w^h g_i^* Q_i(w)-
       H_w(sN_i^h+D_w^h g_i^* k_i^*(w))\right].
 \end{gathered}
\]
For \(a\) at the second position \(g_a^*=1\). The other
coefficients \(g_i^*\) are \(2s,1,1\) and \(h_i\) are
\(b-a,1-b,a-1\) in the old order \(1,a,b\).
No root cover of \(G\) or high-coefficient trimming is used.

The signed full-real cover of (C) gives 4 and 9 boxes,
respectively. For \(j=1\) one box contains \(a=1\), an exact
collision root of (C) since \(j=a\); for \(j=b\) one box
contains \(a=2\), similarly since \(j=a=b\). The derivative
separates throughout each of those two boxes, so there is no
other root in it. All other eleven boxes fail \(G=0\)
with margin greater than \(2^{-6}\). This covers all
generic placements without numerical clock scans.

Run `python3 -B sdirk16-nonsparse-complementary-generic.py`
beside the first complementary companion. This is a written
proof with exact directed replay, not a Lean theorem or a
claim about a global width-16 stage bound.
