# Affine old pair: a generic clock reduction and the one-mask closure

**Scope.** In the same fixed-head causal physical six-site chart,
suppose ordinary order ten, \(M\mathbf g\ne0\), \(g_2\ne0\), no
length-three mean-kernel vector, and the old family \(b=2a-1\).
Both terminal live labels \(T,\tau\) are outside the three old
labels \(1,a,b\). Write \(w\) for the sixth label. Exactly one
mask is impossible. With zero masks, away from explicit finite
exceptional \(a\)'s, there are only finitely many ordered clock
frames. No no-mask exclusion, finiteness of taps, or unrestricted
stage claim is made.

## The same paid clock model

Use \(Q=(X-1)(X-a)(X-b)\), \(D_x=q_x B_6'(x)\),
\(u_x=(M\mathbf g)_x=\lambda/D_x\), and \(\lambda\ne0\)
as in the complementary-old-pair note. At most one mask is
possible: old-null inputs have arbitrary means, whereas each
mask imposes \(v_i=-\gamma_k k_i\) with \(k_i\ne0\) for the
same kernel coefficient \(\gamma_k\). The full-old-hull endpoint
argument and its moment consequences therefore apply here unchanged.
In particular
\[
 \mathcal M((X-T)(J-I)(Q(X-w)))=0,\qquad
 \mathcal M(Q(X-w)(X-T)(X-\tau))=0. \tag{1}
\]

For \(D=a^3-7a^2+10a-2\) the old strict tap is
\(-2(a-1)(3a-5)/D\); an actual distinct old frame has \(D\ne0\).
The quadratic interpolant of the old \(\mathbf g\) is
\[
 K=-X^2/2+2X-1-(3a-5)(X-1)(X-a)/D .
\]
Write \(K=k_2X^2+k_1X+k_0\), \(s=K(a)=g_2\),
\[
 c=k_1+(2k_2/3-1)(1+(X-1)/(2s))+2k_2X/3,\qquad C=1+c.
\]
The no-early-kernel identities \(L\mathbf g=(1+(X-1)/(2s))
\mathbf g,\ 3\mathbf d=2(L+X)\mathbf g\) give
\(L(K(\mathbf x)-\mathbf g)=JK(\mathbf x)+c(X)\mathbf g\)
on the full unprotected block. Thus the actual old-null input
\(K(\mathbf x)-\mathbf g\), of length at most two, has means
\(V_x=K(x)-u_x\) and primitive means
\(U_x=JK(x)+c(x)u_x\). Its paid old-null commutator mean is
\(Z=(XS-SX-S^2)V\), of length at most four. In particular it
is nonzero and spans the old-null pure mean line.

The polynomial \(JK+cK\) vanishes at all old labels and equals
\(\gamma Q\) with \(\gamma=k_2(c'+1/3)\). Direct substitution
gives
\[
 \gamma=\frac{(a-3)(a-2)^2(a-1)^3}{3(a^2-4a+2)D^2},\qquad
 g_b=-\frac{(a^2-4a+2)(4a^3-24a^2+39a-17)}{2D}.
\]
Here \(\gamma\) is a polynomial coefficient, unrelated to the
kernel coefficient \(\gamma_k\) above.

## Exactly one mask

One mask \(i\) forces the model \(R_T\) of the normalized
terminal input to vanish at the other two old labels, by the
old-row identity in the companion. If the mask is at \(a\) or
\(b\), first cover \(R_T(1)=0\); the cover has two \(T\) boxes.
The divided quartic \(R_T/(X-1)\) gives three boxes in each
for the remaining unmasked old label \(u\). Lift with
\(a=(u+1)/2\) or \(a=u\), respectively. This gives twelve boxes.

For a mask at \(1\), let \(P_T(h)=R_T(1+h)\), so both \(h\)
and \(2h\) are roots, with \(h=a-1\ne0\). Require
\[
 P_T(h)=0,\qquad D_T(h)=(P_T(2h)-P_T(h))/h=0 .
\]
Use the padded quartic/cubic Sylvester determinant in \(h\).
It is universally divisible by the quartic leading coefficient
\(p_4(T)\): when the universal variable \(p_4\) is zero the
two symbolic leading coefficients vanish, so the padded
Sylvester matrix has its first column zero. The quotient has
degree at most twelve in \(T\), since the determinant has degree
at most fourteen and \(p_4\) is quadratic. On its four covering
boxes \(p_4(T)\ne0\). Cover the real roots of \(P_T\) in each,
retaining just boxes where \(D_T\) can vanish. This gives four
boxes for \(a,T\). Independently, cover the two roots of
\(p_4(T)\); at an actual root \(P_T\) is its true cubic. All six
root boxes in those two cubic fibers fail \(D_T=0\). Nothing
is inferred by dividing the resultant at an actual leading drop.

On all sixteen retained boxes the replay verifies the divisors
for projecting \(w,\tau\) from (1), all six clocks distinct,
and nonzero \(K(i),C(i)\) on the old labels. These guards are
checked **after** the terminal projection; that projection does
not require nonzero \(g_b\) or nonzero \(\gamma\). No old label
can lead here: an unmasked old first label \(i\) would require
\(C(i)=0\) from \(U_i=V_i\), while a masked first label would
give \(Z_i=-V_i=0\), impossible for a nonzero old-null pure
mean. In the latter argument all three \(g_i\ne0\), so the
pure kernel coefficient cannot be zero, and at a mask the
old-null pure mean is nonzero by \(k_i\ne0\).
Therefore \(w\) is first and the mask imposes the cut
\[
 D_w(JK-K)(w)+D_i K(i)C(w)=0 .
\]
In the twelve side boxes the margin exceeds \(2^{-12}\);
in the four center boxes it exceeds \(1/2\). This excludes the
one-mask branch, not just a convenient nonsingular slice of it.

## Generic no-mask clock finiteness

Exclude as finite exceptional \(a\)'s the zeros of any old
\(K(i),C(i)\) or \(\gamma\). Then \(w\) must be first,
\(C(w)\ne0\), and \(V_w=\gamma Q(w)/C(w)\ne0\); these last
claims follow from first-row equality and \(JK+cK=\gamma Q\).
The second live clock \(z\) is old, and no mask gives
\(V_z\ne0\). Set \(A_z=1+(z-w-2)C(z)\).
Use the same length-three \(X(K(\mathbf x)-\mathbf g)\)
and its length-four primitive as in the revised complementary
proof. Let \(p_X\) interpolate \(-J(XK)(i)/g_i\) on the old
labels and \(B_X=(J(XK)+Kp_X)/Q\). Eliminating its pure
coefficient with the first two commutator rows gives
\[
 H_z(a,w)=A_z[(C(w)/\gamma)B_X(w)-p_X(w)-w]
                 +p_X(z)+z-wC(z)=0. \tag{2}
\]
The proof is identical: the primitive at \(w\) equals \(wV_w\)
and at \(z\) equals \((z-w C(z))V_z\); the identity
\(J(XK)+Kp_X=Q B_X\) replaces the complementary factor
\(3sC(w)\) by \(C(w)/\gamma\). Unlike the complementary
family this is in general a cubic in \(w\).
At \(a=0,b=-1\), \(K=-3X^2+9X/2-1,\ C=1-X/2,\ \gamma=1/2\),
\(p_X=-7X^2/17-3X/34\), \(B_X=33X/68-3/34\).
Up to nonzero scales the three cubics at this test point are
\[
 5w^3-15w^2-46w+56,\quad
 5w^3-5w^2-66w+12,\quad
 15w^3+5w^2-238w-96.
\]
This also verifies that any drop of the \(w^3\) coefficient
lies over finitely many \(a\)'s.

Write \(E_j(a,w)=\mathcal M(X^j(J-I)(Q(X-w)))\), \(j=0,1\).
They are affine in \(w\); their two-coefficient determinant
is nonzero at \(a=0\) in the exact sealed head box, so its
zeros are exceptional \(a\)'s. Away from them, (1) gives
\[
 T=E_1/E_0,\qquad
 \tau=U/B,\quad
 B=\mathcal M(Q(X-w)(E_0X-E_1)),\quad
 U=\mathcal M(XQ(X-w)(E_0X-E_1)).
\]
Here \(E_0=0\) with \(E_1=0\) was excluded, and \(B\) is
nonzero on a physical frame by the single-site scalar evaluation.

There is a second shared polynomial cut from the commutator.
Write \(Q_i=Q/(X-i)\), \(N_i=\mathcal M(Q_i(X-T)(X-\tau))\)
and \(k_i^*(w)=(K(w)-K(i))/(w-i)=k_1+k_2(w+i)\).
Since \(D_i=D_w+(i-w)N_i\), the old-null pure quadratic
interpolation from the complementary argument gives
\[
 \frac{u_w p_Z(w)}{Q(w)}
 =\sum_i\frac{R_T(i)}{Q_i(i)}
 \left(\frac{k_i^*(w)-(\gamma/C(w))Q_i(w)}{g_i}
                      +\frac{N_i}{D_w}\right).
\]
The paid second commutator row requires
\(A_z u_w p_Z(w)+V_w R_T(z)/g_z=0\). Substituting yields
\[
 0=\gamma D_w R_T(z)/g_z+
 A_z\sum_i\frac{R_T(i)}{Q_i(i)}
 \left[D_w\frac{C(w)k_i^*(w)-\gamma Q_i(w)}{g_i}
                              +C(w)N_i\right]. \tag{3}
\]
Replace \(D_w,N_i\) by their numerators over \(E_0B\),
and \(R_T(i)\) by its numerator over \(E_0^2\). The lifted
(3) is a polynomial \(G_z(a,w)\) in \(w\) with rational
functions of \(a\) as coefficients over the field containing
the sealed head moments. All old-clock divisors in its
construction have already been guarded.

Over that field, reduce multiplication by \(G_z\) in the
cubic quotient by the monic version of (2). Its three-by-three
determinant is a rational function of \(a\). A common real
root \(w\) annihilates the image under evaluation, so that
determinant must vanish. At \(a=0\) all three determinants
are nonzero by directed arithmetic (absolute values
greater than \(2^{35}\)), with the exact cubics above.
Consequently none is identically zero in \(a\). Together
with the guards, this gives finitely many \(a\)'s; each such
\(a\) has at most three \(w\)'s per second-label choice and
unique \(T,\tau\) on actual frames. The excluded exceptional
values of \(a\) are not included in this clock-finiteness
conclusion, and no root search for the generic norm is asserted.

Run `python3 -B sdirk16-nonsparse-affine-old-pair.py` beside
the first complementary-old-pair companion. This verifies the
small shared arithmetic, not a formal Lean result.
