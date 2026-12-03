# The regular q-first formal \(D\)-root factor is impossible

**Result.** Retain the real strict nineteen-stage ordinary rooted ERK12
protected flags
\[
 bA=bY,\qquad (bA)_{18}\ne0,\qquad(f_5,f_6)=(5,7),\qquad
 F_6=F_5+CF_5,\qquad(\dim L_4,\dim L_5;r,q)=(4,5;2,5).
\]
Use the two-layer, q-first singleton chart with nonzero affine marker
\(Q\), no common root with \(F=XD_5\), and no occupied active nonfixed
pole. Retain the earned actual regular guards \(D(r)D(x)\ne0,\ x\ne1\)
and the nonzero early determinant \(\Delta\) of the
[true rank-collapse packet](../erk12-nineteen-protected-two-five-q-first-affine-rank-collapse/README.md).
Let \(a\) be the formal root of the affine scalar \(D\); it is not a
physical abscissa by definition. Then \(\mathcal Q(a)\ne0\), where
\(\mathcal Q\) is the scalar quadratic below. This rules out the entire
formal-root factor \(G_2=0\) of the earlier scale projection. The
regular \(\Delta\ne0,\ G_2\ne0\) case stays open. No unrestricted
width-nineteen or native Lean claim is made.

## 1. Retain the original two scalar marker probes

Use normalized clocks \(2,z,r,x,y\) at the actual original
clean rows \(5,7,9,10,11\), with nonzero \(t=c_3\) and
\(r=c_8/t\). They are distinct and nonzero, and \(x\ne1\)
by the [old3 clock exclusion](../erk12-nineteen-protected-two-five-q-first-affine-marker-regular-old3-repeat/README.md).
In particular all divisions by \(x-1\) or by the originally
distinct differences are legitimate, while no inverse of
\(W_r\) or \(W_x\) is used. Put
\[
 \begin{gathered}
 P=3z^2-15z+20,\quad
 S(X)=-[X(z-2)^2+z^2-7z+12]/P,\quad D=S+(3+z+r)/5,\\
 K=X(X-2)(X-z),\quad E_r=(X-1)K,\quad E=(X-r)E_r,\\
 B_r=JE_r,\quad B_*=J[XE_r]+(5S+3+z)B_r,\quad
 \mathcal Q(X)=12P B_*(X)/[X^2(X-2)(X-z)] .
 \end{gathered}
\]
Here \(J\) integrates from zero, and \(\mathcal Q\) is a quadratic
polynomial of degree at most two. Use \(M_s=-B_*(s)/D(s)\) at
\(s=r,x\), \(C_*=K(r)^2/(2M_r)\), \(V=r+r(r-1)(2z+1-3r-5C_*)\),
and \(\tau=V(r-2)(r-z)/M_r\). The original \(M_r\ne0\)
is paid by the genuine stage-nine primitive.
The [actual two stage-ten reads](../erk12-nineteen-protected-two-five-q-first-affine-rank-collapse/README.md#3-exact-collapse-including-all-specialized-degrees)
give \(A_2(z,r,x)=0\), with \(A_2\) the primitive numerator of
\[
 \frac{-[C_*-(x-r)\tau]\mathcal Q(x)-6P D(x)(x-2)(x-z)}{x-r}.
\]
The removed denominator is \(5\mathcal Q(r)^2\) for this exact
coefficient choice, and \(\mathcal Q(r)\ne0\) follows from \(M_r\ne0\),
\(D(r)\ne0\) and the old distinct nonzero clocks.

Use \(S_0=z^2P(z-2)\) and the original determinant-zero proof's
[independent early marker equations](../erk12-nineteen-protected-two-five-q-first-affine-zero-early-determinant/README.md)
\[
 L(X)=S_0D_5(2t)+(X-2)[8D_5(zt)-z^2P D_5(2t)],\qquad
 \mathcal S(X)=X D(X)D_5(tX)S_0-\tfrac32 (JE)(X)L(X).
\]
They follow from the actual \(F(tX)=w_X Q(tX)\)
and the original \(W_X=-JE(X)/D(X)\) at \(r,x\).
In particular \(f_r(z,r,t)=0\) with
\(\mathcal S(r)=-r(z-r)(r-2)(z-2)f_r/40\) in the replay's normalization.
Let \(Z_q(z,r,t,X)\) be the primitive, denominator-cleared monic
quotient of \(\mathcal S(X)\) by \(X(X-2)(X-z)(X-r)\).
The physical calibration proves zero remainder at the original
parameters: \(0,2,z\) are identities and the fourth root is
the actual \(f_r=0\). Thus \(Z_q(z,r,t,x)=0\).
This retains the whole original marker even at specializations
where a formal \(D\)-root would satisfy its numerator spuriously.

## 2. Saturate only the clean-ten quadratic

Write \(5P D(X)=d_1X+d_0\), with
\(d_1=-5(z-2)^2\ne0\),
\(d_0=P(3+z+r)-5(z^2-7z+12)\), and \(a=-d_0/d_1\).
The primitive numerator of \(\mathcal Q(a)\) is \(G_2(z,r)\)
of bidegree \((8,2)\).
Synthetic division gives a polynomial identity
\[
 d_1^2 A_2(X)=(d_1X+d_0)\widetilde A_1(X)+R(z,r),
 \qquad G_2\mid R.
\]
The replay checks this identity and divisibility in
characteristic zero. Let \(A_1=lX+u\) be the primitive
integer polynomial proportional to \(\widetilde A_1\).
If \(G_2=0\), the original \(D(x)\ne0\) therefore gives
\(A_1(x)=0\). **No factor is removed from \(Z_q\).**

If \(l=0\), then \(u=0\). The gcd of the two padded
\(r\)-resultants for \((G_2,l)\) and \((G_2,u)\) is, up to a
nonzero constant,
\[
 (3z-5)(3z^2-9z+4)(z-3)^2 P^2(9z^2-46z+60)^2 z^4(z-2)^9.
\]
The latter two quadratic factors \(P,9z^2-46z+60\) have
no real roots, and the stage guards rule out \(z=0,2\).
At \(3z^2-9z+4=0\) the exact \(r\)-gcd is 1.
At \(z=5/3\) it is \(r\), and at \(z=3\) it is \(r-4\);
both have \(D(r)=0\), also forbidden. Thus the original
\(l\ne0\) and \(x=-u/l\) with no degree-loss exception.

Take the primitive padded resultants
\[
 C_3=\operatorname{Res}_x(A_1,Z_q),\qquad
 P_Z=\operatorname{Res}_t(f_r,C_3),\qquad
 \Pi=\operatorname{Res}_r(G_2,P_Z).
\]
The original common roots give \(C_3=P_Z=\Pi=0\); this
forward implication is valid even if any projected
polynomial drops degree at a candidate. The exact
degree-1015 \(\Pi\) is proportional to
\[
 \begin{split}
 &(3z-5)^{20}(3z^2-9z+4)^{30}(z-3)^{35}
   (9z^2-46z+60)^{35}P^{65}z^{100}(z-2)^{181}\\
 &\qquad{}\cdot
 (27z^4-261z^3+956z^2-1580z+1000)^5 H_{23}^5 H_{284}.
 \end{split}
\]
The small real \(r\)-gcds with \((G_2,P_Z)\) are the same
three checked above. The added quartic has no real roots
by the exact root count. In the degree-23 field,
\(\gcd_r(G_2,P_Z)\) is linear, and the unique
\(x=-u/l\) satisfies **exactly** \(D(x)=0\) (while
\(D(r)\ne0\)). This check is in the characteristic-zero
field of \(H_{23}\), not inferred from the vanishing of a
reduced denominator. Irreducibility and all the exact
small-fibre checks are performed by the replay.

## 3. The degree-284 field fails the actual fifth clean

On physical 11 use the genuine grade-six recurrence
\(\Psi(y)M_y=F_*(y)\) and the genuine grade-seven
\(YH\)-primitive from the true rank-collapse packet,
where \(H=Y(Y-2)(Y-z)(Y-r)(Y-x)\).
In the notation of that proof the scale-free numerator
\(\mathcal N_{YH}/H\) has degree at most three.
There is also the separate homogeneous original marker after
inserting the recurrence:
\[
 \frac{\Psi(Y)[-2YD_5(tY)-15B_r(Y)\Lambda(Y)]
                       -3F_*(Y)\Lambda(Y)}{H(Y)},
 \qquad \Lambda=L/S_0 .
\]
It has degree at most two. At the original parameters the two
monic divisions have zero remainder because all five preceding
clean values have already been paid. Both quotients vanish at
\(y\), which is distinct from the five anchors. This does not
divide by \(\Psi(y)\) or by a potentially vanishing later
marker value. The scale-free condition is paid by the original
strict advance of a grade-six input cleared on the five true
dirty axes, not by a scalar-only comparison tableau.

The leading coefficient of \(H_{284}\) survives at thirteen.
The squarefree residue factors have all nine degrees
\(3,6,7,15,25,36,41,69,82\).
At every place the original \(G_2\) has its degree-two
leader in \(r\); its gcd with \(P_Z\) is linear. The original
\(f_r\) has its degree-five leader in \(t\); its gcd with
\(C_3\) is linear. These leader checks make the actual \(r,t\)
integral over any extension of the place. The coefficient \(l\)
has nonzero residue, so \(x=-u/l\) is integral too.
All actual denominator differences, \(P,D(r),D(x),M_r,E(x)\)
and the four-read determinant are nonzero there. The
scale-free quotient retains its degree-three leader, so
the actual \(y\) is integral. For each of the nine fields,
the marker quotient has nonzero determinant for multiplication
in the three-dimensional quotient by the scale-free cubic
at the unique permitted scale residue: its norm has gcd 1
with the linear \(t\)-gcd. Thus no reduced \(y\) can satisfy
both original equations. This excludes every actual
characteristic-zero place, not merely finite-field points.

Run `python -B replay.py` with SymPy/python-flint as a standalone
exact replay. The bounded steps take one leading-loss projection,
one saturated scale projection and small residue-field operations;
the much larger generic \(\Delta G_2\ne0\) system is not used.
