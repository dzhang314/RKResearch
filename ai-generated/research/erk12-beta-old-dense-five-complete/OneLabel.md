# The remaining one-quadratic-label cases

Use the notation of README.md. All calculations that need rank three are on the original raw rows. If a listed local row duplicates an earlier one literally, the full original V5 rank rules it out.

## Independent square

Suppose \(E=\operatorname{span}(\delta,\delta^2)\) has dimension two. It is clock invariant, supported at \(a\). If a true size-three defect leaves \(E\), it and its \(C\) multiple show \(D\) is clock invariant. Thus assume \(v,w\in E\). Off \(S\) the physical stages are now truthful through size three.

Raw 3 at a nonzero clock must be rough (otherwise its chain-three stage state is impossible); at zero it would duplicate origin. It therefore has clock \(a\) and a second nonzero quadratic defect \(\sigma\ne -a^2\); equality would duplicate raw 2. Put \(h=a^2+\sigma=U_2(3)\ne0\). On \(S\), \(v,w\) are polynomials of degree at most two in the actual quadratic defect, each with zero constant coefficient. At the first two rough rows the chain-three defects are both \(-a^3\), and the bush-three defect is \(a^3/2+3a\delta/2\). If raw 4 is rough then all its preceding nonzero clocks are \(a\), so the same affine bush formula applies there. Its difference from the fixed quadratic profile polynomial for \(w\) has exactly the first two defect values as roots (it is nonzero at \(\delta=0\)). Hence raw 4 would have an old defect value and actual chain stage state zero, making it a literal copy of raw 2 or 3. An honest raw 4 at zero also duplicates origin by its truthful \(C,U_2\) reads. Therefore raw 4 is truthful through three at a nonzero \(y\). Its actual \(C,C^2,U_2\) reads imply
\[
 y=3a/2,\quad A_{42}+A_{43}=y^2/(2a),\quad A_{43}h=y^3/3 .
\]
The preceding-column matrix at \(a,a,y\) read by \(C,C^2,U_2\) has determinant \(ahy(a-y)\ne0\).

On honest rows the grade-four defect rank is at most one. At raw 4 the true size-four difference \(A(w-v)\) is nonzero, since \(w-v\) on raw 2 is zero and on raw 3 is \(3ah/2\). If raw 5 were honest at \(z\), put \(H=A_{52}+A_{53}\), \(J=A_{54}\). The true \(A\delta=0\) at each honest row implies \(A_{i3}=a^2(A_{i2}+A_{i3})/h\) through these two rows; hence on rows 4/5 the chain-four defect is proportional to the actual aggregate \(A_{i2}+A_{i3}\), with multiplier \(-2ay^2\) fixed from raw 4. For raw 5, the two clock reads and this chain read give, with \(H'=aH\),
\[
 H'+yJ=z^2/2,\quad (2y/3)H'+y^2J=z^3/3,\quad
 4y^3J-z^4+2y^2H'=0 .
\]
The last residual is \(-z^2(z-y)^2\). Therefore \(z=0\) or \(y\), and actual truthful through-three equality plus the full three-column determinant forces literal duplication.

Thus raw 5 is a third rough row at \(a\). Its quadratic value differs from both earlier ones, because equality would give identical through-three reads and hence a literal duplicate by the same determinant. To have five distinct scalar labels (the endpoint already occurs), raw 6 and 7 must be honest at new distinct nonzero clocks \(z,w_0\). In the rough chain-three polynomial, the quadratic coefficient is nonzero: its values \(-a^3\) agree at two distinct nonzero quadratic defects while the constant is zero. Therefore the original paid \(b\delta v=0\), together with \(b\delta^2=0\), gives \(b\delta^3=0\). The nonzero distinct rough values at exactly three raws imply all their weights vanish by ordinary Vandermonde. All remaining nonzero clocks \(y,z,w_0\) must then be live, and \(w_0=1\) by \(bA=b(1-C)\). The scalar four-label rule \(0,y,z,1\) is Lobatto degree five: its nodal polynomial integrated against \(1,X\) gives \(y+z=1,\ yz=1/5\), and the internal weights are both \(5/12\).

Let \(F_i=4A_i C^3-c_i^4\) be the true bush-four stage defect. On raw 4 one has \(F_4=2a^2y^2-y^4\). On raw 6 only previous nonzero labels \(a,y\) are available, and its true C2/C3 states give
\[
 F_6=4((a+y)z^3/3-ay z^2/2)-z^4.
\]
The paid \(b(C-1)F=0\) ignores the origin and clock 1, and the three rough weights are dead. But with the indicated Lobatto relations and \(a=2y/3\) the residual is exactly
\[
 \tfrac5{12}\big((y-1)F_4+(z-1)F_6\big)=1/90.
\]
This completes the independent-square case.

## Dependent square: true cubic defect profiles and clock blocks

Now \(E=\mathbb R\mathbf1_S\); all nonzero quadratic values equal \(-a^2\). Raw 3 must be honest quadratically at a nonzero clock \(x\): a rough \(a\) with equal defect copies raw 2, and an honest zero copies origin. Therefore \(v_3=-x^3\) proves \(\bar v\ne0\) modulo \(E\).

The quotient by \(E\) splits into clock eigenspaces (diagonal clock action, with one subdirection removed from the \(a\)-block). Let the modular support of \(\bar v\) count its nonzero clock blocks. If it is two, \(\bar v,C\bar v\) span \(D/E\) and that span is invariant because it is exactly its two eigendirections. If it is one and \(\bar w\) is not proportional to \(\bar v\), \(E,v,w\) span \(D\) and \(C\) preserves that span by the true size-four profile reads. Both are excluded by ClockInvariant.md. If the support is at least three, \(C^2\bar v\) is independent of \(\bar v,C\bar v\); since both \(w,Cw\) belong to \(D\), \(\bar w\) must be proportional to \(\bar v\). The only remaining one-block case is also aligned this way.

In either aligned case, write \(W=v+a^3\mathbf1_S\). Comparing the proportionality at raw 2 and at raw 3 gives the exact identity
\[
 w-v=-\frac{3a}{2x}W,\qquad A\mathbf1_S=-\frac{W}{2ax}.
\]
The second follows from the true size-three difference \(w-v=-3A\delta\). At a rough row \(W\) equals the actual chain-three stage state; at an honest quadratic row it equals \(v\).

## Three or more modular clock blocks

Now \(D=E+\operatorname{span}(W,CW)\). The genuine through-four differences show \(AW\in D\). Its values at raw 2 (where \(W_2=0\)) and raw 3 (where \(W_3=-x^3\), \((AW)_3=0\)) give \(AW=\lambda(C-x)W\). Write \(C_{\rm h}^j=C^j-a^j\mathbf1_S\) for the clock power with the rough rows zeroed. The genuine chain-four defect, after removing \(4AW\) and the rough term, similarly gives
\[
 4A C_{\rm h}^3-C_{\rm h}^4=R(C)W,\qquad \deg R\le1,\quad R(x)=x .
\]
Evaluation at raw 2 kills any extra \(E\) coefficient, and raw 3 gives the stated \(R(x)\).

Raw 4 at rough \(a\), or honest zero, would have \(W_4=3A_{43}x^2\) and \(aA_{42}+xA_{43}=0\), hence \(A_{43}=0\) from the aggregate identity and literal duplication. At honest nonzero \(y\), unchanged true clock and chain reads give
\[
 A_{43}=y^2(y-x)/x^2,\qquad v_4=y^2(2y-3x).
\]
Equality \(y=x\) gives the raw-3 duplicate. If \(v_4=0\) with \(y\ne x\), \(AW_4=A_{43}W_3\ne0\) contradicts the equation for \(AW\). Therefore \(\lambda=-x/(2y-3x)\), and \(R(y)=(4x(y-x)-y^2)/(2y-3x)\).

For an honest raw 5 at \(z\), set \(H=A_{53}\), \(J=A_{54}\), \(V=v_5\). The first clock and chain equations and the two size-four read equations are
\[
\begin{split}
 xH+yJ&=z^2/2+V/(2x),\qquad x^2H+y^2J=(z^3+V)/3,\\
 -x^3H+v_4J&=\lambda(z-x)V,\qquad
 4(x^3H+y^3J)-z^4=R(z)V .
\end{split}
\]
Eliminating \(H,J\), the last two affine equations in \(V\) have cross determinant \(xz^2(x-z)(y-z)^2/(2y-3x)\). If \(z=0\), their \(V\) coefficients cannot both vanish (their relevant factors are \(x-2y,5x-4y\)), so the only solution is the origin duplicate. At \(z=x\) their respective factors \(y+x,2y-x\) cannot both vanish either, and the unique solution duplicates raw 3. At \(z=y\), the same reasoning makes a raw-4 duplicate unless \(y=2x\). Thus this branch requires \(z=y=2x\).

For a rough raw 5 (\(c_5=a\)), use \(H,J\) as above, with \(W_5=3(x^2H+y^2J)\). The actual zero quadratic stage state forces \(-xH/2+y(1-3y/(2x))J=0\). If \(J=0\), the row duplicates raw 2. Otherwise the genuine \(AW\) and \(R\) equations, after substitution, require
\[
 3ax+xy-2y^2=0,\qquad -3ax+3ay+5xy-4y^2=0 .
\]
Their sum gives \(a=2(y-x)\); the other then gives \((2x-y)(3x-2y)=0\). Thus again \(a=y=2x\), so raw 5 has clock \(y\). These eliminations do not assume distinctness of \(a\) from \(x,y\).

In this forced \(y=2x\) geometry \(R(C)=y-C\). At any honest raw 6 at clock \(c\), its earlier honest nonzero clock sites are only \(x,y\), whether raw 5 is honest or rough. Consequently
\[
 A_6 C_{\rm h}=c^2/2+v_6/(2x),\qquad
 A_6 C_{\rm h}^2=(c^3+v_6)/3,\qquad
 4A_6 C_{\rm h}^3-c^4=(y-c)v_6 .
\]
The identity \(C_{\rm h}^3=(x+y)C_{\rm h}^2-xy C_{\rm h}\) on the available sources yields \(v_6=c^2(c-y)\) when \(c\ne y\); raw 3 has the same formula. Now test the true paid \(b(C-y)(C-1)v=0\). Raw 4/5 are killed by \(C-y\), and raw 7 by \(b_7(1-c_7)=0\). The rough contributions vanish by \(b\delta v=0\), since \(\delta=-a^2\mathbf1_S\); their pure polynomial replacement has zero weight too because \(b\mathbf1_S=0\). At the other positions the honest formula applies. Therefore exact scalar quadrature would give
\[
 0=\int_0^1 X^2(X-y)^2(X-1)\,dX<0 ,
\]
a contradiction.

## One modular clock block, aligned

Here \(\bar v\) is localized at \(x\), the clock of the honest quadratic raw 3. The genuine \(W,w-v\) identities above still hold. First suppose \(x\ne a\), so \(W\) is supported exactly within the \(x\)-block, with \(v=-a^3\) on all rough \(a\) sites. A rough raw 4 or an honest zero gives a literal duplicate, from \(A\mathbf1_S=-W/(2ax)\) and the two early clock reads. An honest \(x\) at raw 4 gives the raw-3 duplicate by the same two equations used above. Any other nonzero \(y\) at raw 4 is truthful through size three, so \(A_{42}=0\), \(A_{43}=y^2/(2x)\), \(y=3x/2\).

Outside \(E+\mathbb R W\)'s support there is only one grade-four defect direction. On the actual honest non-\(x\) rows 4/5 its ratio between the chain-four defect and \(AW\) is fixed at 4, where \(AW_4=-x^3A_{43}\ne0\). If raw 5 were honest at \(z\ne x\), its true through-three equations and this chain-four ratio would be
\[
 xH+yJ=z^2/2,\quad x^2H+y^2J=z^3/3,\quad
 4y^3J-z^4+2xy^2H=0,\qquad H=A_{53},\ J=A_{54}.
\]
The exact residual is \(-z^2(z-y)^2\) because \(y=3x/2\). At either resulting \(z=0\) or \(y\), \(A_{52}=0\) by \(W=0\), and the earlier actual two scalar reads make a literal duplicate. A rough \(a\) at raw 5 would have \(W=0\) and all of its \(U_2,U_{3,\rm chain}\) zero, forcing its two aggregate taps to the distinct honest clocks \(x,y\) zero, and therefore it too is a literal duplicate of raw 2. Thus raw 5 is honest quadratically at clock \(x\).

Before and including raw 6, the bush-four defect on any honest raw with clock \(c\) is now
\[
 F_{\rm bush}(c)=F(c)+K v,\qquad
 F(X)=4(x+y)X^3/3-2xyX^2-X^4,
\]
where \(K\) is a single constant independent of the row. Indeed \(AC_{\rm h}=c^2/2+v/(2x)\), \(AC_{\rm h}^2=(c^3+v)/3\), \(A C^3=A C_{\rm h}^3-a^2v/(2x)\), and the only available nonzero honest sites are \(x,y\). If raw 6 is rough, it has \(W=0\), zero \(U_2,U_{3,\rm chain}\), and zero tap sum to the earlier rough bank. Its two aggregate taps to \(x,y\) are both zero by those reads, hence its bush-four defect is \(-a^4\), the same as raw 2. The paid \(b(C-1)F_{\rm bush}=0\) therefore agrees with \(b(C-1)F(C)\): the honest correction \(v\) is supported at \(x\) with zero weighted mass (by \(b v=0\) and the constant rough values), and the rough correction is constant with zero weighted mass. Raw 7 is ignored by \(b_7(1-c_7)=0\).

If instead \(x=a\), all \(v,w,\delta\) are supported at this common label. On honest rows \(w=-v/2\). At a rough raw 4 with clock \(a\), \(w_4=-a^3\) because its quadratic stage state is zero and earlier nonzero clocks are all \(a\). The exact difference identity above then forces \(v_4=-a^3\), making literal duplication of raw 2. At an honest raw 4 at \(a\), \(w_4=a^3/2\) from its truthful quadratic read, so \(v_4=-a^3\) and it duplicates raw 3. An honest zero duplicates origin by its \(C,U_2\) reads. Hence raw 4 is honest through size three at a different \(y=3a/2\) by the \(C,C^2\) equations, with \(A_{42}=0,\ A_{43}=y^2/(2a)\). If raw 5 had a different label from \(a\), its \(W=0\) would again force \(A_{52}=0\). The very same original fourth-state comparison on non-\(a\) rows gives \(-z^2(z-y)^2=0\) and literal duplication, as above. Thus raw 5 has label \(a\).

In this latter subcase the only nonzero scalar clocks available through raw 6 are \(a=x,y\), even including all rough rows. The actual bush-four defect across these rows is
\[
 F_{\rm bush}=F(C)+\tfrac43(x+y)w-2xy\delta
\]
by \(AC^3=(x+y)AC^2-xyAC\). Again the two correction terms vanish in the true \(b(C-1)\) test and the seventh row is ignored. In both subcases \(y=3x/2\), so the strictly nonzero simple integral is
\[
 0=\int_0^1 (X-1)\big((10x/3)X^3-3x^2X^2-X^4\big)\,dX
  =\frac{15(x-1/3)^2+1/3}{60}>0 .
\]
This concludes every remaining one-label branch.
