# At most 3,790 arithmetic-head pairs using the original fifth profile

On the [entire genuine arithmetic-head, mixed-quintic, quadratic-reverse, silent-eighth chart](../sdirk-eight-silent-eighth-arithmetic-genuine-terminal-curve/README.md), every actual pair \((g,s)=(\gamma,c_4/\gamma)\) lies on curves of bidegrees (45,11) and (140,50) with **no common component**. There are at most **3,790 pairs** and **60,640 full tableaux per base embedding**. This is an upper bound on possible arithmetic-front tableaux, not evidence of existence or a change to the unrestricted real 10–11 interval.

Use the [actual five shape rows and physical guards](../sdirk-eight-silent-eighth-entire-arithmetic-clock-finite/README.md): the first stage alone is dirty, only first and eighth have zero ordinary weight, eighth is reverse-live, and stages 2–10 have distinct clocks. Write \(g=\gamma, a=gA, b=gB, q=gs, x=1-g, c=x-gu, y=c_5/g\). The fourth calibration \(D(g,s)\ne0\) is the [two true fourth residual theorem](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md) and \(H=H_4\(s\)\ne0\) the [actual fourth nonhole theorem](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-hole4/README.md). The [fifth-cross equation](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-arithmetic-fifth-cross-zero/README.md) gives \(J h_5=M\) without inverting \(J\). With \(F=\Delta T_{\mathrm{shape}}\), the linear fifth compatibility row is
\[
W_4=M F(gy)-J\Delta S(gy)=0.
\]
This necessary equation, and the original fifth-tap quadratic \(Q_5(g,s,y)=0\), also hold when a fifth slope disappears. No Gauss value, kernel minor, \(J\), or leading coefficient at an unknown clock is inverted here.

Use the [previously proved single genuine terminal curve](../sdirk-eight-silent-eighth-arithmetic-genuine-terminal-curve/README.md) \(T(g,s)=0\), not the unsaturated terminal determinant. Its paid ratio parent is \(h=m_{012}\) of grade 3. In the notation \(m_{ijk}=\det(W_i,W_j,W_k)\), divide \(m_{014}\) by
\[
g^3(s-A)(s-B)(y-A)(y-B)(y-s)
\]
to obtain \(f\) of multidegree \((15,2,15,3)\) in \((g,z,s,y)\). Each factor is nonzero at the actual point by strict diagonal or physical clock distinctness. Next form the fixed (3,2) Sylvester in \(z\) of \(h,f\); its multidegree is (73,0,49,9). Divide by the factors
\[
 (g,s-A,s-B,x-a,x-b,c-a,c-b,x-q,c-q,H)
\]
with exponents \((7,6,6,1,1,1,1,1,1,4)\). The resulting \(B(g,s,y)\) has multidegree (60,0,23,9). Both parents vanish at the same finite physical \(z\), so \(B\) vanishes at the same physical \(y\), including at ratio degree drops. The second fixed Sylvester \(\operatorname{Res}^{(2,9)}_y(Q_5,B)\) has bidegree (156,58). Its exact quotient by \(D^4\) gives the necessary \(C(g,s)\) of bidegree **(140,50)**. Every listed division is performed and multiplied back over \(K=\mathbb Q(t,u)\).

For the quadratic resultant, writing \(Q_5=a_2 y^2+a_1 y+a_0\), the remainder of \(a_2^8 B\) is \(r y+v\). Hence the fixed Sylvester equals \((a_0r^2-a_1rv+a_2v^2)/a_2^8\). This is a polynomial identity over the original coefficient domain: derive it where \(a_2\ne0\) by the two-root norm (or the quotient algebra), then verify the exact division. It holds on every fiber by polynomial identity. It does **not** divide by the value of \(a_2\) at a physical clock. Equivalently, the common finite root always annihilates the image of the fixed-size Sylvester.

At \(g=2\) the actual \(s\)-degrees are **11,50** at three split places; their leading coefficients and Bézout digests are recorded. The (11,50) source determinant therefore cannot vanish identically. As \(T\) is irreducible over \(K\) of positive \(s\)-degree, neither a vertical component nor a finite curve shared with \(C\) is possible over \(K\) or over its algebraic closure (a common geometric component and its conjugates would give a common source factor). This does not require any unknown pair to specialize to \(g=2\). Proper closures in \(\mathbb P^1\times\mathbb P^1\) share no boundary component, since both polynomials attain their respective bidegrees. Their intersection counts at most \(45\cdot50+11\cdot140=3790\) pairs. The separate [shape and reconstruction theorem](../sdirk-eight-silent-eighth-entire-arithmetic-tableau-finite/README.md) gives at most two fifth clocks, four ratios and two orders for the remaining sixth/seventh clocks per pair, or 60,640 tableaux. All real embeddings are covered.

Run `python3 fifth_primary.py` with python-flint 0.9.0. Optional `--graph DIR` selects the original graph folder out of tree. The [stock Lean receipt](../../lean/RKCert/ReviewedNative/SDIRK8ArithmeticOriginalFifthBound.lean) verifies the full first-parent degree, its coprime slice with the actual reduced second parent, and both counts. The separate specialized univariate gamma degrees printed by the source are diagnostics, not a claim about the unresolved characteristic-zero projection.
