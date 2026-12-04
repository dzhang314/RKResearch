# Two defect classes at distinct clocks force fourth pure rank four and an exact two-receiver form

**Necessary conditions.** Consider an original real ordinary lower triangular 20-stage Runge–Kutta tableau with order at least fourteen, \((e_6,e_7,e_{11})=(13,14,20)\), and exactly two genuine nonzero quadratic-defect classes at two distinct numerical clocks. Then \(f_4=4\); neither of its first two distinct exterior clocks is zero, and no exterior origin precedes their second witness. Its initial exterior errors have the exact form below. If the forward invariant pure dimension is two, the actual moving head clears on both masks irrespective of weighted coupling. If that dimension is three, its extra invariant direction is exterior-nonzero and localized at one of the first two proper witnesses. No two-class exclusion or new stage bound is asserted.

Write the mask clocks as \(a,b\), with constant nonzero defect values \(d_a,d_b\), and take \(a\) to be the original first clock. The [original full-eleven ingress](../dirk14-width-twenty-unmarked-full-eleven-quadratic-support-three/README.md) pays \(a\ne0\), \(bg=0\) and \(L_7(c)\in F_7\); \(b_s\ne0\) follows from the narrower-width exclusion. Thus exterior rows exist. The two actual indicators belong to \(F_3\) by interpolating \(g,Cg\) at \(a,b\). They already span \(F_3\) since \(f_3\le2\). This gives the literal identities \(Ag=0\), \(Ac=c^2/2\), \(Ac^2=c^3/3\) on **all** exterior rows from the genuine pure defects of grades two and three.

## 1. Pay the physical absence of an early exterior origin before projecting

Before the first exterior row, the aggregate taps into the two physical mask classes on any row are determined by its row sum and its \(Ac\) value. The \(2\times2\) matrix of \(1,c\) on \(a,b\) is nonsingular. Both right-hand sides are constant within each mask, hence the actual rooted values of every tree are constant within each mask on this prefix, by induction on grade (unary extension sees only those class aggregates).

If the first exterior row were at zero, at that row \(Ac,Ac^2,Ag\) would all be zero. For nonzero distinct \(a,b\), the first two equations force both mask taps zero. If \(b=0\), the first equation kills the \(a\)-tap and the third kills the \(b\)-tap because \(d_b\ne0\). Row sum zero then gives diagonal zero; every nontrivial rooted value there would vanish, by actual class constancy on its strict prefix. Its grade-seven pure \(L_7(c)\) would vanish at zero as well: positive-grade scalar model monomials vanish at zero and only the same true constant-one term could survive. This is impossible. Let \(u\ne0\) be that first exterior clock. Both mask classes must have appeared before it: if only one could contribute, \(Ag=0\) forces its tap zero, so row sum gives diagonal \(u\) and contradicts \(Ac=u^2/2\).

Now consider the three groups consisting of the two masks and exterior rows at \(u\). The matrix of \(1,c,g\) on those three groups is nonsingular. Otherwise, since \(1,c\) are independent, it gives \(g=\lambda(c-u)\) on this physical prefix including the first exterior pivot, where \(g=0\) and \(\lambda\ne0\). Applying \(A\) at that pivot gives \(Ag=\lambda(u^2/2-u^2)\ne0\), impossible. Thus through every row strictly before the first new exterior clock, the actual aggregate taps into the three groups are fixed by \(A1,Ac,Ag\). Their right-hand sides are constant within each group by the genuine \(F_3\) description. Again all rooted values are class-constant throughout that prefix, independently of diagonal signs and repeated or interposed mask rows.

A first new exterior clock cannot be zero either. The matrix of \(c,c^2,g\) on these same three groups is nonsingular: \(c,c^2\) are independent when \(a,b\ne0\); if \(b=0\), then \(u\ne a\) because otherwise the actual \(Ac^2=aAc\) at the first exterior pivot contradicts \(u^3/3=a u^2/2\). This again gives independence. A singularity would therefore give \(g=\lambda(c^2-uc)\), after evaluating at the exterior group, with \(\lambda\ne0\). But the true \(Ag\) at the first \(u\) would be \(\lambda(u^3/3-u^3/2)\ne0\). Thus at a hypothetical new origin the three true equations \(Ac=Ac^2=Ag=0\) constrain all three strict aggregates to zero. Row sum and literal class constancy again make every positive-grade rooted value vanish at the supposed origin, contradicting \(L_7(0)\ne0\).

There is a second distinct exterior clock \(v\ne u\): all weighted rows are exterior and the true degree-twelve square test forces at least seven distinct ordinary weighted clocks. Consequently the first physical new exterior witness is proper \(v\ne0\), with no exterior origin preceding it.

## 2. The true fourth pure exit and its exact mask form

Restrict to the actual exterior by \(\pi\), let \(E\) insert zeros on the masks, and let \(B=\pi A E\) be the lower triangular principal operator. This is only a scalar projection, not an order-preserving physical deletion. For a scalar \(P(c)\) of degree at most three, the removed input is a constant value on each mask and hence an actual element of \(F_3\). Its \(A\)-image and the original pure discrepancy \(A[P(c)]-JP(c)\) lie in \(F_4\). Thus the projected exterior primitive errors lie in \(\pi F_4\). The two probes \(P=(x-u)(x-v)\), \(xP\) have zero actual exterior input through both witnesses. Their ideal primitive matrix has determinant
\[
      \det\begin{pmatrix} JP(u)&J[xP](u)\\ JP(v)&J[xP](v)\end{pmatrix}
                     =u^2v^2(u-v)^3/24\ne0 .
\]
Hence \(\dim\pi F_4\ge2\). As \(F_3\) contains the two mask indicators and strict pure gains into \(f_6=6\) give \(f_4\le4\), this proves \(f_4=4\), exact exterior rank two, and bijective evaluation of \(\pi F_4\) at these two actual receiving rows.

For each exterior row its two mask aggregates satisfy \(Ag=0\); write them uniquely as \(T_i(d_b,-d_a)\). Define the scalar functional \(\ell(P)=d_bP(a)-d_aP(b)\) and write \(H=\pi(Ac^3-c^4/4)\). The actual exterior identity is
\[
                  B[P(c)]=JP(c)-T\,\ell(P)+H\,[x^3]P ,
                                 \qquad \deg P\le3 .
\]
The last term is genuinely the original grade-four primitive discrepancy, since all lower scalar primitive errors vanish at exterior rows. Rooted generation through grade four shows \(\pi F_4=\operatorname{span}(T,H)\): unary inputs at grade at most three give only this primitive discrepancy and \(A F_3\), while all pure factors in rooted sums of total grade at most four have grade at most three and vanish outside the masks. Scalar product profiles have no pure error. Thus both \(T,H\) are independent.

For clarity the first two proper probes earn literal guards. Put \(m_j=\ell(x^j)\). At \(u\), using \(x-u\) and \(x(x-u)\) shows \(T_u(m_1-u m_0)=-u^2/2\) and \(T_u(m_2-u m_1)=-u^3/6\). In particular \(T_u\ne0\) and
\[
                         m_0u^2-4m_1u+3m_2=0 .
\]
For \(P=(x-u)(x-v)\), \(T_u\ell(P)=u^2(3v-u)/6\) and \(T_v\ell(P)=v^2(3u-v)/6\). Both right-hand sides cannot vanish, so \(\ell(P)\ne0\); in particular \(3v-u\ne0\), and \(T_v=0\) if and only if \(v=3u\).

## 3. The two actual invariant ranks

The forward invariant dimension \(z_f\) is either two or three by the [one-exit cap](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md), since the two masks are already invariant.

* At \(z_f=3\), the proper degree cap gives \(F_4=U_f+\mathbb R w\): a moving numerator in degree one or higher would gain degree three within \(F_6=U_f+w\mathcal P_2\), contradicting the actual degree-three injection in \(F_7/U_f\). Thus \(\pi U_f\) has dimension one by the exact exterior rank two, and is clock-invariant (the projection commutes with clocks). The rank-two evaluation at \(u,v\) forces this actual localized direction to be nonzero at one of those receiving rows, so it is supported at exactly one of their numerical clocks. If \(T\) is itself that local direction, it must be supported at \(u\) since \(T_u\ne0\), and then \(v=3u\). Conversely, if \(\pi U_f\) is localized at \(u\) and \(v=3u\), \(T\in\pi U_f\), since the kernel of evaluation at the literal \(v\) on \(\pi F_4\) is exactly that local line.
* At \(z_f=2\), \(U_f=F_3\) is the actual mask span. The same degree advance gives \(F_4=U_f+w\mathcal P_1\), so \(w\in F_4\) is a genuine representative of the one-exit generator. It can be cleared without a coupling hypothesis. For otherwise the genuine \(g w\in F_6\) is \(u_0+w Q(c)\) with \(Q\ne0,\deg Q\le3\), forcing \(Q(c)=0\) at every exterior row with \(w\ne0\). Subtract the two genuine mask values from \(Q(c)\), yielding \(Z\in E_3\) with scalar profile \(Q\) and supported outside the masks and all \(w\)-live rows. There is a nonzero entry by the true degree-six ordinary square test for \(Q\). Its first such physical row has \(w=0\) exterior, so \(L_7(c)=0\) by the genuine \(F_7\) band there; the clock is an interior, in particular nonzero, Gaussian root. The true \(K_A Z\in F_5\) is zero there, forcing the true diagonal zero by the strict-zero prefix. The true \(A[Q(C)Z]\in E_7\) also vanishes there literally and has zero pure correction there, contradicting its nonzero scalar primitive \(\int_0^{c_i}Q(x)^2dx\). Thus \(w\) is constant on each mask, and their actual indicators clear it. The two first proper receiving heads are then nonzero since \(\pi F_4=w\mathcal P_1\) has rank-two evaluation there.

The primitive identities and projections here retain the stated ranks only; the remaining geometric and weight alternatives require further work. The real 20–21 interval is unchanged.

## Replay

The script reuses the existing pinned verifier. The two exact modes check the receiver determinant, the mask normalization and the finite grade budgets. The original classwise induction and nonsingularity arguments give the physical scope.
