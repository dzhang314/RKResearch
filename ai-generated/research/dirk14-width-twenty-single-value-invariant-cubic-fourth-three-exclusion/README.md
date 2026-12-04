# A sole quadratic defect with invariant cubic error cannot have fourth pure rank three

**Theorem.** Let an original real ordinary lower triangular 20-stage Runge–Kutta tableau have order at least fourteen and true numerical ranks \((e_6,e_7,e_{11})=(13,14,20)\). Assume \(g=Ac-c^{\odot2}/2=d\chi\), with \(d=a^2/2\), where \(\chi\) is one actual pure indicator at \(a=c_1\ne0\). If \(h=Ag\) belongs to the maximal clock-invariant pure subspace \(U_f\subset F_6\), then \(f_4=4\). More precisely, the actual exterior support of \(h\) is at one numerical clock in this branch, whether \(f_4=3\) or four is considered; a genuinely moving \(h\) elsewhere must use at least five exterior numerical clocks. No width-twenty impossibility is asserted.

The [original full-eleven ingress](../dirk14-width-twenty-unmarked-full-eleven-quadratic-support-three/README.md) pays \(b_s\ne0\), \(b\odot g=0\), and the genuine \(L_7(c)\in F_7\). The first physical exterior row is at a clock \(z\ne0,a\), with \(h_z=d z^2/[2(z-a)]\ne0\): its strict prefix consists only of \(a\), the actual row sum and quadratic condition give its aggregate strict tap, and at zero the same equations would kill every lower rooted weight there and contradict \(L_7(0)\ne0\). This argument is stated directly in the [two-exterior-clock fourth-rank-four proof](../dirk14-width-twenty-single-value-two-exterior-pure-clocks-exclusion/README.md). In particular \(F_3=\operatorname{span}(g,h)\).

By the [actual forward clock cap](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md), \(1\le z_f=\dim U_f\le3\). A nonzero quotient in \(F_3/U_f\) would be a polynomial of degree at most \(2-z_f\) on at least \(8-z_f\) effective head labels, so it would have nonzero local quotient at at least six numerical labels. The original dirty mask lives only at \(a\). Thus an \(h\) with at most four exterior labels must be invariant, and if invariant can have at most two exterior labels, since their local components and \(\chi\) are independent. It suffices to handle the one- and two-exterior-clock invariant cases at \(f_4=3\).

## 1. One exterior clock: two primitives would have the wrong ratio at the next distinct receiver

Assume \(h\) is exterior-supported only at \(z\), and suppose \(f_4=3\). Before the first different exterior clock, all physical rows belong to the original mask at \(a\) or the exterior clock \(z\). The aggregate taps into these two classes are determined by the literal \(A1,Ac\) and are class-constant, since \(a\ne z\). Thus all rooted weights are class-constant within this prefix. There is a first different exterior clock \(y\), since the exact scalar moments do not admit just two clocks. It cannot be zero: \(Ag(y)=0\) makes the total mask tap zero (all its nonzero \(g\) entries are the single \(d\)); \(Ac=0\) then makes the total \(z\)-tap zero. Row sum makes the diagonal zero, and actual class constancy would force \(L_7(0)=0\).

At this proper \(y\), \(g=h=0\), so \(Ac=y^2/2\) and \(Ac^2=y^3/3\), as the pure cubic space is spanned by \(g,h\). The aggregate mask tap is zero. The two available numerical inputs with nonzero aggregate tap are \(z\) and the current diagonal at \(y\). The exact quadratic polynomial relation on these two inputs gives \(y^2(3z-y)/6=0\), hence \(y=3z\); the first and zeroth moments give aggregate tap \(3y/4\) at \(z\), with diagonal \(y/4\). The genuine fourth primitive defect \(\Delta_4=Ac^{\odot3}-c^{\odot4}/4\) thus takes value \(y^4/36\ne0\) there.

If \(h\) varies on the original mask, \(g,h,Ch\) are independent: the exterior value at \(z\) first kills the scalar coefficient of \(h\) relative to \(Ch\), and two different mask values at \(a\ne z\) kill the remaining two. They would span \(F_4\) and all vanish at \(y\), impossible for \(\Delta_4\). Thus \(h\) is constant on the mask, necessarily \(ad\) from the original first row. In particular \(Ah(y)=h_z(3y/4)\) by the zero mask tap. Outside the original mask and the numerical clock \(z\), the restriction of \(F_4\) has dimension at most one because \(F_3\) vanishes. The nonzero value of \(Ah\) at \(y\) therefore proves the global exterior identity
\[
                       \Delta_4=(z^3/h_z)Ah
       \quad\text{outside the mask and the numerical clock }z.        \tag{1}
\]

Let \(r\) be the first exterior clock different from both \(z,y\). To exclude an intervening origin, we must earn class constancy even for \(z\)-rows interposed after \(y\). The genuine cubic defect \(\Delta_3=Ac^{\odot2}-c^{\odot3}/3\) equals \(\lambda g+\mu h\) since \(F_3=\operatorname{span}(g,h)\). At the first \(z\), the two-clock computation gives \(\Delta_3(z)=z^2(z-3a)/6\); its ratio with \(h_z\) is
\[
                        \mu d=(z-3a)(z-a)/3 .
\]
This identity does not divide by \(\mu\). On any exterior \(z\)-row before \(r\), use its genuine aggregate taps \(T_a,T_z,T_y\) into the three currently available physical classes, including its own diagonal in \(T_z\). The exact first moment after eliminating the row sum is
\((a-z)T_a+(y-z)T_y=-z^2/2\). The cubic discrepancy identity similarly gives
\((a^2-z^2-\mu d)T_a+(y^2-z^2)T_y=-2z^3/3\).
The ratio \((a^2-z^2-\mu d)/(a-z)=4z/3\) differs from \(y+z=4z\). It follows that \(T_y=0\) and \(T_a\) is the original constant \(z^2/[2(z-a)]\). The actual \(h\)-value on every such \(z\)-row is therefore \(h_z\). Any earlier exterior \(y\)-row has \(h=0\); the right-hand sides \(A1,Ac,Ag\) on the three groups are now all class-constant. The independent profiles \(1,c,g\) on those groups (numerical \(z\ne y\), and a nonzero mask value \(g\)) make their aggregate taps and then all rooted values constant. This holds also if \(a=y\), since the two groups then have different \(g\).

Consequently \(r\ne0\): at a first such origin, \(Ag=0\) kills the mask aggregate and \(Ac,Ac^2=0\) kill both the \(z,y\) aggregates by \(zy(z-y)\ne0\); diagonal and all positive rooted values would vanish. At the actual nonzero \(r\ne z,y\), the mask tap remains zero, and the literal taps at \(z,y,r\) are uniquely fixed by \(A1=r,\ Ac=r^2/2,\ Ac^2=r^3/3\). Write \(R=r/z\). In units of \(z\), their values at the normalized nodes \(1,3,R\) are
\[
             -\frac{R^2(R-9)}{12(R-1)},\qquad
              \frac{R^2}{12},\qquad
              \frac{R(R-3)}{3(R-1)} .
\]
Here \(Ah(r)\) is exactly \(h_z\) times the \(z\)-tap. Subtracting the \(z\)-term from the actual cubic moment and its scalar model gives
\[
            \Delta_4(r)-(z^3/h_z)Ah(r)
                = z^4\frac{R^2(R-3)^3}{12(R-1)}\ne0 .
\]
This contradicts (1). No order-preserving stage deletion or sign assumption on the taps was used.

## 2. Two exterior clocks: the independent third-exterior determinant applies

Let the exterior clocks of \(h\) be \(u,v\), \(u=z\ne0\), and \(u\ne v\). Since \(h\in U_f\) and \(g\) adds an independent dimension, here \(z_f=3\). The genuine \(gh\in F_5\) is supported at only \(a\), so is in \(U_f\) by the effective label comparison. Its zero exterior restriction forces it to be a multiple of \(\chi\). Thus \(h=ad\) on the original mask. The true \(H=h-a g\in F_3\) has exterior support exactly \(u,v\); \(H^2\in F_6\) is on the same two labels and belongs to \(U_f\) by the degree-two quotient cap on five effective labels. Hence \(H\) is a constant nonzero value on each of its two localized supports, which gives two true indicator classes in \(U_f\) (even if \(v=a\) numerically). The independent \(g,h,Ch\) exhaust \(F_4\), so \(F_4=U_f\) under the hypothesized rank three.

Let \(y\) be the first physical row outside the three indicators. On the strict prefix \(1,c,g\) separate the three classes because \(u\ne v\) and \(d\ne0\). The aggregate equations \(A1,Ac,Ag\) have class-constant right-hand sides, hence all rooted weights are constant within these classes throughout the prefix. If \(y=0\), \(Ag=0\) kills the mask tap. If \(u,v\ne0\), \(Ac,Ac^2\) kill the other two taps. If \(v=0\), \(Ac=0\) kills the \(u\)-tap and \(Ah=0\) kills the \(v\)-tap since its \(h\)-value is nonzero. The pure right-hand sides used here are exact because \(F_4\) is supported on the three indicators. The usual zero row consequence contradicts \(L_7(0)\).

Put \(P=(x-u)(x-v)\). The true grade-two contrast \(Z=P(c)-P(a)\chi\) vanishes on all three indicators. At this first \(y\), \(K_A Z\) vanishes by purity in \(F_4\); its zero strict prefix implies \(-a_{ii}^2P(y)=0\). The two pure-corrected reads \(AZ,A(CZ)\) therefore give \(JP(y)=J[xP](y)=0\). Since \(y\ne0\), these force \(y=u+v,\ uv=y^2/6\), and \(P(y)\ne0\) makes the actual row explicit. Its mask tap is zero by \(Ag=0\); its taps to the two exterior indicator classes are both \(y/2\), by \(A1,Ac\). Both classes have therefore appeared. The two exterior \(h\)-values sum to zero by \(Ah(y)=0\); denote them by \(h_*, -h_*\).

At the first outside row of clock \(r\ne y\), the four strict-prefix classes are the original mask, the two indicators, and the outside \(y\)-class. Such a row exists by the scalar moments. For these groups the \(h-a g\) values are \(0,h_*,-h_*,0\), and the \(g\) values are \(d,0,0,0\). Thus the profile matrices with columns \(1,c,g,h\) and \(c,c^2,g,h\) have determinants respectively \(d h_* y\) and \(2d h_*uv y\). The first makes all rooted prefix values class-constant by \(A1,Ac,Ag,Ah\). The second excludes \(r=0\) by \(Ac,Ac^2,Ag,Ah\), zero strict aggregates and \(L_7(0)\ne0\), just as in the [independent same-clock two-value third-pivot proof](../dirk14-width-twenty-single-clock-two-values-fourth-three-third-pivot-exclusion/README.md).

Now \(AZ\) is zero on all three indicators: it is zero at each debut by the literal prefix, and is class-constant globally by its scalar profile \(JP\) and pure part in \(F_3\). Since \(JP(y)=0\), both \(AZ\) and \((C-yI)Z\) vanish strictly before \(r\). Their grade-four outputs have exact scalar values at \(r\), so the same actual diagonal would satisfy
\(\lambda JP(r)=J^2P(r)\) and \(\lambda(r-y)P(r)=J[(x-y)P](r)\). The already verified identity \(J^2P(r)(r-y)P(r)-J[(x-y)P](r)JP(r)=y r^2(r-y)^4/72\ne0\) contradicts this. This excludes the two-clock invariant branch at \(f_4=3\); the separately pinned fourth-rank-four case excludes its other \(f_4\).

## Replay and scope

The two modes check the actual three-node moment residual and the two new chronology determinants, and recheck the independent third-pivot arithmetic on its pinned valid input. The remaining invariant branch has \(f_4=4\) and a single exterior \(h\)-clock; a truly moving \(h\) is a separate branch. The unrestricted real interval remains 20–21 for order fourteen.
