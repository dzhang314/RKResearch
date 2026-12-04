# The remaining invariant cubic has two pure indicators and one separate early localized line

**Necessary conditions.** Consider an original real ordinary lower triangular width-twenty order-fourteen Runge–Kutta tableau with genuine ranks \((e_6,e_7,e_{11})=(13,14,20)\). Assume its quadratic defect is \(g=Ac-c^{\odot2}/2=d\chi\), \(d=a^2/2\), with physical indicator \(\chi\) at \(a=c_1\ne0\), and that \(h=Ag\in U_f\), \(z_f=\dim U_f=3\), \(f_4=4\). Assume \(h\) has one exterior support clock \(z\), as in the remaining invariant branch. Then \(h\) is constant on the original mask, and its nonzero exterior value is one constant on its actual support at \(z\). This gives a second pure indicator \(\psi\), with zero pooled weight but possibly nonzero signed raw weights. The third invariant direction can be chosen to vanish on both indicator supports and be supported at exactly one of the next two distinct exterior receiving clocks, with nonzero value at its literal first receiver. A true fourth-grade head clears on both masks, and the resulting exterior seventh Legendre multiplier is nonzero. This is a structural reduction only; the resulting pooled-mask reverse charts are not claimed excluded.

Use the [original quadratic-defect ingress](../dirk14-width-twenty-unmarked-full-eleven-quadratic-support-three/README.md) for \(b\odot g=0\), \(b_s\ne0,c_s=1\), and \(L_7(c)\in F_7\). The first exterior row has clock \(z\ne0,a\) and \(h_z=d z^2/[2(z-a)]\ne0\) from its literal row sum and quadratic moment. Indeed its strict prefix consists only of \(a\) with the same rooted values \(a^j\) at grade \(j\); at zero its actual aggregate and diagonal would vanish, contradicting \(L_7(0)\ne0\). Thus \(F_3=\operatorname{span}(g,h)\). The true cubic defect \(\Delta_3=Ac^{\odot2}-c^{\odot3}/3\) is \(\lambda g+\mu h\). Evaluation at the original first row and literal first exterior gives the independently derived
\[
                   \lambda d+\mu ad=2a^3/3,\qquad
                        \mu d=(z-3a)(z-a)/3 .
\]
The cubic normalization follows by dividing the genuine exterior value \(z^2(z-3a)/6\) by \(h_z\); no equation below divides by \(\mu\).

## 1. Pay the second and third exterior pivots, not just their numerical order

The first exterior clock distinct from \(z\), call it \(y\), exists by the exact scalar square test. Before it all rows are the actual \(a\)-mask or at exterior clock \(z\). The aggregate taps into those two classes are class-constant from the true \(A1,Ac\); hence the rooted values agree within classes throughout that prefix. In particular \(h=ad\) on earlier mask rows and \(h=h_z\) on earlier exterior \(z\)-rows. At \(y\), \(h(y)=0\) makes the actual aggregate mask tap zero. If \(y=0\), \(Ac=0\) then kills the \(z\)-tap, row sum gives zero diagonal, and all rooted values of positive grade vanish by class constancy, contrary to \(L_7(0)\). Otherwise \(Ac=y^2/2,Ac^2=y^3/3\) are exact there because \(g=h=0\). The remaining inputs \(z,y\) give \(y^2(3z-y)/6=0\), so \(y=3z\), with total strict \(z\)-tap \(3y/4\) and diagonal \(y/4\). In particular, for \(\Delta_4=Ac^{\odot3}-c^{\odot4}/4\),
\[
                       Ah(y)=3y h_z/4,\qquad \Delta_4(y)=y^4/36 .
\]

There is a first exterior clock \(r\) different from \(z,y\). At every row earlier than \(r\), all numerical inputs use the three physical groups (mask at \(a\), exterior \(z\), exterior \(y\)). To allow for interposed repeats, use their actual aggregates \(T_a,T_z,T_y\), including the diagonal in its current group. On exterior \(z\)-rows, the first moment and cubic identity after subtracting the row sum are
\[
 (a-z)T_a+(y-z)T_y=-z^2/2,\quad
 (a^2-z^2-\mu d)T_a+(y^2-z^2)T_y=-2z^3/3.
\]
The ratio of the two \(T_a\) coefficients is \(4z/3\). Since \(y+z=4z\), elimination gives \(T_y=0\), and therefore \(h=h_z\) on those earlier \(z\)-rows. On a physical mask row the analogous two equations, subtracting the first-row values and eliminating \(T_a-a=-T_z-T_y\), are
\[
 (z-a)T_z+(y-a)T_y=0,\quad
 (z^2-a^2+\mu d)T_z+(y^2-a^2+\mu d)T_y=0.
\]
The first coefficient ratio is again \(4z/3\); eliminating \(T_z\) leaves \(16z^2T_y/3=0\). Thus \(T_a=a\), \(h=ad\) on every such earlier mask row. This includes \(a=y\) numerically, since mask and exterior are distinct physical groups. At exterior \(y\), \(h=0\) by hypothesis. The exact \(A1,Ac,Ag\) are now constant by class and \(1,c,g\) separate the three classes, so all actual rooted weights are class-constant before \(r\). For a hypothetical \(r=0\), \(Ag=0\) kills the mask tap, \(Ac=Ac^2=0\) kill the two proper taps and row sum kills the diagonal. Literal class constancy would again contradict \(L_7(0)\), so \(r\ne0\).

At that genuine \(r\), \(Ag=0\) kills the mask tap. The actual taps to \(z,y,r\) are uniquely determined by their first three exact scalar moments. Define the true fourth-grade pure vector \(B=\Delta_4-(z^3/h_z)Ah\). The same independently verified [three-node moment calculation](../dirk14-width-twenty-single-value-invariant-cubic-fourth-three-exclusion/README.md#1-one-exterior-clock-two-primitives-would-have-the-wrong-ratio-at-the-next-distinct-receiver) gives
\[
      B(y)=0,\qquad
      B(r)=z^4\frac{R^2(R-3)^3}{12(R-1)}\ne0,\qquad R=r/z .
\]
Here \(Ah(r)\) really is \(h_z\) times the total \(z\)-tap, because the actual earlier mask and \(y\)-values were just proved constant and the former aggregate tap is zero. Thus evaluation of \(F_4\) at these two literal rows has rank two, with its kernel exactly \(F_3\).

## 2. The extra invariant line must appear at one of these literal rows

If \(h\) were nonconstant on the original mask, its local \(a\)-part and \(\chi\) would be independent, and its exterior \(z\)-part would make a third dimension. These would exhaust \(U_f\), with all of \(U_f\) vanishing at the actual \(y,r\) rows, incompatible with the two-dimensional evaluation kernel. Hence \(h=ad\) on the full mask. Then \(H=h-ag\in F_3\) is truly supported only at the exterior clock \(z\). The genuine \(H^2\in F_6\) stays in \(U_f\) by the one-clock support and its degree-two quotient on at least five effective labels. If the nonzero exterior \(H\) values were not constant, \(g,H,H^2\) would exhaust \(U_f\), again vanishing at both actual \(y,r\). Thus \(H=h_z\psi\) for the actual exterior indicator \(\psi\), and \(F_3=\operatorname{span}(\chi,\psi)\) is invariant. Its two pure weight pools are zero, without constraining raw weights within \(\psi\).

By clock invariance the remaining one dimension can be represented by a localized vector \(\phi\) at one numerical clock. The injective evaluation of \(U_f/F_3\) in the two literal rows forces that clock \(\vartheta\) to be one of \(y,r\), with a genuinely nonzero value at its first actual receiving row. In particular \(\vartheta\ne z\). If \(\vartheta=a\) and \(\phi\) includes some original mask values, the true product \(g\phi\in F_6\) is supported only on the actual original mask and thus has zero moving quotient. Since \(\phi\) has a nonzero exterior receiver and \(\psi\) has disjoint support at \(z\), this product must be proportional to \(\chi\). So \(\phi\) is constant on \(\chi\) and subtraction of that constant times \(\chi\) clears it there. It is already zero on \(\psi\). This proves the asserted separation even at a shared numerical clock.

Take a true \(w\in F_4\) as in [the forward bands](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md), \(F_4=U_f+\mathbb Rw\). The products \(\chi w\in F_6\), \(\psi w\in F_7\) are supported on their single clocks. By the degree caps on at least five effective labels each product has zero moving quotient. Each is then proportional to its indicator, since \(\phi\) has a genuine exterior entry outside both. Clear \(w\) on both masks by these true constant shifts.

## 3. The exterior multiplier is nonzero even with the pooled auxiliary mask

Outside the two indicators write \(L_7(c)=\gamma\phi+wS(c)\), \(\deg S\le3\). If \(S=0,\gamma\ne0\), then on the whole exterior at \(\vartheta\), \(\phi=L_7(\vartheta)/\gamma\) is a common nonzero constant, since its literal receiver is nonzero. Thus \(\phi\) provides a third actual indicator, supported on **all** such exterior rows of that clock, disjoint from the two earlier indicators even if their numerical labels coincide. Its ordinary pool is zero because it is true pure; any raw weighted class is allowed. The [independent three-indicator multiplier lemma](../dirk14-width-twenty-three-pure-indicators-nonzero-legendre-multiplier/README.md) then contradicts \(S=0\), before any assumption about clearing the third indicator. If \(S=0,\gamma=0\), all exterior clocks are Gaussian. The physical terminal of clock one must then belong to a pure indicator. Since \(b\odot g=0\) and \(b_s\ne0\), it belongs to \(\psi\), so \(z=1\). But \(y=3z=3\) is exterior even to \(\psi\) and is not a Gaussian node, contradiction.

The remaining configuration therefore has a true extra localized line in addition to the two separate corrected masks, with \(S\ne0\). The rank of the original physical tableau has not been reduced, and no older reverse proof that required individually zero auxiliary weights is claimed transferred here.

## Replay

Both paths check the true order-three tap elimination, including the 16/3 dirty-row coefficient, and reuse the sealed independent three-node residual and denominator checks. The actual physical rank and support deductions are the written proof.
