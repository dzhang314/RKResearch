# The fourteen-seed rank-three fifth fit is impossible

**Theorem.** Use the original width-25, real, strictly explicit order-sixteen chart of the [fixed-grid endpoints](../erk16-width25-eighth-nine-rank-seven-fourteen-fixed-grid-ends/README.md): \(f_8=9\), zero first reverse seed, \(\dim L_6=7\), seven distinct numerical quadratic-seed labels on fourteen physical seed rows, and a nonzero extra offseed read in \(E_8^\perp\). Let \(r\) be the rank of the actual fifth polynomial fit on the seed sites. Then \(r\ne3\). This excludes the original rank-three deficit-one and deficit-two cases; it does not exclude \(r=2\) or give an unrestricted stage floor.

Write \(Y\) for multiplication by the original reflected clock \(y=1-c\), \(N=A^{\mathsf T}\), and \(J=\{i:d_i=0,\ y_i b_i\ne0\}\). Let \(G\) be the physical zero-seed \(yb\)-zero sites other than the literal origin and terminal, \(h=|G|\). Let \(\mathcal H\) be the compensated blind space on \(G\cup\{t\}\) with zero ordinary mass and \(U\subseteq\mathcal H\) the original seed-null kernel of \(F_5\), dimension \(5-r\). The original \(F_7\) vanishes on \(J\), \(Y U\subseteq U\), and \(L_5=D_5=\mathbf d\,\mathbb R[Y]_{\le4}\). Both of these spaces are original, by the [seven-label offseed census](../erk16-width25-eighth-nine-rank-seven-offseed-three-clock-floor/README.md) and [low lifts and trace](../erk16-width25-eighth-nine-rank-seven-fifteen-seeds/README.md#2-earn-low-original-base-and-marked-lifts).

## 1. Two true right primitives in rank three

Use the actual base \(Q_0\) of the fifth fit and original ordinary-weight partner \(B_0\). At \(r=3\) the old bounds are \(\deg Q_0\le3,\ \deg B_0\le1\). The true row
\[
 \mathbf V=Y\mathbf b\odot Q_0(\mathbf y)-\mathbf d\odot Y B_0(\mathbf y)
\]
is supported on \(J\), with nonzero entries exactly at the original true contrast sites. The unmarked and once-marked reverse scalar source polynomials \(YQ_0\) and \(Y^2Q_0\) have degrees at most four and five. Their actual primitive discrepancies therefore both belong to \(L_5\). The seed terms advance into \(L_5\) as well, because their multipliers \(YB_0\) and \(Y^2B_0\) have degrees at most two and three. These assertions use the [paid monomial reverse primitives](../erk-native-paid-primitive-and-physical-reverse-port/RKPaidReversePrimitiveFlag.lean), and do not assume a zero extra direction in \(L_6\). As \(L_5=D_5\), these discrepancies vanish at every actual \(J\)-site. At the physically latest true contrast \(a\), strictness stops **both** \(N\mathbf V\) and \(N(Y\mathbf V)\). Division by that site's nonzero ordinary weight earns
\[
                       I_{0,a}(YQ_0)=I_{0,a}(Y^2Q_0)=0 .
 \tag{1}
\]

The [fixed-grid endpoint argument](../erk16-width25-eighth-nine-rank-seven-fourteen-fixed-grid-ends/README.md) gives the eight numerical labels \(\Xi\) consisting of 1 and the seven internal beta Jacobi roots, and states that the true contrast set \(S\subseteq\Xi\) has size \(v\) with \(5\le v\le10-h\); the factor from \(\Xi\setminus S\) divides \(Q_0\). It also ensures the latest contrast is internal, since any contrast at 1 is only the literal origin. At \(v=5\) the free factor is constant, excluded by the earlier one-right check. At \(v=6\) it is affine, and the two equations (1) are independent in all 147 exact grid choices of the missing pair and actual internal \(a\), as verified below. This closes deficit two, since there \(h=4\), and leaves only \(v=7\) in deficit one, where \(h=3\).

## 2. Two left masks when the blind quotient has dimension one

For \(v=7\) there is one missing label \(m\in\Xi\), so \(Q_0=(Y-m)Q\) with \(\deg Q\le2\). At the actual latest contrast \(a\), equations (1) give a two-by-three matrix on the coefficients of \(Q\). Its first two columns have nonzero determinant in all 49 exact grid choices, so the remaining line has its exact cofactor generator with nonzero quadratic coefficient.

The invariant space \(U\) has codimension one in \(\mathcal H\), and \(Y\) preserves \(\mathcal H\) because \(y_i b_i=0\) at all its physical support sites. It acts by some scalar \(\eta\) on \(\mathcal H/U\). Therefore the compensated blind vector with values \(M(y_i)Q_0(y_i)\) on \(G\) belongs to \(U\) for every multiplier \(M\) divisible by \(Y-\eta\). To see this, first compensate the values of \((M/(Y-\eta))Q_0\) at the literal terminal using its nonzero ordinary weight. Applying \(Y-\eta\) gives the desired values in \(U\), up to the uniquely determined terminal compensation. Advancing a difference at the terminal makes no change, since \(A\mathbf e_t=0\).

We need the actual grade budget for a multiplier of degree **three**, not merely a scalar polynomial of that degree. If a \(Q_0\)-lift \(\mathbf w_0\) is in \(F_3\), use \(M(Y)\mathbf w_0\) in \(F_6\). Otherwise the rank-three low-lift theorem supplies \(\mathbf w_0,\mathbf w_1\in F_4\) matching \(Q_0,YQ_0\) on the physical seed sites. Their difference \(\mathbf w_1-Y\mathbf w_0\) is in \(F_5\) with zero seed read and therefore is in \(U\). In this case replace the term \(\operatorname{lc}_3(M)Y^3\mathbf w_0\) by \(\operatorname{lc}_3(M)Y^2\mathbf w_1\), where \(\operatorname{lc}_3(M)\) means its coefficient of \(Y^3\), including zero. The resulting vector \(\mathbf w_M\) lies in \(F_6\), has actual seed read \(M Q_0\), and differs from \(M(Y)\mathbf w_0\) by an element of \(U\) since \(Y U\subseteq U\). On \(G\) its compensated values lie in \(U\) as well, by applying \(M(Y)\) to the compensated blind values of \(\mathbf w_0\). Thus, after subtracting \(\mathbf w_M\) and the appropriate member of \(U\), the scalar input \(M(Y)Q_0(\mathbf y)\) can be cleared on all physical seed and blind sites simultaneously.

The advance \(A\mathbf w_M\) lies in \(F_7\) and has zero read at every \(J\)-site. The advance of the blind compensator is in \(F_6\) and also has zero read there. The genuine forward scalar primitive discrepancy for \(MQ_0\) belongs to \(F_7\) because \(\deg(MQ_0)\le6\), with the reflected-variable integral running from the receiver to 1. Consequently at every actual \(J\)-receiver
\[
 I_{y_i,1}(MQ_0)=
  \sum_{\substack{j<i\\j\in J}} A_{ij}M(y_j)Q_0(y_j)
   \qquad (\deg M\le3,\;Y-\eta\mid M).
 \tag{2}
\]
No unaccounted origin is used: the fixed-grid census places any offseed literal origin in \(J\).

Let \(u\) be the first physical internal true contrast. If \(m=1\), then the origin is not a contrast and (2) stops there for \(M=Y-\eta,\ Y(Y-\eta)\). If \(m\ne1\), then the only earlier possible true contrast is the literal origin, and \(M=(Y-1)(Y-\eta),\ Y(Y-1)(Y-\eta)\) stop at \(u\). In both cases put
\[
 D_j=I_{u,1}(\omega(Y)Y^j Q_0),\qquad
 \omega(Y)=
 \begin{cases}
 1,&m=1,\\
 Y-1,&m\ne1 .
 \end{cases}
\]
The two actual left equations are \(D_1=\eta D_0\) and \(D_2=\eta D_1\). They imply \(D_0D_2-D_1^2=0\) without dividing by any moment.

## 3. Exact fixed-node check

The replay computes the rational beta grid by Rodrigues, verifies all seven exact defining orthogonality equations and its coefficientwise 103 reduction, including seven simple internal nodes avoiding 0 and 1 in the splitting field. It checks the two-right determinant on every missing pair and available internal \(a\), and the nonzero first two-column minor for a missing singleton. It then computes the cofactor \(Q_0\) for all singleton choices and tests \(D_0D_2-D_1^2\) for each possible distinct internal first \(u\). All **147** affine determinants, **49** cofactor normalizations and **252** masked determinants are nonzero. All exact primitives have 103-unit denominators. Grid roots in characteristic zero are integral at any place over 103 and retain all distinctness and the endpoint separations. A zero determinant on a geometric characteristic-zero choice would therefore reduce to a zero determinant on the checked grid. The coefficient scale is immaterial, and the unknown \(\eta\) was eliminated before reduction. No original tableau is specialized.

This contradicts (2), excludes the last rank-three deficit-one possibility, and completes the stated rank-three branch. The proof is written with an exact finite check, not yet Lean-native.
