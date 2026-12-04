# The original reflected cubic defect is clock-local even with actual denominator roots

**Exclusion and locality.** In the actual real ordinary 20-stage order-14 rank \((e_6,e_7,e_{11})=(13,14,20)\), take the non-\(C(2)\) three-mask case with \(f_4=4\), a genuine moving head \(w\) cleared on the three masks, and nonzero ordinary moving coupling. Write the exterior grade-seven scalar relation \(L_7(c)=wS(c)\), \(\deg S\le3\), as in the [no-pole exclusion](../dirk14-width-twenty-unmarked-three-masks-no-pole-rank-exclusion/README.md). Even with genuine live exterior roots of \(S\), we have
\[
                    M_3\cap\{d_s=0\}\subset U_r,\qquad D_3\in U_r .
\]
Consequently \(k=\dim U_r=0\) is impossible and the first reflected weighted proper row needs a strictly earlier physical exterior partner at its own clock. At \(k=1\), this packet also excludes the subclasses with all poles good, or with a constant pole and at most one bad pole, where good and bad are defined precisely below. We do not claim a general exclusion of \(k=1\) with actual poles, nor a new unrestricted floor.

## 1. The cancelled roots are actual local profiles, not ignored rows

The original terminal row has nonzero weight by the narrower-width exclusion and clock 1 by \(D_1=D_2=0\). It is exterior and the scalar relation there is \(1=w_s S(1)\), so \(S\) is not the zero polynomial and \(S(1)\ne0\). We treat the actual live-root case, the no-pole case being already paid. The true exterior trace of \(E_6\) has rank ten (the kernel comprises exactly the three freely available mask indicator values). Thus the map from \(\mathcal P_6\oplus\mathcal P_2\) sending \((H,Q)\) to \(H(c)+wQ(c)\) on the exterior is injective. Let \(G=\gcd(S,L_7)\) be monic of degree \(\delta\), and use \(S_*=S/G,\ P_*=L_7/G\). All roots of \(G\) are simple and are roots of the fixed Legendre polynomial. If an exterior numerical clock has \(S=0\), its actual profile relation forces \(L_7=0\), so it is a root of \(G\).

For \(R\in\mathcal P_{\delta-1}\) the pair \((P_*R,-S_*R)\) is within the above true trace budget. Its exterior vector is zero except at the cancelled roots. Isolating each such root by polynomial interpolation shows that every root \(\rho\) of \(G\) is an actual exterior clock, and the actual local profile
\[
                           \epsilon_i=P_*(\rho)-S_*(\rho)w_i
                                      \quad(c_i=\rho)
\]
is not identically zero there. Otherwise we would obtain a nonzero kernel element of the ten-dimensional trace. Subtracting the actual mask indicators realizes this local vector in \(E_6\), wholly supported on physical exterior rows of clock \(\rho\). Its ordinary weighted mass \(m_\rho=\sum_{\rho}b_i\epsilon_i\) is nonzero: if it were zero, the true pairings against \(b\mathcal P_6\) give a zero scalar profile by positivity of the scalar Gram. The localized vector would then supply a fourth invariant pure line, independent of the three masks. Also \(\sum_\rho b_i\epsilon_i w_i=0\) by the genuine grade-thirteen pairing of this vector with \(bw\).

Call a pole *constant* if its exterior \(w\) values are all equal, and *varying* otherwise. At a constant pole \(w=0\) on that group by the preceding two weighted identities. At any pole call a fibre **good** if it consists of exactly two exterior rows, their \(w\) values are different, and either \(S_*(\rho)=0\) or neither of their \(w\) values equals \(P_*(\rho)/S_*(\rho)\). Call the remaining poles **bad**.

The actual local invariant signed subspace on each exterior group is precisely the annihilator of \(1,w\) on that group: local \(E_7\) values are in that span and both are present. Mask groups are separate because the actual mask indicators are in \(E_7\). Consequently every bad pole either uses at least one genuine invariant signed dimension on its own fibre, or yields a literal weighted clean axis in \(E_6\). Indeed a constant singleton has \(w=0\) and nonzero \(b\) by \(m_\rho\ne0\). A varying two-row bad pole is a simple \(S_*\ne0\) pole at which one value agrees with \(P_*/S_*\); the other row alone supports \(\epsilon\), hence is a true \(E_6\) axis with nonzero \(b\). At most one weighted clean axis at distinct clocks can occur, by the [actual Gaussian cardinal/ordered-primitive argument](../dirk14-width-twenty-terminal-one-unmarked-e12-full/README.md). Thus if \(b_{\rm bad}\) denotes the number of bad pole clocks, then \(b_{\rm bad}\le k+1\). If equality holds, all \(k\) invariant dimensions are used on these bad pole fibres; in particular the exterior terminal clock is a singleton.

## 2. The correct barycentric coefficient at a multiple pole

Let \(s_p\) be the number of varying poles. Counting the genuine local profiles of \(E_7\) gives \(17-k-s_p\) distinct exterior numerical clocks: three mask classes contribute three local ranks, and the varying poles contribute one extra each beyond the exterior constant. Excluding the constant poles (whose \(\eta\) projection is zero) leaves \(n=17-k-\delta\) effective clock labels, including all varying poles. Take the head \(\eta\) orthogonal to \(U_r\), so it is zero on the three masks as before.

For an effective clock \(\xi\) with \(S_*(\xi)\ne0\), set \(\theta_\xi=\sum_\xi\eta_i/S_*(\xi)\). At a varying pole where \(S_*(\rho)=0\), set instead \(\theta_\rho=\sum_\rho \eta_i w_i/P_*(\rho)\). The denominators are nonzero by definition and coprimality. Indeed \(\eta\) kills the actual local profile \(\epsilon\), so its group weights reproduce the ordinary numerator \(S_*H+P_*Q\) in each case:
\[
       \sum_\xi \eta_i\,[H(c_i)+w_iQ(c_i)]
                        =\theta_\xi[S_*H+P_*Q](\xi).
\]
For constant poles \(\eta\) vanishes, because it kills the nonzero constant \(\epsilon\) there and is orthogonal to the local sum-zero space.

As \((H,Q)\in\mathcal P_6\oplus\mathcal P_2\) vary, their polynomial numerators span exactly \(\mathcal P_{9-\delta}\). Indeed the intersection \(S_*\mathcal P_6\cap P_*\mathcal P_2\) consists of \(S_*P_*R\) for \(\deg R\le \delta-1\), by coprimality and the degrees \(7-\delta,\le3-\delta\). Its dimension is \(\delta\), giving the claimed dimension inside the numerator degree cap. Pairing these with the actual \(\eta\mathcal P_{6-k}\subset M_7\) gives moments of \(\theta\) through degree \(15-k-\delta=n-2\). If all \(\theta\) were zero, \(\eta\) would kill \(1,w\) at every clock and lie in its orthogonal invariant core, contradiction. Hence \(\theta\) is a nonzero barycentric vector on these effective labels, and every \(\theta_\xi\) is nonzero. This construction does not substitute an infinite head at a multiple denominator root.

## 3. The genuine square puts the cubic discrepancy inside the actual local core

Write \(d\in M_3\) as \(u+\eta Q(c)\), where \(u\in U_r,\ \deg Q\le2-k\). Use the three true operations \(w^{\odot2}c^{\odot m}\in E_{10}\), \(m=0,1,2\), to which \(d\) pairs to zero. Masks and constant poles contribute zero. On the effective clock labels interpolate the polynomial \(Z\) of degree at most \(n-1\) from the actual samples
\[
                        Z(\xi)=\frac{\sum_\xi d_i w_i^2}{\theta_\xi}.
\]
Then the three barycentric leading-moment conditions force \(\deg Z\le n-4=13-k-\delta\). At off-pole clocks, \(S_*(\xi)Z(\xi)=P_*(\xi)^2Q(\xi)\) because \(w=P_*/S_*\) is constant on the group. Both sides have degree at most \(16-k-2\delta\), and there are \(17-k-\delta-s_p\) off-pole clocks. Since \(s_p\le\delta\), this forces the polynomial identity \(S_*Z=P_*^2Q\) globally. Hence \(Q=S_*Q_1,\ Z=P_*^2Q_1\), with \(\deg Q_1\le\delta-1-k\).

At a good multiple pole \(S_*(\rho)=0\), the local core is zero and \(Q(\rho)=0\). Thus \(d\) has zero entries on the pole, forcing \(Z(\rho)=0\) and \(Q_1(\rho)=0\). At a good simple pole the two shifted values \(\alpha_i=w_i-P_*(\rho)/S_*(\rho)\) are both nonzero. The local core again vanishes, the pooled signed mass \(m_\eta=\sum_\rho\eta_i\) is nonzero, and \(\sum_\rho\eta_i\alpha_i=0\). The actual square differs from the formal rational one by
\[
                         Q(\rho)\sum_\rho\eta_i\alpha_i^2
                              =-Q(\rho)m_\eta\alpha_1\alpha_2 .
\]
The polynomial identity just obtained makes this zero, forcing \(Q_1(\rho)=0\) here too.

Now if \(b_{\rm bad}\le k\), the number of good roots \(\delta-b_{\rm bad}\) already exceeds \(\deg Q_1\). Otherwise \(b_{\rm bad}=k+1\), so the exterior terminal group is a singleton. Its physical weight is nonzero by the width-nineteen exclusion and its clock is 1 by the actual original \(D_1=D_2=0\); it is not a pole since \(L_7(1)=1\). The exterior barycentric coefficient proves \(\eta_s\ne0\). If \(d_s=0\), we therefore obtain \(Q_1(1)=0\), providing the remaining distinct root. Thus \(Q=0\) for every \(d\in M_3\) with \(d_s=0\).

The actual reflected \(D_3\) is zero at the physical terminal row, whose reflected clock and diagonal are both zero. Therefore \(D_3\in U_r\). The identical first reflected weighted proper diagonal argument from the no-pole packet makes \(D_3\) nonzero there. Its local group sum is zero, so it requires a preceding physical exterior partner at the same clock; no earlier reversed entry is available. This excludes \(k=0\) for all pole geometries.

## 4. Extra \(k=1\) exclusions when the next moving space is only a line

For \(d\in M_4\) the same square comparison using \(m=0,1\) gives
\[
        S_*Z-P_*^2Q=V_{\rm off}\,W,\qquad \deg W\le s_p-\delta,\qquad
        \deg Q\le3-k ,
\]
where \(V_{\rm off}\) is the product of the distinct off-pole clock factors. In the kernel \(W=0\), \(Q=S_*Q_1\), \(\deg Q_1\le\delta-k\), and all good roots are still roots of \(Q_1\) by the same local comparison. These exact conditions also hold for the actual moving numerator \(T\ne0\) of \(bw\), by its true pure cube moments with and without one scalar clock.

If every pole is good, then \(s_p=\delta\) and \(W\) is constant. For \(k=1\) its kernel is zero, because there are \(\delta\) good roots and degree at most \(\delta-1\). Thus the allowed moving space is at most a line, spanned by \(T\). If there is a constant pole and at most one bad pole, \(W=0\) already. For \(k=1\) the \(\delta-1\) good roots and the same degree cap again leave at most a line, spanned by \(T\). In either case the same terminal argument as in the no-pole packet excludes \(k=1\): the first proper reflected duplicate uses the full invariant dimension, leaving a singleton terminal with \(b_s w_s\ne0\); \(ND_3\in M_4\) has zero terminal entry, hence must lie in the span of \(D_3\). This gives the forbidden causal quotient preserving both second and third reflected primitive identities.

## Replay

The two exact modes verify the effective rank and numerator degree counts, including multiple roots, and both local quadratic formulas. The actual Gaussian cardinal profile, invariant axes and reflected quotient are used only under their stated hypotheses. This is a scoped necessary structure result, not a resolution of all live-pole cells.
