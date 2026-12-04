# A physical fourteen-row DIRK inlet with complete seventh through tenth measured profiles

There is a real, lower triangular 14-row array with **seven distinct measured abscissae**. Every one of the 85 original stage profiles through size seven is pure there. All 115 size-eight profiles (48 nonzero defects), all 286 size-nine profiles (163 nonzero defects), and all 719 size-ten profiles have their respective required Jacobi shapes on these same sites. On all 14 rows the scalar polynomials through degree ten and the three genuine low defect directions give a nonsingular decoder. **This is not an order-fourteen method:** the last six stages and output weights are not claimed. It is an actual numerical-analysis construction with a reproducible exact-polynomial and outward-arithmetic existence proof, not a Lean theorem.

The [freely scaled six-clock geometry](../dirk14-degree-nine-five-proper-affine-moment-geometry/README.md) fixes six nonzero physical measured clocks \(s,z_1,\ldots,z_5\). The origin is also measured. Use the normalized variable \(t=x/s\), so the old two measured clocks are \(0,1\) and the new ones \(y_i=z_i/s\). Write \(I\) for the integral from zero. All coefficient equations below use normalized coordinates; multiply all entries of the constructed array by \(s\) for the physical tableau. For \(j,h\) from the geometry, put \(\psi(t)=j(st)/j(s)\) and \(V_9=\operatorname{span}\{h(st),\psi(t),t\psi(t)\}\).

## 1. Precisely which three eighth-order inputs have to be attached?

Use the [five-stage repeated-Lobatto, three-pilot construction](../dirk14-degree-ten-five-stage-three-pilot-eighth-trace-inlet/README.md) with the *same* first six rows but free signed amplitudes rather than its particular \(k=1/10\). Its original seed abscissae are \(0,u,1-u,u,1\) with \(u=(5-\sqrt5)/10\). Its genuine order-six output is the sixth physical row, at 1. Define \(B(t)=t(t-1)\), the mean \(\beta(p)=\int_0^1p\), and the divided-difference mean \(H_r(p)=\int_0^1(p(t)-p(r))/(t-r)\,dt\).

The two independent pilots have actual scalar functionals \(F_i(p)=\alpha_i p(r_i)-H_{r_i}(p)\), \(i=1,2\). The abscissae \(r_i\) are both real roots of
\[
 (15120k-49)r^2+(-15120ku-7560k+98u)r-162000k^2+7560ku-49u^2=0 .
\]
As in the cited seed proof, these are obtained by requiring exact scalar integration modulo the three old selectors and aligning the seventh defects. The replay recomputes the **polynomial resultant**, obtains each \(\alpha_i\) from a nonzero linear combination of the two scalar quadratics, and constructs each literal stage row. It also proves the direct formula it later uses for \(F_i(B)\) as a rational-function identity. The third pilot uses \(\Theta=\beta+(u-r_2)F_2\) at a further abscissa \(z\), with \(F_3(p)=\alpha_3p(z)-\Theta((p-p(z))/(t-z))\) on degrees at most six. Its actual differential and clock identities on all nine physical columns are as in the cited construction. The primitive moments, the aligned seventh defects, and the nonsingular scalar decoder all have the same proofs for the new parameter values: their requisite denominators and independent minors are checked again here. Thus the first nine rows really have \(\dim F_6=3,\dim F_7=5\), not merely a numerically guessed rank. Here \(F_n\) denotes the span of the deviations from the exact scalar stage profiles through size \(n\), not any of the numbered pilot functionals.

On \(B\mathbb R[t]_{\le4}\), write
\[
 U=(u-r_1)F_1-(u-r_2)F_2,\qquad
 W=\mu\,\mathrm{ev}_z-(u-z)H_z-(u-r_1)F_1 .
\]
The relevant three-dimensional input space is the joint kernel of \(U,W\) in this five-dimensional anchored space. To see the link with the *actual* pilot row, \(F_i(tp)=r_iF_i(p)-\beta(p)\) for the degrees in use. Hence modulo \(U\),
\[
 (r_2-z)F_3(p)
 =\big((r_2-z)\alpha_3+(u-r_2)\alpha_2\big)p(z)
    -(u-z)H_z(p)-(u-r_1)F_1(p).
\]
We set \(\alpha_3\) so the coefficient of \(p(z)\) is \(\mu\). Nonzero pivots give a genuine finite physical ninth row.

In detail, let \(D\) be the old nine-row degree-five decoder with kernel \(F_6\); it agrees with all six old selectors. Choose \(f\in C F_6\), normalized by \(\beta f=1\), with the three pilot reads zero. Put \(p_1=D(f)\). With \(\mathbf h=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3\), take \(p_2=D(\mathbf h^{\odot2}-(\beta\mathbf h^{\odot2})f)\), and \(p_3=t^6-D(\mathbf c^{\odot6})-\beta(t^6-D(\mathbf c^{\odot6}))p_1\). These polynomials vanish at both old anchors. Their first two pilot reads have the aligned ratio, and the third is zero by the seed construction, so all belong to the preceding joint kernel. They are independent: \(\beta(p_1)=1\), \(\beta(p_2)=0\) and \(F_1(p_2)\ne0\), and \(p_3\) is monic of degree six. They therefore span it. By the two genuine \(F_7/F_6\) generators and the monic degree-six input, exactly what is needed at the next stage grade is
\[
 I p(y_i)-\sum_{j\le i}T_{ij}p(y_j)=\psi(y_i)\beta(p)
     \qquad(p\in\ker U\cap\ker W).
\]
This equation says more than scalar exactness for one selected tree.

## 2. Two isolated real roots attach this whole kernel

Let \(Z_i(p)=p(y_i)\) and \(E_i(p)=I p(y_i)-\psi(y_i)\beta(p)\). The four rows \(Z_1,Z_2,E_1,E_2\) are independent on the anchored space, leaving one kernel polynomial \(K\), normalized by a fixed nonzero minor. Impose \(U(K)=0\) as one equation in the single real parameter \(k\). Opposite signs at \(0.00603,0.00606\) give a real root; the two pilot poles are distinct and genuine there. This puts \(U\) in the span of the four rows.

The additional task is to put \(W\) in the three-dimensional span of \(Z_1,E_1,U\). Take a basis \(B q_0,B q_1\) of its kernel (from a fixed nonsingular minor). Write \(m_j=\beta(Bt^j)\) and \(q=\sum q_m t^m\). Since \(F_z(tp)=zF_z(p)-\beta(p)\), in the basis \(Bt^m\) the entries of \(W\) have the form
\[
 W_m=\nu z^m-(u-z)\sum_{j=0}^{m-1} m_j z^{m-1-j}
                       -(u-r_1)F_1(Bt^m),
 \quad \nu=\mu B(z)-(u-z)H_z(B).
\]
Writing \(W(Bq)=\nu q(z)-d_q(z)\) defines the explicit polynomial \(d_q\) by the last display. Eliminate \(\nu\) between the two equations to get
\[
                 d_{q_0}(z)q_1(z)-d_{q_1}(z)q_0(z)=0 .
\]
Opposite signs at \(0.453,0.456\) give a real root. The selected \(q_0(z),B(z)\), all stage denominators, and both actual inter-pilot taps in row nine are nonzero. We use \(\nu=d_{q_0}(z)/q_0(z)\), then recover \(\mu,\alpha_3\). The first isolation uses 165 bisections, the second 123; both retain opposite signs with the full outward enclosures for all upstream algebraic parameters. Neither conclusion comes from regarding a small residual as zero.

The first row is now \(E_1\) modulo \(U,W\), expressed as \(T_{11}Z_1\); independence uses a nonzero three-row minor. Its coefficient along \(W\) before quotienting is nonzero. The four rows \(Z_1,Z_2,U,W\) have rank four and span the same space as \(Z_1,Z_2,E_1,E_2\). Expressing \(E_2\) in the former basis gives \(T_{21},T_{22}\) after quotienting. These three taps therefore give the exact eighth equations at \(y_1,y_2\). The geometry extends the taps to all subsequent rows *for every anchored degree-seven polynomial*, with discrepancy in \(V_9\). The functions in the eighth equations already agree at 1 and the first two new sites; these three evaluations are injective on \(V_9\). Hence the required eighth equations hold at all seven sites.

## 3. Recover all actual stage profiles, including size ten

Append the five physical rows with these triangular taps by their unique old actions: integrate all \(P_5\) inputs and kill \(F_6\), correcting for the already selected new taps. This defines their action on every old physical vector because the nine-row decoder is invertible. The true profiles through size seven are therefore pure by recursion on the tree. At size eight the only possible defects are in unary extensions, and the three attained conditions above show they are multiples of \(\psi\).

For size nine, a unary child of size eight has on the measured rows an exact polynomial part of degree seven and an eighth defect equal to a multiple of \(\psi\). After subtracting both from the full old vector the remaining vector \(f\) is zero at all measured rows. Put \(d=D(f_{\rm old})\); it vanishes at \(0,1\). On the measured rows \(Af=Id-Td\) (including \(Af(1)=\beta(d)\) at the old measured endpoint). On any scalar polynomial \(q\), the difference \(q-D(q(\mathbf c_{\rm old}))\) is anchored and the corresponding primitive error is minus the same anchored functional. The seven-degree geometry therefore gives all the required unary errors in \(V_9\): \(I\psi\in V_9\) by its Jacobi moments. At a branching root the only nonpure possibility is a size-seven child with a leaf, giving \(t\psi(t)\in V_9\).

There is one additional scalar possibility at size ten: an anchored polynomial of degree eight. On the measured sites its primitive discrepancy belongs to the degree-nine space
\[
 V_{10}=\{q:q(0)=0,\ \int_0^1 (1-x)^i q(x)\,dx=0
                      \text{ for }1\le i\le4\}
\]
in **physical** coordinates, with \(\deg q\le9\). For a proof let \(Y=1-x\), \(P=x\prod_{i=0}^4(x-z_i)\), \(z_0=s\). The six defining moments of the geometric solution say
\[
       \int_0^1 P(x)[(a+bY)Q'(Y)-Q(Y)]\,dx=0
       \quad(Q=Y^2,\ldots,Y^7).
\]
For \(m=0,1,2\), choose \(R_m\) of degree at most \(m\) solving \(R_m-(a+bY)R_m'=Y^m\); its triangular diagonal divisors \(1-\ell b\) are nonzero. Substitute \(Q=Y^nR_m\) for \(2\le n\le7-m\). Fubini shows that \(I(Y^mP)-(a+bY)R_m P\) is orthogonal to \(Y^1,\ldots,Y^{6-m}\). It agrees with \(I(Y^mP)\) on all the measured nodes because \(P\) or \(a+bY\) vanishes there. To add the new degree-eight direction use \(x(x-z_5)P\): it vanishes at all seven sites (so all its \(T\) evaluations vanish), and its primitive is covered by the three cases \(m=0,1,2\). The degree-at-most-seven discrepancies are already in \(V_9\subset V_{10}\). This proves the anchored degree-eight assertion. For a unary extension, the size-nine child's scalar and defect parts are polynomials of degree at most eight on the measured rows; integration maps \(V_9\) into \(V_{10}\) by Fubini. For a branching root the new error is either a scalar multiple of \(x^2 j\) or \(x\) times a ninth error, all in \(V_{10}\) by the Jacobi moments. No product of two nonzero stage errors occurs this early.

The replay independently enumerates all \(85+115+286+719\) original, non-isomorphic rooted trees, checks the appropriate pure or Jacobi comparisons at every measured site, and checks the original fourteen-row \(P_{10}+F_6\) minor. On the original nine-row prefix the defects through size eight after subtracting their scalar eighth traces span the full seven-dimensional space zero at the two old anchors. Interpret the reported enclosures as numerical cross-checks of the specified algebraic identities, not substitutes for the two isolations or profile arguments.

## Replay

Run python replay.py under python-flint and SymPy; compare stdout to expected.txt. Keep the pinned geometric packet alongside this one, or set RK_RESEARCH_DIR to the research directory containing it. The code checks its manifest and contents. No new terminal stages or global stage-count bound are claimed.
