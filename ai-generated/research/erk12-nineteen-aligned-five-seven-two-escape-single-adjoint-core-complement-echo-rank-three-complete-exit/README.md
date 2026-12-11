# No rank-three middle block in the complementary forward echo

**Theorem.** Retain the real width-nineteen aligned full-spread \((f_5,f_6)=(5,7)\) single-clock two-escape core with \(\alpha=0,\ \delta=1,\ \beta=0\). If physical7 is the genuine clean echo of raw physical6, its once-advanced middle pairing cannot have rank three. Combined with the shifted-pair exclusion, any surviving echo has rank four and the two extremal pairs \((8,9),(11,12)\). The unrestricted real ERK12 interval remains **19–20**. Exact original-tableau proof, not native Lean.

## 1. Common actual supports

Use the [complementary inlet](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-inlet-late-pair-exit/README.md), [echo middle rigidity](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-echo-raw-middle-rigidity/README.md), and [shifted-pair proof](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-echo-shifted-pair-exit/README.md). The actual middle block \(D=A_{8:12,8:12}\) is strict, and its rank equals that of the paid once-advanced pairing. Use \(s(X)=(1-X)^2(X-\xi)^2\) for the scalar model of the reverse grade-four seed, \(f(X)=X(X-t)(X-p)(X-r)\) for the forward grade-four seed, \(p=2t,\ r=tz\). The actual forward seed on the middle is exactly \(f(c)\); the reverse seed is zero on the two raw cubic sites. The left annihilator of the actual prefix-zero grade-five columns has nonzero last read; the right annihilator of the actual suffix-zero grade-five rows has nonzero first read. Therefore a scalar left or right null of the paid advance belongs also to the appropriate actual kernel of \(D\): the advance that annihilates the opposite space has zero last or first read, respectively. The actual models and their middle restrictions are injective.

Write \(J_5^*(X)=X(D_5(X)-D_5(\xi))/(X-\xi)\). The actual forward prefix-zero grade-five representative with this scalar model has zero read at every middle clean site. In fact its fifth correction is forced by clean5, and the same quotient governs all other middle clean reads off the host. The exact nonzero integral
\[
       \int_0^1 s(X)J[J_5^*](X)\,dX
       =\frac{1320\xi^4-2970\xi^3+2285\xi^2-681\xi+60}{12600}
\]
holds at the fixed host; the numerator is coprime to \(D_5\). By original strict support this integral is the pairing of the actual reverse seed advance with the above prefix-zero representative, restricted to the middle. On all raw sites that true grade-five suffix-zero row has its common fifth coefficient times the individual nonzero \(R=gA^2\)-read. Hence that coefficient is nonzero, and the reverse seed advance is nonzero on **every** raw cubic site, including each middle raw site.

In particular, if the last middle raw is physical11, its only possible contributing later seed read is at 12, so \(A_{12,11}\ne0\), \(s_{\mathrm{act},12}\ne0\), and the exact reverse commutator forces \(c_{11}=c_{12}\). If \(c_{11}\ne c_{12}\) but \(A_{12,11}\ne0\), the reverse seed instead has zero read at 12. In an initial-pair echo the second raw must then be 10, and the nonzero advance at 10 makes \(A_{11,10}s_{\mathrm{act},11}\ne0\). The reverse commutator forces \(c_{10}=c_{11}\). This is contradicted by the shifted-pair certificate: once physical \((8,9),(10,11)\) are paired and the seed at 12 is zero, its two-atom proof and the grade-six gate do not use the rank-four hypothesis. Consequently with an initial pair and **no final pair**, \(A_{12,11}=0\).

We will also use a one-atom obstruction whenever a true left null row has zero fifth coefficient and is supported on at most one middle clean site. Its only additional support is literal1,5,7. Put \(P_3=X(X-p)(X-r)\) and \(M=z^3(3z^2-15z+20)/16\ne0\). In anchored bases \((1-X)^i,X^j\), \(1\le i,j\le5\), the once-advanced matrix is \(B_J(i,j)=i!j!/(i+j+2)!\), so the left null coefficient row is a nonzero multiple of \((r^j-Mp^j)_{j=1}^5 B_J^{-1}\). In that normalization its polynomial moments are \(\mu_j=j(r^{j-1}-Mp^{j-1})\) for \(2\le j\le6\). The three moments \(m_j\) of its actual measure multiplied by \(P_3\), \(j=1,2,3\), therefore satisfy
\[
       m_j=(r-p)(r^{j+1}+Mp^{j+1}),\qquad
       m_1m_3-m_2^2=M(r-p)^4r^2p^2\ne0 .
\]
All three are paid through degree six on the row's grade five. The displayed determinant would be zero for at most one atom, a contradiction.

## 2. Rank three with an initial pair

Assume \(c_8=c_9=\lambda\). Then physical8 is raw and physical9 clean. We must have \(A_{9,8}\ne0\): otherwise the first two rows of \(D\) vanish, and its rank-three left kernel is supported on those first two coordinates. Its zero at the other raw makes the fifth coefficient zero, giving the one-atom contradiction above.

If the final two clocks differ, §1 makes \(A_{12,11}=0\). Then \(D^2\) has only its first two source columns, and \(\ker D\) is supported on the final two axes. Indeed columns 4 and 5 of the middle block vanish, and column 3 maps into their span; rank three makes its first three columns independent.

If both extremal pairs occur, \(A_{12,11}\ne0\) as already proved. Rank three forces \(A_{10,9}A_{11,10}=0\). If \(A_{10,9}=0\), the forward commutator at 10, the nonzero forward first-pair seed \(f(c_8)\), and the distinct singleton clock force \(A_{10,8}=0\) as well. Rows 8 and 10 of \(D\) are then zero. Its left kernel is supported there and vanishes at raw11, so the same one-atom contradiction follows on clean10. If \(A_{11,10}=0\), the reverse commutator at 10 with nonzero \(s_{\mathrm{act},12}\) gives \(A_{12,10}=0\). Thus column 3 vanishes. Columns 1,2,4 are independent by rank three, \(D^2\) has only its first two source columns, and \(\ker D\) vanishes at both first-pair coordinates. This also proves both properties in the remaining subcase with both extrema.

In the resulting shapes write \(y=\lambda/t\). Strict support and the paid grade-eleven three-factor pairing give
\[
                t y\int_0^1sJ^2f=\int_0^1sJ^2(Xf).           \tag{1}
\]
It is obtained from \(D^2(C-\lambda I)f=0\); neither integral has been divided out. The echo gate \(E(t,z)=0\) and the paired clean grade-six cubic \(G_0(t,z,y)=0\) are those of the shifted-pair proof, §2; their derivation uses only the initial pair, actually clean9, and the first seven reads.

A right null of the once-advanced pairing has scalar coefficients \(r_0-\rho r_1\), where \(q=1-\xi\), \(\rho\ne0\) is the actual reverse derivative parameter, and
\[
 r_0=B_J^{-1}(1,2q,3q^2,4q^3,5q^4)^{\mathsf T},\qquad
 r_1=B_J^{-1}(1,0,0,0,0)^{\mathsf T}.
\]
It belongs to the forward repeat hyperplane. Let \(\ell_f\) be its true defining row, a nonzero scalar multiple of \((r^j-Mp^j)_{j=1}^5\), with polynomial normalization
\[
      \ell_{f,j}=t^{j-1}\frac{16z^j-2^jz^3(3z^2-15z+20)}{z(z-2)}.
\]
Its actual null is in \(\ker D\), so has zero paired clean9 read. For its scalar model \(\phi\) this reads \(\phi(ty)J_5^*(2t)-\phi(2t)J_5^*(ty)=0\), since at the prefix clean5 its fifth coefficient was calibrated by the same quotient. Eliminate \(\rho\) without division by forming the polynomial \(\Phi\) with coefficient vector \(r_1(\ell_f r_0)-r_0(\ell_f r_1)\). The same clean9 equality for \(\Phi\) is necessary even if this vector is zero. Its primitive numerator is exactly divisible by \(t^3y(y-2)\), whose factors are nonzero at the actual pair. Write \(K_0\) for the quotient.

Let \(L\) be the primitive numerator of (1) after moving both sides together. The exact integer projections
\[
       \operatorname{Res}_z(E,\operatorname{Res}_y(G_0,L)),\qquad
       \operatorname{Res}_z(E,\operatorname{Res}_y(K_0,L))
\]
have formal \(t\)-degrees 68 and 66. This necessity covers loss of any realized leading coefficient or vanishing of both causal integrals. The two coefficient fields are the rational center \(\xi=1/2\) and the field of any root of \(66X^4-132X^3+84X^2-18X+1\); the latter is irreducible modulo 19 by the exact Rabin check. At the simple places modulo 491 with respective host residues 246 and 45 the two integer projections retain full degrees and are coprime. Their characteristic-zero resultant is therefore nonzero in both fields, contradicting every actual \(t\). No assumed integrality of \(t,z,y\) is needed for this step.

## 3. Rank three without an initial pair

The [echo no-pair argument](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-echo-no-pair-exit/README.md), §§2–3, actually rules out **both extremal pairs absent**, irrespective of interior clock repeats. Unequal extremal clocks make both first advances zero on the respective first two oriented sites by the true commutators. The forward twice-advanced seed is then zero on the first three, and the reverse once-advanced seed on the last two, giving its gate \(H=0\). Its remaining supported-model determinant \(K=0\) uses only those same advance zeros, the four-dimensional restrictions intersected with the first or last two coordinate spaces, and the disjoint ordinary and marked pairings. The echo \(E\) and the verified characteristic-zero resultant contradiction are otherwise unchanged.

Thus no initial pair implies the final pair, with raw11 and clean12. Physical8 is raw. If its clock were nonzero, its actual forward seed would be nonzero (its raw clock is distinct from the earlier raw \(t,p,r\)). The unequal first two clocks force \(A_{9,8}=0\) by the commutator, leaving the left kernel supported on 8,9. Its zero raw11 read again gives the one-atom contradiction on clean9. Hence \(c_8=0\) and the first forward seed read is zero.

The forward seed at physical9 is nonzero: otherwise the seed, its mark and its advance all belong to the subspace of the four-dimensional true middle input space supported on the last three axes, which has dimension two by its nonzero last annihilator coefficient. Their scalar models \(f,Xf,Jf\) are independent (a linear multiple of \(f\) cannot be \(Jf\), as evaluating the differentiated identity at its distinct simple roots shows). Since the clean clocks at 9 and 10 are distinct, the forward commutator at 10 now forces \(A_{10,9}=0\): the twice-advanced seed is zero there from the zero first read. It follows that \(D^2\) has only its last two nonzero rows, and the left kernel of \(D\) is supported on the first three rows, since the first three rows of \(D\) span at most one dimension and its full rank is three.

Let \(\ell=1-c_{12}\) be the reflected numerical clock of the final pair. The paid reverse causal pair identity is
\[
                 \ell\,l=n,\qquad
       l=\int_0^1sJ^2f,\qquad n=\int_0^1(1-X)sJ^2f .          \tag{2}
\]
Indeed the two supported rows of \(D^2\) have the same clock. Neither \(l\) nor \(\ell\) needs to be nonzero.

The actual left null vanishes on raw11 and clean12. Its fifth coefficient is zero. At the earlier reverse host pair the two unequal actual third-to-effective-ordinary ratios, with zero fifth coefficient, force its polynomial model and its third-adjoint multiplier both to vanish at reflected \(q=1-\xi\). Write its true model \(\pi(Y)=Y(Y-q)H(Y)\) with \(\deg H\le3\); its third-adjoint multiplier is \((Y-q)A_1(Y)\), \(\deg A_1\le1\). With \(\eta=\ell_f B_J^{-1}\), we use the polynomial gate \(K=\sum_{i=1}^5\eta_i q^{i-1}=0\), valid since \(q\ne0\). Formally \(H\) is the exact quotient of \(\sum_i\eta_iY^{i-1}-K\) by \(Y-q\), up to any harmless global choice of normalization for \(K\); the replay uses the unnormalized constant for that division.

As in [the complementary late-pair calculation](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-inlet-late-pair-exit/README.md), §4, let \(P(Y)=D_5(Y)/(Y-q)\). It is the same synthetic quotient at the actual fixed host. For an affine \(L_1\), the exact three clean harmonic reads \(u=q/2,y_*,z_*\) of the reverse inlet give
\[
\begin{aligned}
 P(Y)-Y^2(q-Y)L_1(Y)&=H_3(Y)Q_*(Y)/(u y_* z_*),\\
 H(Y)-Y(Y-q)A_1(Y)&=-H(0)H_3(Y)/(u y_* z_*),
\end{aligned}
\]
where \(H_3\) is their monic hull and \(Q_*=-P(0)+(P(q)/\rho+P(0))Y/q\), for the true nonzero reverse derivative parameter \(\rho\). These identities follow by the three actual harmonic reads and by values at \(0,q\); the derivative identity is \(H(q)=-\rho H(0)\), with no division by \(H(0)\).

At actual clean12 its clock \(\ell\) differs from \(q\) and the three harmonic labels by the clean census. The true ordinary relation after the compensated reverse normalization is \(\omega P(\ell)=V L_1(\ell)\), where \(V\) is its nonzero third-adjoint score. Multiplying its zero null read \((\ell-q)(\omega \ell H(\ell)+V A_1(\ell))=0\) by \(P(\ell)\) gives \(\ell H(\ell)L_1(\ell)+P(\ell)A_1(\ell)=0\) after canceling \(V\) and \(\ell-q\). This does not divide by \(\omega,\ell\), or \(P(\ell)\). Substitute in the two displayed identities to get \(H(\ell)Q_*(\ell)+P(\ell)H(0)=0\). Multiply by \(qH(q)\) and use \(H(q)=-\rho H(0)\). With (2) the resulting exact homogeneous gate is
\[
 \begin{split}
 {\cal Q}={}&[l^3H(n/l)]\left((n-ql)P(0)H(q)-nP(q)H(0)\right)\\
              &\quad+q[l^4P(n/l)]H(q)H(0)=0 .
 \end{split}
\]
The brackets denote polynomial homogenizations; this is necessary also when \(l=n=0\), and makes no division by either endpoint derivative value.

The exact integer \(\operatorname{Res}_z(E,K)\) and \(\operatorname{Res}_z(E,{\cal Q})\) have formal \(t\)-degrees 15 and 74, with exact earned powers \(t^3,t^6\). After removing those powers, the original degrees are 12 and 68 and both survive at all five simple split fixed-host residues modulo 491. Their common gcd is 1 in each reduction, hence their characteristic-zero resultant is nonzero. This excludes the last rank-three branch.

## Replay

Python with SymPy and python-flint reconstructs the nonzero ghost integral, one-atom determinant, original polynomial gates, both fixed-field eliminations and every earned normalization. The certificate does not reduce an unknown tableau coefficient or use numerical sampling.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
