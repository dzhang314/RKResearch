# The proper headed carrier at raw16 cannot have both prescribed fifth zeros

**Theorem (real, scoped).** Consider an original real 19-stage ordinary lower triangular Runge–Kutta tableau of order 14 with full \(E_{11}\), actual \(M_6(2,2)\), both numerical \(q,bw\) pools live, an escaping fourth, twelve actual heads, a unique proper formal headed mark, and a proper shared headed carrier with weighted retained inverse root at physical raw16. Retain literal raw19 and compensate only the actual earlier pivot18. Then the two original fifth equations \(A_{13,13}=A_{15,13}=0\) cannot both hold. This excludes the stated chart, not other fifth-tap or diagonal choices, other carrier chronologies, or all tableaux of width 19.

## Three primitive comparisons and the actual sixth diagonal

Under the two fifth zeros, the [paid sixth ingress](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-consecutive-sixth-ingress/README.md) puts the six distinct nonzero normalized clocks \(1,x,y,u,v,z\) at actual raws 17 down to 12. Retain the genuine earlier curve \(F(x,\omega)=0\) of bidegree \((14,8)\), which equates two expressions for the measured \(B_v\). Let \(P=X(X-1)(X-y)(X-u)(X-v)\) and let \(f\) be the anchored quartic fitting the four earlier exterior ratios at \(s=1,y,u,v\). The [paid primitive differences](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-primitive-differences/README.md) give three exact polynomial quotients
\[
 \begin{aligned}
 C_{PW}&=\frac{I^2P\,W_f-I^2 f\,V_P}{X^2P},\\
 C_{PV}&=\frac{I^2P\,V_f-I^3 f\,V_P}{X^2P},\\
 C_{WV}&=\frac{I^2 f\,V_f-I^3 f\,W_f}{X^2P}.
 \end{aligned}
\]
Their degrees are at most \(4,5,4\), respectively, and all three vanish at the actual \(z\).

The [carrier](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-zero-carrier-exclusion/README.md) and [quartic-deviation](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-quartic-deviation/README.md) proofs give \(V_P(z)\ne0\) and \(f(z)-B_z\ne0\). Thus the [separate diagonal comparison](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-early-carrier-coprimality/README.md#a-separate-degree-seven-test-of-the-actual-diagonal) applies. With its ordinary polynomial quotients
\[
 D=\frac{fV_P-I^2P}{P},\qquad
 M=\frac{(If)V_P+(I^2P)\Psi_1}{XP},\qquad
 N_0=\frac{(IP)V_P-(I^2P)\Psi_U}{XP},
\]
the paid carrier and original \(Q=1\) row both give the actual diagonal:
\[
                  \nu=\frac{zN_0(z)}{V_P(z)}=\frac{zM(z)}{D(z)} .
\]
This adds the condition \(G_1(z)=0\), where \(G_1\coloneqq(MV_P-N_0D)/X\) is a polynomial of degree at most seven. Its origin factor is exact and the actual \(z\ne0\). No new grade is used. Unlike the primitive differences, this comparison keeps the information that the differences cancel from the \(Q=1\) row.

## Projection by two quartics

Project with only the padded \(X\)-resultant of \(C_{PW},C_{WV}\). On the true fifth curve the affine representation \(f=-Ip_3+X(X-1)(X-y)r\) has
\(r(u)=\omega(u-x)\) and \(r(v)=\mu v(v-x)/(u-y-\alpha(v))\).
For exact rational arithmetic off the curve, use \(B_v=S-Ip_3(v)\) consistently in both that quartic and every interpolant. Its equality with the alternative \(B_v=-(1+\omega)NS/[u(u-x)(v-1)(v-y)]\) is used only where \(F=0\). Thus the monic polynomial divisions hold before specializing \((x,\omega)\); no off-curve equality of the two ratios is needed.

Clear and saturate only by factors of the known nonzero earlier coefficient denominators and guards: the genuine clock gaps
\(u,u-1,u-x,u-y,v,v-1,v-x,v-y,v-u\);
the genuine slope, \(N,u-y-\alpha(v)\), and the earlier nonzero amplitudes; and
\[
 x,\ x\pm1,\ x-2,\ 2x-1,\ \omega,\ 1+\omega,\ q_2,\ d_*,
 \ 3(x-1)^2\omega-(7x^2-19x+7).
\]
In particular the two expressions for \(B_v\) are both nonzero at the actual fifth. The cleared quartics have \((X,\omega,x)\)-degrees \((4,17,29)\) and \((4,18,30)\). Their saturated resultant \(A_1(x,\omega)\) has bidegree \((131,73)\). A finite common root makes the padded determinant vanish even if the specialized degrees drop; no converse is needed.

The primitive integer part of \(\operatorname{Res}_\omega(F,A_1)\) has degree 2022. Its full factor product is recorded in [support.json](support.json). Small factors are forbidden by the actual earlier guards, by the [earlier full-degree fifth result](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-fifth-zero-y-sixth-leading-x-exclusion/README.md), or by \(x^2-x+1>0\) over the reals. The retained factors have degrees \(4,6,6,12,39,40,156\). Each is irreducible over \(\mathbb Q\): the replay intersects possible factor degrees from degree-preserving square-free reductions and obtains only zero and the full degree.

## Original fields, including the specialized degree drop

At each tame place, the defining irreducible \(x\) factor has a simple root and unit leading coefficient. Hensel lifting embeds the original field into \(\mathbb Q_p\), and the valuation extends to algebraic extensions. The cleared \(F,A_1\) have integral coefficients, \(F\) has degree eight with unit leading coefficient, and their residue gcd is linear. Thus any original \(\omega\) is integral and has the specified residue. Moreover the original monic gcd divides unit-normalized \(F\); it is integral and its reduction has the same degree. In particular its degree is at most one.

The replay verifies exact original common roots \(\omega_*(x)\) in each of the four small fields. By the preceding argument they exhaust those fields:
\[
 \begin{array}{r|l}
 \text{Degree of }x & \text{Exact consequence}\\ \hline
 4 & u=y\\
 6\text{, leading coefficient }360 & N=0\\
 6\text{, leading coefficient }3 & v=x\\
 12 & \text{The cleared }C_{PW}\text{ is a nonzero scalar times }(X-v)^2 .
 \end{array}
\]
The first three contradict earlier physical guards. The last conclusion is checked in the original rational field, not inferred from a residue degree drop; it forces the forbidden literal collision \(z=v\).

For the high fields use the original univariate polynomials in \(z\), reconstructed at these two places per field:
\[
 \begin{array}{r|rrr|rrr|l}
 \deg x & p & \bar x & \bar\omega & p' & \bar x' & \bar\omega' & \text{Last test}\\ \hline
 39 & 41 & 13 & 39 & 47 & 40 & 8 & G_1\\
 40 & 59 & 45 & 20 & 71 & 68 & 20 & G_1\\
 156 & 61 & 38 & 20 & 71 & 38 & 62 & C_{PV}
 \end{array}
\]
At each place all reconstruction denominators are units and \(C_{PW}\) retains its full degree four. An original common \(z\) is integral and must reduce to a common root of the residues, even over an algebraic extension. In degrees 39 and 40 the three primitive crosses retain a linear residue gcd, which the paid \(Q=1\) condition \(G_1=0\) eliminates. In degree 156 the two projected quartics have a linear residue gcd, which \(C_{PV}\) eliminates. No original field can therefore support a genuine sixth in this chart.

## Replay

Standard uses cardinal interpolation and sparse FLINT resultants. Direct uses Newton interpolation, reconstructs the brackets from their primitive values and leading coefficients, and evaluates the first resultant via a fraction-free \(4\times4\) Bézout determinant. It checks the full outer determinant product, up to nonzero scale, at every sample of the exact padded degree bound \(8\cdot131+14\cdot73=2070\), checking both leading degrees at each sample. The two modes verify irreducibility, the exact low fibres, and distinct tame high-field places. This is a written proof with exact arithmetic certificates, not Lean formalization.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
