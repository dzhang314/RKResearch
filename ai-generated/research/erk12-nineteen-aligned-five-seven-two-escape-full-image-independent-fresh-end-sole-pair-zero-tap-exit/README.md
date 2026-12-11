# The remaining fresh-end first-pair chart at rank three is impossible

**Theorem.** Retain the full ordinary-image independent fifth endpoint-marker width-nineteen real ERK12 chart. Suppose the first inlet is fresh, the opposite inlet genuinely repeats, and the first two middle sites have a common clock. If the actual once-advanced pairing has rank three and the last subdiagonal middle tap \(a_{54}=0\), the chart is impossible. This does not require any scalar-pool condition or that the other three middle clocks be distinct.

Together with the earlier no-pair, repeated-end and nonzero-tap exits, this closes **all** one-repeat configurations in mixed nonuniform nonzero-pool \(L=11\), and forces any remaining one-repeat mixed \(L=10\) configuration to have two complete middle pairs. The both-fresh \(L=10,11\) charts and the one-repeat \(L=10\) two-pair chart are not excluded. The unrestricted real ERK12 stage interval stays **19–20**. Exact original-coordinate proof and arithmetic replay, not native Lean.

## 1. Original causal and tail equations

Use \(t,u\ne0\) for the half scales, \(w\notin\{0,1,2\}\) for the normalized opposite repeated clock, \(p=2t\), and \(\lambda\) for the first middle pair's clock. Let \(f(X)=X^2(X-p)^2\) and \(g(X)=(1-X)(1-X-u)(1-X-2u)(1-X-uw)\) be the genuine grade-four prefix-zero and suffix-zero scalar models. Let \(J\) be integration from zero. The last two columns of the strict middle block vanish when \(a_{54}=0\), so \(A_M^2\) uses only its first two source columns. Their common clock makes \(A_M^2 C_M=\lambda A_M^2\) on the original tableau. Paying against the two genuine seeds, at total grade eleven on the marked side, gives
\[
 N=\int_0^1 g J^2[(X-\lambda)f]=0 .
\]
The actual prefix and suffix zeros remove all outside-middle contributions. Neither sign nor nonvanishing of either coefficient of this affine equation is assumed.

The true once-advanced right null polynomial \(\pi\) has coefficient column \(B_J^{-1}\ell_r^{\mathsf T}\), where \(B_J(i,j)=i!j!/(i+j+2)!\) and \(\ell_r\) is the normalized repeat row from the [genuine inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-general-compression-and-independent-inlet/README.md). By the [middle endpoint theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-middle-sparse-endpoint-exclusion/README.md), its actual prefix-zero representative is killed by \(A_M\): its advance annihilates the reflected model space but has first read zero, whereas the annihilator line has nonzero first read. Rank three with the last two columns zero implies the first three columns are independent. Thus \(\pi\)'s original representative vanishes at both first-pair peers.

The two true tail equations of the [opposite-tap proof](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-fresh-end-sole-pair-opposite-tap-zero/README.md) then hold. The derivation there uses only these two original vanishings and the genuine fresh derivative relation, not a nonzero-tap premise. With \(D=D_5\) they are
\[
 C_1=\frac{D(p)\pi(\lambda)-\pi(p)D(\lambda)}{\lambda-p}=0,\quad
 C_2=\big((\lambda-p)\pi(p)-\lambda pD(p)\pi'(0)\big)\pi'(p)
          +\lambda p\pi(p)D'(p)\pi'(0)=0 .
\]
The first quotient is exact and divides only by \(\lambda-p\ne0\), since a completed first pair already uses both peers of \(p\). The replay further divides the second polynomial by the earned nonzero factor \(t\). No assumption about \(\pi'(0)\) or \(\pi(p)\) is made.

## 2. An independent recurrence forced by the first physical pair

Choose a genuine reflected grade-five zero-inlet model supported on the first two middle positions, which exists by dimension \(4+2>5\); let \(\mathbf d\ne0\) be its actual scalar model coefficients. As in the [two-variable paired recurrence](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-repeated-end-first-pair-exit/README.md), the row \(\eta=\mathbf d^{\mathsf T}B_J\) satisfies
\[
 (j+1)\eta_j=\lambda j\eta_{j-1}+\mu\ell_{f,j}\quad(2\le j\le5),
 \qquad \eta Q_\lambda=\mu\ell_{f,1},
\]
where \(\ell_f=(1-\rho,4t,12t^2,32t^3,80t^4)\) is the true fresh derivative row, and \(Q_\lambda=(2-40\lambda,360\lambda,-1200\lambda,1650\lambda,-792\lambda)^{\mathsf T}\). Although derived for a repeated first inlet in that packet's application, the recurrence itself uses only the exact anchored matrix \(B_J\) and the fact that the supported column's clock-marked pairing is \(\lambda\) times its ordinary pairing on all forward models, so it holds for this fresh row. It expresses \(\eta_j=x X_j+\mu Y_j\) uniquely in \(x=\eta_1,\mu\), where \(X_j=2\lambda^{j-1}/(j+1)\) and \(Y_j=\sum_{k=2}^j\lambda^{j-k}\ell_{f,k}/(j+1)\), and \((x,\mu)\ne(0,0)\).

The genuine input \((C_M-\lambda I)f\) has zero first physical middle read, so its strict advance is zero at the first two positions. Using its original prefix-zero lift, it has grade at most five before advancing. The paid relation with the supported \(\mathbf d\) is \(\eta((X-\lambda)f)=0\). Together with the first-column recurrence this gives two homogeneous linear equations for \(x,\mu\); their determinant vanishes. Its primitive integer polynomial has the form \(M_0(t,\lambda)+\rho M_1(t,\lambda)\) (the replay constructs it directly), with \(M_1\) equal to \(-\lambda^2((\lambda-3t)^2+t^2)\) up to common sign. The genuine relation \(\rho\pi'(0)=\pi'(p)\) yields the necessary polynomial
\[
 M=M_0\,\pi'(0)+M_1\,\pi'(p)=0 .
\]
This uses multiplication, not division by an eliminated derivative, and remains necessary when both derivatives vanish. The four original scalar gates \(N,C_1,C_2,M\) are now in \(t,u,w,\lambda\) only.

## 3. A full-degree modular projection proves characteristic-zero integrality

The actual opposite repeat marker gives
\[
 R_r(u,w)=\frac{16D(uw)-w^3(3w^2-15w+20)D(2u)}{w-2}=0 .
\]
For \(Q=C_1,C_2,M\), take a primitive \(\lambda\)-resultant of \(Q,N\), then take its primitive \(w\)-resultant with \(R_r\). The replay strips the earned factor \(t\) from the first resultant for \(Q=M\), and verifies the exact \(\lambda\)-projection degree triples in \(t,u,w\):
\[
 (12,16,7),\quad(11,11,7),\quad(13,16,7).
\]
The resulting bivariate polynomials \(A,B,C\) in \(t,u\) have exact degrees \((48,76),(44,54),(52,76)\). They are necessary even if \(N\) has lost one or both affine coefficients.

The two characteristic-zero projections \(\operatorname{Res}_u(A,B)\) and \(\operatorname{Res}_t(A,B)\) each have degree at most \(48\cdot54+44\cdot76=5936\) in the remaining variable by the Sylvester row counts. Modulo 31 no formal eliminated degree is lost and both reductions attain the cap 5936. Hence both integer polynomials are nonzero with a unit leading coefficient at 31. Every actual half scale is algebraic and integral at a place above 31.

The normalized repeat \(w\) is also algebraic, since the original \(R_r\) has constant coefficient 8 as a polynomial in \(w\). The clock \(\lambda\) is algebraic by \(C_1\). This quotient cannot be identically zero as a polynomial in \(\lambda\) over the actual field: its numerator at zero is \(\pi(p)\), and if that vanishes identically the remaining numerator is \(D(p)\pi(\lambda)\) with both factors nonzero. But neither \(w\) nor \(\lambda\) is assumed integral. Both have projective residue coordinates at any place of their field extending the one above 31, so the fiber test must include the point at infinity for each.

## 4. All residue embeddings and all projective fibers are exhausted

Compute modulo 31 the univariate \(t\)-gcd of the three pairwise \(u\)-resultants of \(A,B,C\), still using their full formal \(u\)-degrees. The exact gcd has degree 224 and five distinct irreducible factors of degrees \(1,2,4,4,45\), each to the fourth power. This is a necessary modular \(t\)-condition, not an asserted characteristic-zero factorization. There are five finite-field orbits to check.

For each \(t\) orbit solve the common original bivariate equations \(A=B=C=0\) in finite \(u\). At each such pair test all projective \(w\) in the original repeat quartic and the three \(\lambda\)-projections. Finally test every projective \(\lambda\) in the original four gates \(N,C_1,C_2,M\), with any prior infinite variable evaluated homogeneously at its original degree. For a finite fiber root use the exact polynomial gcd; for infinity test the coefficient at the formal degree of each polynomial. The algorithm checks all irreducible factors and any needed field extensions, choosing one conjugate representative at each step over the preceding residue field. A positive-dimensional affine fiber would be a failed certificate, not silently omitted. No discarded weight or clock guard is assumed nonzero in reduction.

The exact orbit counts are \(5,5,5,0\) in \(t,u,w,\lambda\), respectively. Neither \(w\) nor \(\lambda\) has an infinite survivor. This contradicts every possible lift of the characteristic-zero actual equations, and proves the theorem.

## 5. Exhaustion for at most one complete middle pair

Consider one genuine repeat in the mixed nonuniform nonzero-pool chart. If at most one complete middle pair is available, the once-advanced pairing has rank three: the anchored lower rank is three, and rank four requires two disjoint complete adjacent pairs. With both extremal clock pairs unequal, the two relevant first advances vanish on their two extremal reads; then the three-step pairing is zero by disjoint support. The [one-repeat no-pair proof](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-one-repeat-no-pair-complete-exit/README.md) applies with precisely these vanishings and its same actual supported models; it does not further use distinctness of the interior clocks. Hence an extremal pair is required. If the sole pair is at the repeated end, the opposite fresh advance has those two zero reads, and the repeated-end theorem excludes it.

Orient the remaining sole pair at the fresh end. The present theorem excludes \(a_{54}=0\). If \(a_{54}\ne0\), the exact reflected commutator gives \(g(c_5)=0\). When \(g(c_4)\ne0\), the opposite-tap proof applies unchanged: \(c_3\ne c_4\) forces \(a_{43}=0\), and those are the only original uses of the clock census in that proof.

It remains to account for \(g(c_4)=g(c_5)=0\) without assuming the \(L=11\) clock census. Work in physical coordinates and call \(r=1-u\) the reflected singleton, with two other early reflected clocks \(q=1-2u,\ a=1-uw\). The latter are completed pairs and cannot recur. The last two middle clocks are distinct because the first pair was sole. Their only possible two zero labels of the genuine repeated seed are therefore \(1,r\). But \(g,C_Mg,A_M^\dagger g\) are three independent reflected grade-five middle columns, all zero at those two sites. (Their independence follows from that of \(g,Yg,Jg\) in the opposite anchored scalar model and the injective middle restriction.) The reflected four-dimensional space thus has image of dimension at most one under projection onto the two sites.

On the other hand the genuine reflected scalar hull column has middle reads \(H_r(c_i)\) with \(H_r(X)=(X-r)(X-q)(X-a)\). At clock 1 this is nonzero and at \(r\) it is zero. There also exists a genuine reflected model with a nonzero pure correction \(v R_2(c)\), \(\deg R_2\le2\): the subspace with \(R_2=0\) injects via its scalar-plus-marker polynomial into the scalar polynomials of degree at most five divisible by \(H_r\), of dimension three. Indeed the anchored scalar model vanishes at the reflected literal origin, while the endpoint marker has nonzero polynomial value there, so a zero scalar-plus-marker polynomial forces the scalar model itself to be zero. For a column with \(R_2\ne0\), the two unequal reads at each completed early pair force \(R_2(q)=R_2(a)=0\). Hence \(R_2(r)\ne0\). Its new read at the middle \(r\) is \((v_{\rm new}-v_{\rm old})R_2(r)\ne0\), by the earlier zero read at \(r\) and the local distinct-peer condition. The two projected columns are independent, contradicting the one-dimensional image. This eliminates the case of two zero seed reads.

Thus no configuration with at most one complete middle pair survives. The mixed clock count allows at most one in \(L=11\) with one repeated inlet, and at most two in mixed \(L=10\) with one repeated inlet. The stated consequences follow. No conclusion about the actual two-pair case is used.

## Replay

The replay builds the small determinants from actual recurrence coefficients, verifies the exact characteristic-zero degree cap and its full-degree modular attainment both ways, then checks the complete projective residue census. It uses Python and python-flint. Measured cold exact replay: 14.518 s, exit zero.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
