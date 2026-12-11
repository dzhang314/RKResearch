# The opposite final tap vanishes in the remaining mixed \(L=11\) fresh-end sole-pair chart

**Scope.** Retain the full ordinary-image independent fifth endpoint-marker real width-nineteen ERK12 chart with mixed nonuniform square and nonzero numerical \(Bv\)-pool at \(L=11\). Exactly one first-seven inlet is fresh and one repeats. By the [repeated-end first-pair theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-repeated-end-first-pair-exit/README.md), its sole middle pair must be at the fresh end. Orient this pair as physical middle positions 1 and 2. We prove that the actual middle coefficient \(a_{54}\) is zero. This does not exclude the zero-tap branch or change the unrestricted real ERK12 interval **19–20**. Exact original-coordinate argument and arithmetic replay, not native Lean.

The algebraic contradiction also applies outside this pool branch if the same rank-three, fresh-end sole-pair configuration has nonzero penultimate reflected seed read. In mixed \(L=11\) that read is earned below under the nonzero-tap assumption.

## 1. The nonzero final tap gives an actual zero three-step pairing and tail support

Write \(t,u\ne0\) for the forward and reflected half scales, \(p=2t\), and \(w\notin\{0,1,2\}\) for the normalized repeated reflected clock. The genuine grade-four prefix-zero and suffix-zero models are
\[
 f(X)=X^2(X-2t)^2,\qquad
 g(X)=Y(Y-u)(Y-2u)(Y-uw),\quad Y=1-X.
\]
The latter is the actual compensated scalar-only repeated seed: on the middle it has reads \(g(c_i)\). The two literal endpoints and two quadratic-peer corrections are outside the middle. Both exact grade-four commutators and the dimension-four middle restrictions hold by the [middle endpoint theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-middle-sparse-endpoint-exclusion/README.md).

Suppose \(a_{54}\ne0\). The last two physical middle clocks differ because the only complete pair is the first two. The second reflected read of the exact commutator then forces \(g(c_5)=0\); the factor multiplying it is the actual reversed weighted transpose tap and a nonzero clock difference. All four double labels at \(L=11\) have been used by the three initial completed inlet pairs and the one middle pair. Hence no middle clock matches an earlier nondirty clock, including the reflected half, first pair, or new repeated clock. It follows that \(c_5=1\) and \(g(c_4)\ne0\), since \(c_4\ne1\). At the third reflected read the commutator forces \(a_{43}=0\): its only possible nonzero input is \(g(c_4)\) (the first reflected seed read is zero), its twice-advanced term is zero there, and \(c_3\ne c_4\). The original and adjoint corresponding taps are simultaneously zero because their individual weights are nonzero.

Now the only length-three path ending at middle site 4 has its last tap \(a_{43}=0\). All earlier destinations cannot receive a length-three path, and the final site has zero reflected seed. Thus the paid scalar model gives
\[
 H=\int_0^1 g J^3f=0,\qquad Jf(X)=\int_0^X f(Y)\,dY .
\]
There is no positivity assumption on \(g\).

The once-advanced pairing has rank exactly three. It cannot have rank four, since that would require two disjoint complete middle pairs, and the anchored hyperplane restriction has rank at least three. The actual middle \(A_M\) has the same rank. Its columns 3 and 4 are both multiples of the last coordinate axis because \(a_{43}=0\), and column 4 is nonzero by assumption. Therefore its first two columns are independent modulo that axis. Every actual kernel vector of \(A_M\) has zero first two reads.

Let
\[
 \pi=B_J^{-1}\ell_r^{\mathsf T},\qquad B_J(i,j)=\frac{i!j!}{(i+j+2)!},
\]
where \(\ell_r\) is the normalized repeat row for the reflected anchored basis, and use \(\pi\) also for the associated forward polynomial. Rank three implies that it belongs to the forward hyperplane defined by the fresh row \(\ell_f\), so
\[
 L=\ell_f B_J^{-1}\ell_r^{\mathsf T}=0 .
\]
As an original forward model, its middle representative is killed by \(A_M\): the advance annihilates every reflected middle model, and its first read is zero by strictness, whereas the unique nonzero annihilator line has nonzero first read. It follows that the true representative of \(\pi\) vanishes at both peers of the first middle pair.

## 2. The nonzero tap forces the exceptional opposite annihilator condition

Choose a genuine nonzero forward model supported on the last two middle sites, possible by dimension \(4+2>5\); write its coefficient column as \(\mathbf e\). Its fourth physical middle read is nonzero, since otherwise it would be supported only at the last middle site, forbidden by the middle endpoint theorem in the opposite direction.

The first reflected advance of \(g\) vanishes on its first two middle reads because \(g(c_5)=0\); its twice-advanced seed is also zero there by strictness. Thus \(\mathbf e^{\mathsf T}B_J\) annihilates the three reflected models \(g,Yg,Jg\) expressed in the reflected coordinate \(Y\) (where \(J\) in this phrase integrates from \(Y=0\)). Exactly as in the [repeat annihilator proof](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-both-repeat-no-extremal-pair-exit/README.md), their two-dimensional annihilator is spanned by the repeat row \(\ell_r\) and the row
\[
 r_r(\xi)=\frac{16\xi(u)+(7-15w)\xi(2u)}{u}.
\]
This follows from the nonzero endpoint integral of the repeat seed and the distinct-clock evaluation basis; it does not assume \(g\) has fixed sign.

If \(E_r=r_r B_J^{-1}\ell_f^{\mathsf T}\ne0\), rank three and \(\mathbf e\in U\) force \(\mathbf e^{\mathsf T}B_J\) to be a nonzero multiple of \(\ell_r\), as its evaluation on \(B_J^{-1}\ell_f^{\mathsf T}\) is zero. Then \(\mathbf e\) is proportional to the true right null model \(\pi\), so the actual last read of \(A_M\mathbf e\) equals \(a_{54}\) times its nonzero fourth middle read and simultaneously vanishes. (Here \(A_M\) acts on the actual middle representative, not on its scalar coefficients.) This is impossible. Consequently \(E_r=0\).

Write \(\rho\ne0\) for the fresh derivative parameter, so \(\ell_f=\ell_f^0-\rho e_1^{\mathsf T}\) with \(\ell_{f,j}^0=j(2t)^{j-1}\). Both \(L=0,E_r=0\) are therefore affine in \(\rho\). Eliminate it by the \(2\times2\) determinant and divide the earned factor \(tu(w-1)\), with exact polynomial division. Let \(E\) be this primitive integer quotient; it has multidegree \((3,6,3)\) in \(t,u,w\). All affine-degenerate cases are retained. The other two necessary gates are the primitive \(H\) above, of multidegree \((2,3,1)\), and the original repeat marker quartic
\[
 R_r(u,w)=\frac{16D_5(uw)-w^3(3w^2-15w+20)D_5(2u)}{w-2}=0.
\]

## 3. The two actual tail equations require no sign or nonzero derivative argument

Let \(\lambda\) be the first middle pair's clock. The genuine forward \(\pi\)-column on nondirty nonliteral sites is \(\Pi(c)+v R_2(c)\), with \(\Pi=\pi+\gamma D_5\) and \(\deg R_2\le2\). At the first completed pair \(p\), the two different \(v\)-reads force \(R_2(p)=\Pi(p)=0\), giving \(\gamma=-\pi(p)/D_5(p)\). The latter denominator is nonzero by the actual inlet theorem. Put \(R_2=(X-p)L_1\), with \(L_1\) affine. At the three earlier fresh harmonic labels \(t,a,b\) the normalized \(v\)-reads are \(X^2(p-X)\). Hence \(\Pi=f L_1\) on those three sites and on \(p\), so
\[
 \Pi=fL_1+H_4 L',\qquad H_4=(X-t)(X-p)(X-a)(X-b),\quad\deg L'\le1 .
\]
Vanishing at both actual new \(\lambda\)-peers gives \(R_2(\lambda)=\Pi(\lambda)=0\). The label \(\lambda\) is distinct from \(p,t,a,b\), since its two physical peers are already used. Thus \(L_1(\lambda)=L'(\lambda)=0\), including when either affine polynomial is identically zero.

Let \(\Sigma=1/t+1/p+1/a+1/b\). The actual fresh marker equation implies \(\Sigma=20-1/p-D_5'(p)/\rho\). Evaluating the constant and linear coefficients of the last displayed hull identity gives
\[
 \lambda\left(\pi'(0)+\gamma\left(1/p+D_5'(p)/\rho\right)\right)=\gamma.
\]
Using \(\rho\pi'(0)=\pi'(p)\), this and \(\Pi(\lambda)=0\) give the two original tail polynomials
\[
 C_1=\frac{D_5(p)\pi(\lambda)-\pi(p)D_5(\lambda)}{\lambda-p}=0,\qquad
 C_2=\big((\lambda-p)\pi(p)-\lambda p D_5(p)\pi'(0)\big)\pi'(p)
             +\lambda p\pi(p)D_5'(p)\pi'(0)=0 .
\]
The first quotient is exact and divides only by the distinct-label nonzero factor. For the second, multiply by \(p\rho D_5(p)\pi'(0)\) before substituting; there is no division by \(\pi'(0)\), \(\pi'(p)\) or \(\gamma\). In particular the positivity argument used to determine a both-fresh pair clock is not needed here.

## 4. Exact projection and two good-place obstructions

Eliminate \(w\) against \(H\) without dividing by its linear coefficient:
\[
 P=\operatorname{pp}\operatorname{Res}_w(R_r,H),\qquad
 F=\operatorname{pp}\operatorname{Res}_w(E,H).
\]
They have exact bidegrees \((8,14),(9,13)\) in \(t,u\). Their exact integer resultant in \(u\) has primitive degree-230 polynomial
\[
 (24t^2-9t+1)(30t^2-10t+1)^3(44t^2-12t+1)^{12}
 P_8^{12}P_{102}
\]
up to sign. All three quadratic discriminants are negative. The replay checks the factor identity and the irreducibility of \(P_8,P_{102}\) by full-degree squarefree reductions, Rabin checks and intersections of possible factor degrees. There are only the two indicated characteristic-zero real half-scale fields.

* For \(P_8\), use the simple root \(t=17\) modulo 19. The \(u\)-projections retain full degrees 14 and 13 and their common gcd is \((u-14)^3\). This makes the actual \(u\) integral at an extended place with forced residue 14. There \(H\) is identically zero in \(w\), not canceled. The original \(R_r\) and \(E\) retain degrees four and three and have gcd one. The actual \(w\) is integral since the quartic retains its full leader, giving the contradiction.
* For \(P_{102}\), use the simple root \(t=5\) modulo 13. The full-degree \(u\)-projections have common gcd \(u-3\), so \(u\) is integral and reduces to 3. The original \(R_r,H,E\) retain degrees four, one and three and their common gcd is \(w-6\), forcing integral \(w\) with residue 6. The original tail quotient \(C_1\) at this place has full degree four, with coefficients \((3,2,2,9,5)\) in ascending order. It makes the actual \(\lambda\) integral, but \(C_2\) reduces to the nonzero constant 2. No leading-degree assumption on \(C_2\) is required.

These exact obstructions exhaust the nonzero-tap assumption and establish \(a_{54}=0\) in the stated mixed chart. In the surviving branch the two final columns of \(A_M\) are zero, and strictness implies \(A_M^2 C_M=\lambda A_M^2\) since only its first two source columns can survive. The next true pair-clock equation is consequently \(\int g J^2[(X-\lambda)f]=0\), without assuming its \(\lambda\)-coefficient nonzero. This is a necessary equation for the remaining chart, not an exclusion.

## Replay

The replay checks the exact integer projection, irreducible factors, original lost-leader fiber, original tail polynomials and all necessary residue leaders. It uses Python and python-flint. Measured cold exact replay: 0.647 s, exit zero.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
