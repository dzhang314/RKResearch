# Both genuine repeated inlets: no rank-three block with both end advances zero

**Theorem.** Retain the full ordinary-image independent fifth endpoint-marker real width-nineteen ERK12 chart. Both first-seven inlets are genuinely repeated. If the once-advanced middle pairing has rank three, the first forward advance of its genuine grade-four seed and the first reflected advance of its opposite seed cannot both vanish on their first two middle reads in their respective orientations. This is independent of all scalar-pool hypotheses.

In particular, the two physical middle clocks at one end of that block must be equal. This excludes the entire mixed nonuniform nonzero-pool \(L=11\) both-repeat split, and in mixed \(L=10\) it excludes both-repeat with no complete middle pair and all positions for its sole possible pair except the first two or last two middle stages. It does not exclude those two positions, the other mixed \(L=10,11\) inlet splits, or an unrestricted real order-twelve method with nineteen stages. The unrestricted real ERK12 interval remains **19–20**. Exact original-coordinate proof and arithmetic certificate, not native Lean.

## 1. Obtain two disjoint supported models on the actual tableau

Use \(Jf(X)=\int_0^X f(Y)\,dY\) and the reflected advance \(J_r g(X)=\int_X^1g(Y)\,dY\). Write \(t,u\) for the genuine half scales and \(z,w\) for the normalized repeated harmonic clocks. Thus \(t,u\ne0\) and \(z,w\notin\{0,1,2\}\). The [actual independent inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-general-compression-and-independent-inlet/README.md) gives the two grade-four seeds, up to nonzero scalars:
\[
 f(X)=X(X-t)(X-2t)(X-tz),\qquad
 g(X)=Y(Y-u)(Y-2u)(Y-uw),\quad Y=1-X.
\]
The actual forward seed is prefix-zero through seven stages and the reflected seed is suffix-zero through seven. Their first advances and all subsequent advances preserve those respective zeros. Let \(U,V\) be the genuine grade-five prefix-zero and suffix-zero middle model spaces, both of dimension four by the [middle endpoint theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-middle-sparse-endpoint-exclusion/README.md). Let the forward first advance vanish on its first two physical middle positions and the reflected first advance on its last two. Original strictness makes the forward twice-advanced seed vanish also at the third physical middle position. The reflected once-advanced seed is supported on the first three middle positions. Therefore the paid three-step scalar pairing is
\[
 I_3=\int_0^1 g J^3 f=0 .
\]
This follows from the disjoint support of the twice-advanced forward seed and once-advanced reflected seed and their exact mixed payment at total grade eleven. All prior and later outside-middle contributions vanish.

Choose a nonzero \(V\)-column supported on the first two middle positions and a nonzero \(U\)-column supported on the last two. Both exist by the four-dimensional restrictions in a five-dimensional space; their true scalar model coefficient columns \(\mathbf d,\mathbf e\) are nonzero by injectivity. Using the two assumed first-advance zeros and the twice-advance zeros from strictness, the exact payments give
\[
 \int d\,Jf=\int d\,XJf=\int d\,J^2 f=0,\qquad
 \int e\,J_r g=\int e\,(1-X)J_r g=\int e\,J_r^2 g=0 .
\]
All integrals are over \([0,1]\); the largest total grade is eleven, including the extra mark or second advance. The disjoint supports of \(d,e\) also give \(\int d e=\int dXe=0\). The scalar models are \(d(X),e(X)\) and their coefficient columns use the anchored bases below.

## 2. Use the repeat hyperplanes to obtain small necessary gates

Use \(X^j\) and \((1-X)^i\), \(1\le i,j\le5\), as the respective forward and reflected anchored bases. Set
\[
 B_J(i,j)=\frac{i!j!}{(i+j+2)!},\quad
 D_*=\operatorname{diag}(2,3,4,5,6),\quad
 B_C=B_J D_*,\quad B_0=D_*B_J+B_JD_*.
\]
The matrices are the once-advanced, clock-marked and ordinary pairings; \(B_J\) is symmetric and invertible. Write \(M(h)=h^3(3h^2-15h+20)/16\). The true repeated inlet equation is \(\pi(sh)=M(h)\pi(2s)\), giving its normalized integer row
\[
 \ell(s,h)_j=\frac{s^{j-1}(16h^j-2^jh^3(3h^2-15h+20))}{h(h-2)} .
\]
Here the quotient is exact polynomially, and its removed factors are nonzero in the actual inlets. Let \(\ell_f=\ell(t,z)\), \(\ell_r=\ell(u,w)\), and let \(\pi=B_J^{-1}\ell_r^{\mathsf T}\) in forward coefficients. The rank-three restriction of the invertible \(B_J\) to the two four-dimensional hyperplanes requires
\[
 L=\ell_f B_J^{-1}\ell_r^{\mathsf T}=0 .
\]

By \(\ J[Xf]=XJf-J^2 f\), the nonzero row \(\mathbf d^{\mathsf T}B_J\) annihilates \(f,Xf,Jf\) in the anchored degree-at-most-five space. Those three polynomials are independent: \(f,Xf\) are independent and both vanish at \(2t\), while \(Jf(2t)=-4t^5/15\). A basis of their two-dimensional annihilator is \(\ell_f\) and
\[
 r_f(\eta)=\frac{16\eta(t)+(7-15z)\eta(2t)}t .
\]
The first row annihilates the three true models by the inlet equation, and the second by their endpoint evaluations, including \(Jf(t)=t^5(7-15z)/60\). The rows are independent because evaluation at \(tz,t,2t\) gives three independent functionals on the anchored space (these sites are distinct and nonzero), and \(\ell_f,r_f\) have nonzero \(tz,t\) coefficients respectively.

Since \(d\) belongs to the reflected hyperplane, \(\mathbf d^{\mathsf T}B_J\pi=\mathbf d^{\mathsf T}\ell_r^{\mathsf T}=0\). If
\[
 E=r_f B_J^{-1}\ell_r^{\mathsf T}
\]
is nonzero, then \(\mathbf d^{\mathsf T}B_J\) is a nonzero multiple of \(\ell_f\). Reflecting gives the same conclusion on \(e\) with the two roles reversed whenever the reflected value of \(E\) is nonzero. Thus either we can orient with \(E=0\), or the two supported models are nonzero multiples of \(B_J^{-1}\ell_f^{\mathsf T}\) and \(B_J^{-1}\ell_r^{\mathsf T}\), respectively. In the latter case \(\int d e=\int dXe=0\) gives
\[
 C_0=\ell_f D_*B_J^{-1}\ell_r^{\mathsf T}=0,\qquad
 C_1=\ell_r D_*B_J^{-1}\ell_f^{\mathsf T}=0
\]
by the formulas for \(B_C,B_0\). We therefore retain the exceptional \(E=0\) branch without any division by it, and the ordinary \(C_0=C_1=0\) branch.

## 3. Prove the half scales are integral at a place over 29

In addition to \(L=I_3=0\), both original repeat marker equations hold:
\[
 R_f(t,z)=\frac{16D_5(tz)-z^3(3z^2-15z+20)D_5(2t)}{z-2}=0,\quad
 R_r(u,w)=R_f(u,w)=0.
\]
These exact quotients have degree four in \(z,w\), respectively, and constant coefficient 8 in those variables for all half scales. The replay forms all rational moments exactly, takes primitive integer scalings for \(H=I_3,L,E,C_0,C_1\), and makes the exact \(z\)-resultants against \(H\):
\[
 A=\operatorname{pp}\operatorname{Res}_z(R_f,H),\quad
 B=\operatorname{pp}\operatorname{Res}_z(L,H),\quad
 F=\operatorname{pp}\operatorname{Res}_z(E,H),\quad
 V_i=\operatorname{pp}\operatorname{Res}_z(C_i,H).
\]
Their degree triples in \(t,u,w\) are \((14,12,4),(11,13,6),(7,7,4),(11,13,6),(11,13,6)\). No leading coefficient of \(H\) is divided out. All these gate implications are valid also when \(H\) loses its linear \(z\) coefficient.

Let \(S_0=\operatorname{Res}_t(A,B)\) and \(T_0=\operatorname{Res}_w(S_0,R_r)\). We prove a characteristic-zero degree cap for \(T_0\) that is attained in the residue test. First \(\deg_w S_0\le11\cdot4+14\cdot6=128\) by the two Sylvester row counts. As \(u\to+\infty\), three roots of \(R_r(u,w)\) are \(O(u^{-5/3})\): the coefficientwise polynomial limit of \(R_r(u,u^{-5/3}Y)\) is \(8+42240Y^3\), with three simple roots. The fourth is \(4+O(u^{-1})\), since the leading \(u^5\) coefficient of \(R_r\) is \(-10560w^3(w-4)\) and the root at 4 is simple. These branch claims follow by root continuity on disjoint disks around the simple roots (or the implicit-function theorem with \(u^{-1/3}\) and \(u^{-1}\) respectively).

For each \(t\)-coefficient of \(A,B\), bound the maximal exponent \(3i-5j\) on monomials \(u^i w^j\) for the first group of roots. For the fourth root bound the maximal \(i-j\) on monomials \(u^i (w-4)^j\) after shifting \(w\) to 4. The replay computes the pairs of upper bounds \((24,12),(20,12)\) for \(A,B\), respectively, independently in the \(t\) coefficients. Each Sylvester term for \(S_0\) uses 11 coefficients of \(A\) and 14 of \(B\). The product formula for the \(w\)-resultant multiplies the four evaluations of \(S_0\) by the leading fourth-degree \(w\)-coefficient of \(R_r\) to exponent \(\deg_w S_0\); that coefficient has \(u\)-degree five. Thus
\[
 \deg_u T_0\le 5\cdot128+11(24+12)+14(20+12)=1484.
\]
All formal \(t\)-degrees of this resultant and the \(w\)-degree 128 are attained modulo 29. The exact modular resultant \(T_0\) has degree 1484, so the integer \(T_0\) has degree exactly 1484 and its leading coefficient is a unit at 29.

Every characteristic-zero candidate has \(T_0(u)=0\). The equations \(H,L,R_f,R_r\) are reflection invariant as a system, and the replay verifies the exact swapped polynomial identities. Applying the same projection after reflection yields \(T_0(t)=0\). Both half scales are thus algebraic and integral at every place over 29 of the field of the candidate. The original \(R_f,R_r\) with constant term 8 make \(z,w\) algebraic as well, but their integrality is **not** assumed. They have projective reductions in \(\mathbb P^1\) at such a place, using a pair of integral homogeneous coordinates with at least one unit.

## 4. Exhaust all projective residue candidates, including coefficient losses

In the exceptional branch \(A=B=F=0\). In the ordinary branch \(A=B=V_0=V_1=0\). For each pair \(A,Q\) and \(B,Q\) used in that branch, append the necessary \(S=\operatorname{Res}_t(A,Q),\operatorname{Res}_t(B,Q)\) and \(T=\operatorname{Res}_w(S,R_r)\). They are reduced modulo 29 with exact degree preservation in the eliminated variables: the replay checks that every formal \(t\)-degree is attained, and every \(S\) attains its upper \(w\)-degree bound from the two Sylvester row counts. Thus the reductions are exactly the integer eliminants reduced, not projections with an untracked missing leading factor.

The finite test first takes the common univariate \(u\)-gcd with \(T_0\); this covers the reduction of every actual \(u\). At each irreducible factor it works over the corresponding finite residue extension, with one representative because all roots of an irreducible factor are conjugate. It finds every common projective \(w\) of \(R_r,S_0\), and the other \(S\) in that branch. At \(w=\infty\) this means testing each highest coefficient at its formal degree; at a finite \(w\) it means the usual polynomial gcd. Then it similarly intersects the original \(t\)-projections at the chosen \(u,w\), allowing only finite \(t\) by the integrality proof. For \(w=\infty\) each \(t\) projection is evaluated at its own leading \(w\)-coefficient. Finally it tests all projective \(z\) against the original \(R_f,H,L\) and \(E\) or \(C_0,C_1\), using their respective formal degrees at infinity in both variables. These are necessary reductions of polynomial identities under homogeneous coordinates even when a variable has negative valuation. The algorithm neither assumes simple roots of fiber gcds nor ignores a vanished leading coefficient. Any positive-dimensional affine fiber would be reported as a failed certificate, not discarded.

The exceptional u-gcd has degree 239; its irreducible-factor counts give 16 \(u\) orbits, 16 remaining \(w\) orbits, 12 remaining \(t\) orbits, and **zero** final \(z\) orbits. The ordinary u-gcd has degree 756; the corresponding counts are 18, 18, 12 and **zero**. Factored products, irreducibility and any necessary extension embeddings are checked by the replay. Thus there cannot be an algebraic characteristic-zero candidate even before applying any additional restrictions on the actual marker or pools.

## 5. Original physical consequences

If the first two physical middle clocks differ, the exact original commutator gives zero first advance on those two sites, since its second read is \(a_{21}(c_1-c_2)f_1=0\) in middle coordinates. The reflected argument is identical at the other end. Hence a rank-three both-repeat middle block must have one of these two extremal equal-clock pairs. This did not assume that the three other clocks are distinct, nor that an early support read is nonzero.

By the [mixed clock count](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-mixed-L13-exit-and-L12-hulls/README.md), two repeated inlets already exhaust four complete distinct double labels. At \(L=11\) this leaves no complete middle pair; at \(L=10\) it leaves at most one. In both cases middle rank four is impossible, as it requires two disjoint adjacent complete middle pairs; the middle endpoint theorem gives rank at least three. The stated consequences follow.

## Replay

The replay uses Python and python-flint. It certifies exact symbolic gates, both bound and attainment for characteristic-zero integrality, and the complete finite projective obstruction. Measured cold exact replay: 30.933 s, exit 0. Run:

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
