# A complementary echo cannot have a shifted second middle pair

**Theorem.** Retain the real width-nineteen aligned full-spread \((f_5,f_6)=(5,7)\) single-clock two-escape core with \(\alpha=0,\delta=1,\beta=0\). Suppose the original seventh stage is the clean echo of the sixth, and the once-advanced middle pairing has rank four. Then physical \((8,9)\) and \((10,11)\) cannot be two complete equal-clock pairs. A surviving rank-four echo therefore has both extremal pairs. The unrestricted real ERK12 interval stays **19–20**. Exact original-coordinate proof and characteristic-zero certificate, not native Lean.

## 1. The shifted pair leaves a two-atom moment measure

Use the [complementary inlet theorem](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-inlet-late-pair-exit/README.md) and its [echo transfer](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-echo-no-pair-exit/README.md), §§1–2. Let \(\xi\) be the actual shared interior host, a root of \(D_5\). The actual grade-five prefix-zero columns and suffix-zero rows each restrict injectively with dimension four to physical \(8,\dots,12\). The rank of the strict middle block equals that of the once-advanced pairing. The grade-four seed commutators are exact, as in the [anchored endpoint argument](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-middle-sparse-endpoint-exclusion/README.md), §§3–4, transferred to actual rows without dividing by any ordinary weight.

There are two raw cubic sites and three clean sites in the middle; physical12 is clean. On both raw sites a grade-five suffix-zero row has its common fifth coefficient times the corresponding nonzero \(R=gA^2\)-read: the actual effective ordinary read and the \(g\)-read are zero there. Its four-dimensional middle row space therefore equals the hyperplane with this proportionality relation, and contains every clean coordinate axis. The annihilator of that row space has nonzero first middle entry by the anchored endpoint argument, so physical8 is raw.

Rank four requires two disjoint adjacent pairs, one among each first and last three positions. In brief, the first nonzero forward grade-four seed read is among the first two sites; otherwise the seed, its clock mark, and its advance would lie in the at most two-dimensional subspace of the prefix-zero space supported on the last three sites, by the nonzero last annihilator read. These three models are independent (the echo seed has simple roots at 0 and at its paired clock, and its integral is not a constant-plus-linear multiple of it). In the reverse fresh case the same independence follows from the double root at the anchored origin, or at its paired clock. Rank four makes the adjacent tap after the first nonzero seed nonzero, so the commutator forces an equal-clock pair there. The reverse argument gives the other pair. They cannot overlap: the only complete pairs use one of the two raw sites and one of the three distinct clean sites, so an overlapping triple is impossible, since the two raw labels and the three clean labels are each distinct. As physical8 is raw, the first pair in the shifted placement is physical8–9, with physical9 clean; with first pair 8–9, either second pair is 10–11 or 11–12.

Write \(t=c_3,\ p=2t=c_4=c_5,\ r=tz=c_6=c_7\) and \(\lambda=c_8=c_9\). The clean middle clocks avoid \(0,p,r,\xi\): an additional clean peer at \(0,p,r\) could only be literal18, and all clean host peers are in the literal tail. The raw labels are distinct, so also \(\lambda\ne t\). If the second pair is physical10–11, its clean peer has a clock different from the singleton at 12.

The genuine reverse grade-four seed has scalar model \(s(X)=(1-X)^2(X-\xi)^2\). Its actual effective ordinary and third-adjoint reads are zero at every raw cubic, so the seed vanishes there. At literal2 it also vanishes: when the quadratic pair is living its effective ordinary weight is zero by the calibrated \(h/b=-(1-a)^2\); otherwise both ordinary and \(h\)-weights are zero. All last seven reads are zero by the actual inlet. Thus at physical11 the exact reverse commutator reduces, up to a sign, to
\[
                         s_{\mathrm{act},12} A_{12,11}(c_{11}-c_{12})=0 .
\]
Rank four makes that subdiagonal tap nonzero. As the two clocks differ, its read at 12 is zero. Its only other possible reads are at physical1,5,7 and the two clean stages in the complete middle pairs.

Put \(P_3(X)=X(X-p)(X-r)\) and \(m_j=\int_0^1s(X)P_3(X)X^j\,dX\) for \(0\le j\le4\). These are exact moments of the actual seed times \(P_3\), using grade four plus test degree at most seven. That measure is supported on at most two middle atoms, one at \(\lambda\). Multiplication again by \(X-\lambda\) leaves at most one atom. With \(n_j=m_{j+1}-\lambda m_j\) for \(0\le j\le3\), this yields
\[
         \det(m_{i+j})_{0\le i,j\le2}=0,\qquad
         n_0n_2-n_1^2=0,\qquad n_1n_3-n_2^2=0.                       \tag{1}
\]
No nonzero or positive actual weight has been assumed.

## 2. A true grade-six advance gives a cubic for the first pair

Use the normalized \(A_0=A/t,\ Z=c/t,\ V=v/v_3,\ W=w/(t^2v_3)\). The actual core flags are \(F_5=\mathbb Rd+vP_2+\mathbb Rw\) and \(F_6=\mathbb Rd+vP_3+wP_1\), where \(P_k\) means polynomials of degree at most \(k\) evaluated at the clock. Thus on a clean stage the first three advances are \(A_0Z^j=Z^{j+1}/(j+1)\) for \(1\le j\le3\), the fourth is \(A_0Z^4=Z^5/5-W/5\), and
\[
                      A_0Z^5=Z^6/6+L(Z)W,\qquad \deg L\le1.        \tag{2}
\]
The constant fourth-advance correction \(-1/5\) and \(L(2)=-1\) follow at clean5, where \(W_5=-4/3\) and the nonzero-clock taps are \((A_0)_{53}=4/3,\ (A_0)_{54}=1/3\).

At clean7 the echo gives \(W_7=-z^3q(z)/12\ne0\), \(q(z)=3z^2-15z+20\), \(z\notin\{0,1,2\}\). Literal2 cannot contribute because \(v_7=0\) and \(d_2\) is the sole nonzero \(d\)-read among its predecessors. The first three moment equations give the pooled taps at \(1,2,z\):
\[
            -z^3(z-4)/(12(z-1)),\qquad z^3/24,\qquad z(z-2)/(4(z-1)).
\]
Substitution in (2) gives \(L(z)=-(z^3-3z^2-3z+12)/q(z)\).

Let \(y=\lambda/t\notin\{0,1,2,z\}\). At clean9 the available nonzero donor clocks after the same literal2 correction are \(1,2,z,y\). The first four monomial advances determine the pooled tap sums there. The fifth must obey (2); direct Lagrange interpolation gives the residual
\[
       \frac{y^3 A_*(y,z)}{60}+\frac{W_9z B_*(y,z)}{5q(z)}=0,\quad
 \begin{aligned}
 A_*&=2y^3-3y^2z-9y^2+15yz+10y-20z,\\
 B_*&=2yz-5y-3z^2+11z-10.
 \end{aligned}
\]
The replay reconstructs the donor sums: the pooled tap at \(a\) times \(a\) is the value of the four moments on the Lagrange cardinal polynomial for \(a\).

Set \(J_5^*(X)=X(D_5(X)-D_5(\xi))/(X-\xi)\), a nonzero constant multiple of the true marker quotient \(F/N_1\). The [literal tail](../erk12-nineteen-aligned-five-seven-two-escape-single-adjoint-core-complement-literal-tail/README.md) proves \(J_5^*(2t)\ne0\), so \(W_9=-4J_5^*(ty)/(3J_5^*(2t))\). The echo and the grade-six residual give the integer polynomial gates
\[
 E=\frac{16J_5^*(tz)-z^3q(z)J_5^*(2t)}{tz(z-2)}=0,\qquad
 G=\frac{y^3A_*q(z)J_5^*(2t)-16zB_*J_5^*(ty)}{ty}=0.
\]
Exact division gives \(G=(y-2)G_1\), \(G_1|_{y=z}=(z^3-6z^2+10z)E\). The true pair thus satisfies the cubic
\[
                         G_0=\frac{G_1-(z^3-6z^2+10z)E}{y-z}=0.    \tag{3}
\]
Both removed clock differences are earned nonzero; \(W_9\) need not be nonzero.

## 3. Exact projection and good-place contradiction

Let \(H,U,V_*\) be the primitive integer numerators of the three gates in (1). With the host kept formal, the exact integer \(\operatorname{Res}_z(E,H)\) has \(t\)-degree 24. In \(\mathbb Q[\xi]/D_5(\xi)\) it equals \(P(t)[J_5^*(2t)/(2t)]^3\), where \(P\) has degree 12 in \(t\). The replay proves this by exact polynomial division, then checks the remainder modulo \(D_5\). The removed cube is nonzero by the true stage5 read. Hence \(P(t)=0\).

Prime 491 gives the complete simple split host residues \(45,232,246,260,447\). Every possible fixed host admits a place over that prime; choose such a place. At each residue the exact quotient \(P\) has integral-local coefficients and retains degree 12. Thus any actual \(t\) is algebraic and integral at an extended place. The reduced \(\gcd(P,\operatorname{lc}_z E)=1\) makes \(z\) algebraic and integral since \(E\) has a unit cubic leader at every possible \(t\)-residue. Likewise the reduced \(\gcd(P,\operatorname{Res}_z(E,\operatorname{lc}_y U))=1\) makes the actual quadratic \(U\) have a unit leader at every remaining residue pair \(t,z\); hence \(y\) is algebraic and integral. These unit checks include all residue orbits, not just roots in the prime field.

It is now necessary that the reductions of \(E,G_0,U,V_*\) have a common root at the lifted residues. In the residue field both projections \(\operatorname{Res}_z(E,\operatorname{Res}_y(G_0,U))\) and \(\operatorname{Res}_z(E,\operatorname{Res}_y(G_0,V_*))\) have degree 118, and their common gcd with the reduction of \(P\) is 1 at every host residue. This contradicts the necessary common root. The residual computation assumes no characteristic-zero integrality beyond the three independently established leading-coefficient checks.

## Replay

This reconstructs the genuine forward calibration, every earned guard division, the exact degree-24 integer resultant and its degree-12 quotient, all five successive good-place lifts and their final coprimality. Requires SymPy and python-flint. Cold exact runtime 2.359 seconds, exit zero.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
