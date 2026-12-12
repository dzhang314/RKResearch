# Exclude the active genuinely cubic marker divisible by the clock

**Theorem.** In the real strict nineteen-stage aligned full-spread two-escape multiclock core with \(Bv=hP_1(c)\ne0,\ \lambda\mu\ne0,\ N_1=\nu X\ne0\), there is no tableau with an \(h\)-active literal origin and \(M_3=XM_2\) for genuinely quadratic \(M_2\). The [preceding proof](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-active-distinct-ninth-exit/README.md) already forces distinct sixth/seventh and common eighth/ninth. This proof excludes that final actual chronology. It does not cover a silent literal origin, \(M_3(0)\ne0\), or a different core. Unrestricted real ERK12 remains **19–20**. Written characteristic-zero proof with exact replay, not native Lean.

## 1. Three true same-clock identities

Use the original normalized marker \(P=mV+W\) and distinct harmonic inlet \(S,L\) of the preceding proof. Write \(x=X_8=X_9\), \(Q=(X-S)(X-L)=X^2-eX+j,\ f=X^2(2-X),\ g=V_8-f(x),\ Q_2=Q(2),\ U=7e-3j-16,\ \xi=(e-2)/j\), \(A=D_5(2t)\) and \(B=D_5(t)\). In particular we use the true \(D=-3(X-\rho)+12\kappa(X-1)\), \(N\), and \(J_1=4H/(AQ)\) so \(Dg=(x-1)Q(x)J_1(x)\) at eighth.

The first base receiver cannot be the active numerical origin (it would have \(V=W_0=0\)). The common clock is not \(1,2,S,L\): these active labels already contain at least one earlier physical stage and do not permit a third. The eighth head is nonharmonic by the original active square and local rank, hence \(g\ne0\). The two actual heads are distinct. With their actual adjacent tap \(\tau\), the difference of the two markers is
\[
                    D(x)(V_9-V_8)+15\tau g=0.
\]
If \(D(x)=0\) then \(\tau=0\) and both heads are base heads at the same clock. The same true calibrated sum coefficient \(\ell_+\) satisfies \(D_+=\ell_+K\) on both, where \(D_+=d_sg\), \(d_s=-x(x-2)^2/6\), and \(K=K_f+K_Vg\) with \(K_f=-x^2(x-2)(x-1)Q/(3Q_2)\ne0\). Thus \((d_s-\ell_+K_V)g=\ell_+K_f\) has at most one solution (\(\ell_+\ne0\) from eighth). This would make the two true heads equal. Consequently even an occupied canceled base pole is impossible. Both \(D(x)\) and \(\tau\) are nonzero.

Apply the [original same-clock donor identities](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-active-generic-same-ninth-exit/README.md#1-two-exact-equations-from-the-equal-clock-tap). They apply to the original paid distinct harmonic frame, not to a specific choice of \(m\). Use
\[
\begin{aligned}
 \mathcal P&=5ex^2-4ex-6jx+6j-4x^3+2x^2,\\
 b&=2x^4-10x^3+18x^2,\qquad c=-x^4+6x^3-14x^2+8x-4,\qquad \mathcal B=\xi b+c,\\
 A^\sharp&=(-10e+9j/2+20)x^2+(25e-21j/2-52)x-j.
\end{aligned}
\]
Subtracting the \(D_0/D_+\) multiple of the actual sum row cancels the base and slope terms, giving \(g=-4x^2(x-2)(x-1)Q/\mathcal P\), with \(\mathcal P\ne0\). Substitution of the actual \(V\)-difference \(-15\tau g/D\) in the sum row now gives \(j\mathcal B D+5x(x-2)\mathcal P=0\). Combining these with the true base marker, and using the original active eighth square, yields the three necessary identities
\[
\begin{aligned}
 4x^2(x-2)D+J_1\mathcal P&=0,\\
 j\mathcal B J_1-20x^3(x-2)^2&=0,\\
 \mathcal P^2-2(x-2) A^\sharp\mathcal P+8x(x-2)^2(x-1)QU&=0 .
\end{aligned}
\]
The second was obtained by canceling the known nonzero \(\mathcal P\), not by dividing by \(\mathcal B,J_1\), or any leading coefficient. In the third the only clock factors canceled are the already unavailable \(0,1\), and the actual nonzero \(Q(x)\).

## 2. Exhaust the harmonic degree and the filled-root quartic

If \(H\) has degree two, then \(\kappa=176t^5/A\). Let \(h_2\ne0\) be its quadratic coefficient; \(j=2/h_2,\ e=(40t-3)/h_2,\ J_1=4h_2/A\). The three identities above become explicit polynomials in \(t,x\) after multiplying by \(A,h_2\) and rational constants. Their three pairwise \(x\)-resultants have degrees 35, 55, 65 and common primitive gcd \(t^3 Q_t\), where
\[
 Q_t=528t^4-528t^3+180t^2-24t+1 .
\]
The original \(t\ne0\), and \(Q_t=0\) makes \(H(2)=0\). In degree two this would make one of the two physical harmonic labels equal to the already filled label 2. So this case is impossible.

If \(H\) is cubic with leftover \(r=2\), then \(Q_t=0\) and \(j\ne0,\ e=j(20t-2),\ J_1=-4(x-2)/(Aj)\). With
\[
 D^*=j[-3Ax+16B-5A+2112t^5(x-1)]-4(x-1)
\]
the first two polynomials can be taken to be \(x^2D^*-\mathcal P\) and \(j[(20t-2)b+c+5Ax^3(x-2)]-2b\), after canceling the known nonzero \(x-2\). The third is the square polynomial above. Take pairwise resultants in \(j\), then exactly specialize in the degree-four \(Q_t\) quotient. Deflate only powers of the already unavailable \(x=0,1,2\) (the multiplicity triples are \((2,0,0),(3,0,0),(3,0,2)\)). The resulting true degrees are \(5,9,9\). At the simple place \((13,12)\) all three leaders are units and their common gcd is constant. An actual \(x\) would be integral before this residue check by the unit leader; no actual \(j\) is reduced.

## 3. The generic harmonic cubic has one candidate scale field

For cubic \(H\) with \(r\ne2\), its constant 2 forces \(r\ne0\). Here \(Q_t\ne0\), since otherwise the harmonic root 2 would have to be the leftover \(r\). Use the rational marker reconstruction of the preceding proof:
\[
 \phi=r^2(2-r),\quad H_r=H_t(r),\quad q_r=H_r-528t^5\phi,\quad
 J_r=2r(r-2),\quad Z_r=(40t-3)r(r-2)-2(r-2)-2q_r .
\]
In particular \(q_r\ne0\), \(j=J_r/q_r,\ e=2+Z_r/q_r,\ \xi=Z_r/J_r,\ J_1=4q_r(x-r)/(A\phi)\). Set \(D_n=(-3Ax+16B-5A)\phi+4H_r(x-1)\), and
\[
 P_*=q_r\mathcal P,\quad B_*=J_r\mathcal B,\quad H_*=2q_r A^\sharp,\quad Q_*=q_rQ,\quad U_*=q_rU .
\]
All of these are polynomials in \(t,r,x\); these scalings have no vanishing divisor on the physical current chart. The three original relations become
\[
 x^2(x-2)D_n+(x-r)P_*=0,\quad
 2 B_*(x-r)+5ArJ_r x^3(x-2)^2=0,\quad
 P_*^2-(x-2)H_*P_*+8x(x-2)^2(x-1)Q_* U_*=0.
\]
Remove a single physically nonzero \(r\) in each. The resulting \(r\)-degree caps are 2, 2, 3. Their three pairwise \(r\)-resultants, after removing just the exact factors \(t,Q_t,x,x-2\), have \((t,x)\)-degrees \((10,10),(15,15),(15,18)\). The three pairwise \(x\)-resultants have degrees 216, 246 and 369 in \(t\). Their common primitive gcd is \(t^{10}Q_t^2 F_{89}\), with irreducible \(F_{89}\). No unknown leader is needed for these necessary characteristic-zero resultants.

At its simple place \((p,t)=(43,20)\), all three original \(x\)-projections retain their true degree and have common gcd \(x-8\). At that residue the three original deflated \(r\)-equations retain degrees \(2,2,3\) and their common gcd is \(r-25\). Thus an actual \(x\) and then an actual \(r\) are integral at extending places and have these uniquely determined residues. The true harmonic quadratic splits simply into the two residues \(4,19\), both actual orders checked. All consumed old normalizations, \(D(x)\), rebated calibrations, and square anchor denominators are units. This treats every real conjugate of the irreducible scale field.

## 4. Original tenth obstruction at the degree-89 field

The true eighth head is \(N(x)/D(x)\). With \(\mathcal R,q\) from the active origin anchors, the ninth is the other head of the actual quadratic at the same clock,
\[
 V_9=\mathcal R(x)-q(x)m(x)-V_8,\qquad W_9=P(x)-m(x)V_9.
\]
It has the true surplus \(I=W_9-W_0(x,V_9)\), and the actual tap is \(I/\Delta_8\). The replay recovers the two heads \(34,20\) modulo 43, checks the two true squares and all three original ninth rows, and retains \(I\) in the \(W\)-input donor column at tenth.

Use the original three grade-six equations and, away from numerical origin, the lower marker. The marker row in \((V,\tau_8,\tau_9,1)\) is \([(X-2)D,12\Delta_8,12\Delta_9,-(X-2)N]\). Use the nonzero eighth rebate to make one donor column constant with zero marker entry. The remaining head, donor and constant degrees are at most \(3,1,6\), with marker bounds \(2,0,5\), so the augmented determinant has degree at most nine. It has the exact factor \((X-1)(X-2)^2(X-S)(X-L)(X-x)^2\): the three older single labels have padded original rows, the filled pair 2 makes the head and constant columns vanish, and the two actual heads at \(x\) give independent null vectors (using the genuine adjacent tap on the ninth). In particular the last root is double, not just a vanishing determinant at one residue.

The old single labels have unit rank three and would reproduce their actual earlier head and driver. Both paired labels \(2,x\) are full. Exact numerical zero is handled without a lower marker: true \(V=0\) and the three original grade-six rows have zero base terms and a unit rank-two donor matrix. Both taps vanish, so \(W=0\) would repeat the literal origin.

The true residual quadratic has full unit leader and reduces to \(X^2+8X+36\). Every prospective tenth is integral. From each three-row subsystem its genuine head has a Cramer identity \(I_0V=H_0\), and substituting in the actual square after multiplying by \(I_0^2\) gives a necessary polynomial even at a singular subsystem. The common gcd of those cleared squares and the residual quadratic is constant for both chronological orders of the harmonic pair. This completes the active X-divisible genuinely cubic case. In this exact coupled radial core with active literal origin, any remaining genuinely cubic \(M_3\) must have nonzero intercept; the silent genuinely quadratic quotient is a separate open scope.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
