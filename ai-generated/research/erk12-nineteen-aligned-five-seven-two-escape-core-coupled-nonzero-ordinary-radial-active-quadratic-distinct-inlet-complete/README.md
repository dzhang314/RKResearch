# An active quadratic marker cannot have distinct sixth/seventh abscissae

**Theorem.** In the real strict nineteen-stage aligned full-spread two-escape multiclock core with \(Bv=hP_1(c)\ne0,\ \lambda\mu\ne0,\ N_1=\nu X\ne0\), suppose literal1 is \(h\)-active and \(M_3\) is quadratic. Then the physical sixth and seventh abscissae cannot be distinct. The [distinct late clock case](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-active-quadratic-distinct-ninth-exit/README.md) was already excluded; the following exhausts the equal late clock alternative. Neither a paired sixth/seventh nor silent literal origin is excluded. The unrestricted real ERK12 interval remains **19–20**. Written characteristic-zero proof with exact replay, not native Lean.

## 1. The shared original pair and its three exact equations

Use the [active quadratic harmonic reduction](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-active-quadratic-unused-root-two-exit/README.md#1-the-two-harmonic-anchors-recover-the-quadratic-marker) on the true distinct old frame. It gives \(t=c_3\ne0,\ A=D_5(2t)\ne0,\ B=D_5(t),\ k=264t^5\), two distinct original harmonic labels \(S,L\) outside \(0,1,2\), and \(Q=(X-S)(X-L)=X^2-eX+j\), with \(Q(2),j,U=7e-3j-16\ne0\). The leftover harmonic root \(r\) is nonzero; \(r=2\) was excluded. Write \(w=1/r,\ W_*=2w-1,\ Q_t=528t^4-528t^3+180t^2-24t+1\). The true harmonic cubic at 2 gives \(Q_t\ne0\) and
\[
       j=w/k,\quad \xi=(e-2)/j=\frac12-\frac{40tQ_t}{2W_*},
       \quad e=2+j\xi,\quad
       \delta=\frac{8k(e+r)-h_2}{A}.
\]
Here \(h_2=[X^2]H_t\) is the pinned fixed cubic coefficient and \(\delta=12\alpha\) the quadratic correction to the old marker denominator
\[
         D=-3X^2+(-9+\delta)X+4+16B/A-\delta .
\]
The true eighth is a base receiver with \(D V=N\), where \(N=(12P+X^4(3X^2-15X+20))/(X-2)\) and \(P=-4XD_5(tX)/(3A)\). With \(a=-8k/A,\ J_1=a(X-r)\), it follows that \(N-fD=X(X-1)QJ_1\), \(f=X^2(2-X)\).

Suppose \(x=X_8=X_9\). As in the [original equal-clock argument](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-linear-intercept-complete/README.md#1-equal-original-clocks-have-nonzero-tap-and-nonzero-denominator), \(x\) is outside \(0,1,2,S,L\) by the active cap or the original local rank, \(V_8-f(x)\ne0\) by the harmonic square, and \(V_8\ne V_9\) by the physical pair rank. If \(D(x)=0\), the original marker difference forces zero adjacent tap and the genuine \(K/D_+\) slope is injective on nonharmonic heads at this clock; the two heads would coincide. Hence \(D(x)\ne0\) and the original adjacent tap is nonzero. This argument uses the original marker difference and paid frame, not the degree-one specialization of \(m\).

Consequently all the [three equal-clock identities](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-linear-intercept-complete/README.md#2-three-exact-equations-from-the-original-common-clock-pair) hold: \(-4x(x-2)D=J_1\mathcal P\), \(2(\xi b+c)(x-r)+5Ar x^3(x-2)^2=0\), and
\[
 \mathcal P^2-2(x-2)A^\sharp\mathcal P+8x(x-2)^2(x-1)QU=0 .
\]
Here \(\mathcal P,A^\sharp,b,c\) are the exact old-frame functions in the linked identity. Put \(j_d=kW_*j=wW_*,\ e_d=kW_*e=2kW_*+w(W_*-40tQ_t)/2\), and denote multiplication by \(kW_*\) on \(\mathcal P,A^\sharp,Q,U\) by the subscript \(d\). Set \(E=8(e_dw+kW_*)-h_2wW_*\). Clearing the displayed nonzero divisors in the actual equations gives
\[
\begin{aligned}
 F_1={}&x(x-2)\{[A(3x^2+9x-4)-16B]wW_*-(x-1)E\}
                         +2(xw-1)\mathcal P_d,\\
 F_2={}&[(W_*-40tQ_t)b+2W_*c](xw-1)+5AW_* x^3(x-2)^2,\\
 F_3={}&\mathcal P_d^2-2(x-2)A_d^\sharp\mathcal P_d
                         +8x(x-2)^2(x-1)Q_dU_d .
\end{aligned}
\]
The \(w\) factor of each of \(F_1,F_3\) is exact and can be removed.

## 2. Exact projection leaves a single coefficient field and a unique good residue

The exact pairwise resultants of these three deflated polynomials in \(w\) have bidegrees \((17,15),(22,25),(26,25)\) in \((x,t)\). Remove the respective exact factors \(x^3(x-2)^4tQ_t,\ x^2(x-2)^4t^2Q_t^2,\ x^2(x-2)^4t^2Q_t^2\); each of these factors is known nonzero at the physical solution. The residual bidegrees are \((10,10),(16,15),(20,15)\). Their three pairwise resultants in \(x\) have degrees \(250,290,450\) in \(t\) and common gcd proportional to \(t^{10}Q_t^2G\), where \(G\) is primitive irreducible of degree 111, proved by full-degree reduction at 347. These are ordinary exact resultants; no leading coefficient was removed or assumed nonzero in the construction. Thus all possible scales belong to embeddings of the same field \(K=\mathbb Q[t]/(G)\).

At the simple place above 43 with \(t=20\), the first residual projection retains full \(x\)-degree ten, so an actual common clock \(x\) is algebraic and integral at an extension of this place. The reduced gcd of the three residuals is \(x-8\). At that residue the second row \(F_2\) retains its full \(w\)-degree two, so the actual \(w\) is integral at a further extending place. The reduced gcd of the original deflated rows in \(w\) is \(w-31\). Thus \(w\) and \(W_*\) are units, and all scale, interpolation, and square formulas can thereafter be reduced. The actual harmonic clocks solve their monic quadratic; it has the two distinct residue roots 4 and 19. Both orders are tested below. This argument checks each integrality step in order, and does not assume an actual parameter is rational or integral merely because its residue equations have a solution.

## 3. The tenth row retains no genuine candidate at this place

Write \(y=x\) for the actual common clock of eight and nine. Their true heads satisfy the square and marker at that clock, so the eighth base head and the distinct ninth head are
\[
       V_8=N(y)/D(y),\qquad V_9=\mathcal R(y)-q(y)m(y)/y-V_8 .
\]
The second formula is the sum of the roots of the true monic quadratic \(V^2-V\mathcal R-q(P-mV)/y=0\). The \(W\) value at ninth is \((P(y)-m(y)V_9)/y\); write \(I=W_9-W_0(y,V_9)\), which is the actual adjacent driver change. The original ninth tap is \(I/\Delta_8\), where \(\Delta_i=5(y-2)(V_i-f(y))/4\). The replay verifies the full true marker, square and original ninth row in this residue, including all consumed denominator units and the distinct pair. The marker at tenth is still \((X-2)(DV-N)+12X(\tau_8\Delta_8+\tau_9\Delta_9)=0\), with its actual later donor taps.

Use the [original four-row tenth system](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-active-quadratic-distinct-ninth-exit/README.md#2-every-genuine-physical-tenth-stage-violates-rank-or-the-true-square), with \(y\) repeated and heads \(V_8,V_9\). The corrected older-donor coefficient of ninth in the third test \(W\) must include the additional \(I\), because ninth's actual \(W\) is not its old base value. Neither of the other two inputs \(X^5,X^2V\), nor the paid vector of input columns, changes by that excess; the driver deficits still use \((y-1)V_i\). The replay builds the four actual rows with this correction. The head column has degree at most three and constant column at most six; the donor columns are at most affine. Subtracting \(\Delta_9/\Delta_8\) times the eighth donor column from the ninth leaves the latter constant, so the determinant has degree at most ten.

At \(0,1,S,L\) the known old normalized heads and zero later taps solve the actual rows. The earlier full affine line at 2 again gives a double determinant factor, since both head and constant columns vanish there. At \(X=y\) there are two independent null vectors of the four-column matrix: the two padded actual earlier rows \((V_8,0,0,1)\), \((V_9,I/\Delta_8,0,1)\). Hence that matrix has rank at most two there, all its 3-by-3 cofactors vanish, and both the determinant and its derivative vanish. The exact common factor removed is
\[
                X(X-1)(X-2)^2(X-S)(X-L)(X-y)^2 .
\]
At the place these are distinct labels apart from the indicated multiplicities, and the remaining degree-at-most-two polynomial has full unit degree and reduces up to a unit to \(X^2+8X+36\).

No physical tenth uses 2 or \(y\), by the [active cap](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-nonzero-marker-must-be-radial/README.md) on both already filled pairs. At each of the four other old labels a unit rank-three minor forces the known zero-tap solution, whose \(V,W,d\) reproduce the original local features; this would duplicate an earlier row. Any other actual tenth clock is integral at an extending place by the residual quadratic's full unit leader. Its residue is 14 or 21. In both cases, with either harmonic order, the three-unknown system has a unit rank-three minor, so the physical head and two taps are integral and reduce to its unique linear solution before testing the original square. The respective reduced square residuals are \(2\) and \(35\) modulo 43, both nonzero. Hence tenth is impossible and the active quadratic case with distinct sixth/seventh is excluded.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
