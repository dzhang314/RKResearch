# Both fresh extremal pairs: explicit supported curves and equal-half-scale exclusion

**Scope.** Retain the full ordinary-image independent fifth endpoint-marker real width-nineteen ERK12 chart with both genuine first-seven inlets fresh and both extremal middle pairs present. We reduce both pairs to two copies of the same explicit bivariate polynomial curve, with a three-equation cross condition, and exclude equal half scales \(t=u\). No pool assumption or rank premise on \(G_A\) is required. The remaining both-fresh rank-four mixed cases have **distinct** half scales and both extremal pairs. The unrestricted real ERK12 interval remains **19–20**. Exact written proof and arithmetic replay, not native Lean.

## 1. A supported pair row is determined by its half scale and clock

In one orientation, let \(t\ne0\) be the fresh half scale, \(p=2t\), \(\lambda\) the first middle pair clock, and \(f=X^2(X-p)^2\) the true grade-four seed model. Choose a genuine nonzero opposite grade-five model supported on those first two middle positions, and let \(\eta=\mathbf d^{\mathsf T}B_J\) be its row on the forward anchored basis. Here \(B_J(i,j)=i!j!/(i+j+2)!\) and \(\mathbf d\) is the supported model's coefficient column. The same original paired recurrence as in the [fresh first-pair proof](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-one-repeat-rank-three-complete-exit/README.md) holds:
\[
 (j+1)\eta_j=\lambda j\eta_{j-1}+\gamma\,j(2t)^{j-1}\quad(2\le j\le5),
 \qquad
 \eta Q_\lambda=\gamma(1-\rho),
\]
where the first-column vector is \(Q_\lambda=(2-40\lambda,360\lambda,-1200\lambda,1650\lambda,-792\lambda)^{\mathsf T}\) and \(\rho\ne0\) is the genuine fresh derivative parameter. The recurrence expresses \(\eta_j=x X_j+\gamma Y_j\), \(x=\eta_1\), with
\[
 X_j=2\lambda^{j-1}/(j+1),\qquad
 Y_j=\sum_{k=2}^j \lambda^{j-k}k(2t)^{k-1}/(j+1).
\]
The original grade-five input \((C_M-\lambda I)f\) vanishes at the first middle site, so its first advance vanishes on the two sites supporting \(\mathbf d\). Thus \(\eta(h)=0\) for \(h=(X-\lambda)f\).

The actual \(\lambda\) is nonzero. When \(\lambda=0\), the row \(X_j\) vanishes on \(h=X^3(X-p)^2\), whereas the \(Y_j\) row gives \(p^4(3/4-8/5+5/6)=-p^4/60\ne0\). This would force \(\gamma=0\), and the first-column equation gives \(x=0\), a contradiction. When \(\lambda\ne0\), the \(X_j\) row evaluates \(h\) as \(2J h(\lambda)/\lambda^2\), which is strictly negative: \(f\ge0\) on the real line, and the signed integral of \((X-\lambda)f\) from 0 to \(\lambda\) is negative in either orientation. Hence \((x,\gamma)\) is proportional to \((-Y(h),X(h))\).

Normalize by this proportionality and the common nonzero factor \(t^4\), and put \(a=\lambda/t\ne0\). Direct evaluation now gives \(\eta_j=t^{j-1}U_j(a)\), with
\[
\begin{aligned}
 U_1&=2(a-1)(a^2-2a-2)/15, &
 U_2&=4a(3a^2-10a+2)/45,\\
 U_3&=4a^2(2a-7)/15, &
 U_4&=16a^2(a-4)/15, &
 U_5&=16a^2(a-5)/9 .
\end{aligned}
\]
In the same scale \(\gamma=-a^2((a-3)^2+1)/15\ne0\). The first-column equation recovers \(\rho=R/\gamma\), with \(R=\gamma-\eta Q_\lambda\). The replay checks each normalized polynomial directly from the recurrence.

The genuine quartic early fresh hull can therefore be scaled without denominators. Put
\[
 h_R=R(20t-2)-\gamma tD_5'(2t),\quad
 k_R=(R(R-\gamma)+2h_R\gamma)/4,\quad
 H_*=(X-t)(X-2t)(k_R X^2-t h_R\gamma X+R\gamma t^2).
\]
This is the true monic early hull times \(\gamma^2\rho k\ne0\), with \(k=1/(zy)\) for its two other nonzero normalized fresh harmonic clocks. In particular its quadratic constant is exactly \(R\gamma t^2\). Use the genuine [scalar hull and clock relation](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-middle-clock-recovery/README.md) to form \(F=H_*+H_*(0)D_5\) and \(F_C=XH_*\), both grade at most five. The actual input \(F_C-\lambda F\) has first middle read zero. Its strict advance vanishes on the supported two sites. Thus \(\eta(F_C-\lambda F)=0\). Taking primitive integer content and removing the earned exact factor \(t^4a^2\) produces a bivariate polynomial \(U(t,a)=0\) of degree \((10,10)\). The same equation holds for \((u,b)\) in the opposite orientation, where \(b=\nu/u\) is its normalized own pair clock.

## 2. The disjoint-support cross pairing is singular in both half scales

The two supported columns in §1 are on disjoint pairs. Their genuine ordinary, once-advanced and marked pairings vanish; strict advance from the last pair cannot meet the first pair. Outside-middle products vanish by the actual prefix/suffix zeros. Write \(\eta_f=\eta(t,a)\) and \(\eta_r=\eta(u,b)\) for their rows in the two orientations. The anchored \(B_J\) is symmetric, \(B_C=B_JD_*\) and \(B_0=D_*B_J+B_JD_*\) with \(D_*=\operatorname{diag}(2,3,4,5,6)\). Hence, with \(L=\eta_f B_J^{-1}\eta_r^{\mathsf T}\), the two additional cross equations have left sides
\[
 \eta_f D_*B_J^{-1}\eta_r^{\mathsf T}=(2+t\partial_t)L,\qquad
 \eta_f B_J^{-1}D_*\eta_r^{\mathsf T}=(2+u\partial_u)L .
\]
The identities use exactly the powers \(t^{j-1}\), \(u^{j-1}\) in those rows, with the normalized clocks \(a,b\) fixed in differentiation. Since \(t,u\ne0\), the necessary system is
\[
 U(t,a)=U(u,b)=0,\qquad L=L_t=L_u=0.
\]
The primitive cross polynomial \(L\) has multidegree \((4,4,3,3)\).

## 3. Exact equal-half-scale exclusion

Assume \(t=u\). First, if \(a=b\), the exact \(a\)-resultants of the three resulting two-variable equations from \(L,L_t,U\) have \(t\)-degrees \(54,96,86\) and common gcd one. Hence no diagonal normalized pair is possible.

For \(a\ne b\), put \(S=a+b\) and \(P=ab\). On \(t=u\), \(L=W(t,S,P)\) is symmetric, and \(W_t\) is the sum of its two half-scale partial derivatives before specialization. The difference of those derivatives is alternating in \(a,b\); divide the earned nonzero \(a-b\) exactly to obtain the third symmetric polynomial \(Y(t,S,P)\). Thus \(W,W_t,Y\) vanish, with respective multidegrees \((8,3,3),(7,3,3),(6,2,2)\). Further, \(U(t,X)\) is divisible by \(X^2-SX+P\), since it vanishes at the two distinct actual normalized clocks. In particular its constant remainder coefficient \(U_0(t,S,P)\) is zero. This necessity does not divide by any coefficient of the fresh curve.

The three pairwise \(P\)-resultants of \(W,W_t,Y\) have exact degrees \((36,9),(28,6),(26,6)\) in \(t,S\). Their three pairwise \(S\)-resultants have exact \(t\)-degrees \(436,418,296\), with common primitive gcd \(t^6P_{12}^2P_{60}\). The factor \(t\) is already excluded. The two remaining factors are irreducible by the full-degree squarefree residue partitions and Rabin checks in the replay.

Both irreducible fields admit the good place above 13 at their simple root \(t=7\). The first two original \(S\)-projections there retain full degrees 9 and 6; their common gcd is \(S-5\). The third projection vanishes identically at this residue, and is not divided out. Thus \(S\) is integral at an extended place with residue 5. But the genuine additional projection \(\operatorname{Res}_P(W,U_0)\), which retains degree 27 in \(S\), is coprime to that linear factor. This is a contradiction without assuming that \(P\) is integral.

Thus equal half scales are excluded, independently of the pool branch. The normalized curves and three cross equations for distinct half scales are a necessary system, not yet an exclusion of the remaining both-extremal chart.

## Replay

The replay checks the normalized recurrence, exact hull scaling, both equal-half-scale resultants and degree/irreducibility guards. It uses Python and python-flint. Measured cold exact replay: 1.349 s, exit zero.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
