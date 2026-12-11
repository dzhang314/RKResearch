# Uniform independent marker with both fresh inlets: exactly-one-middle-pair exit

**Scope.** Retain the full ordinary-image independent fifth endpoint-marker width-nineteen real ERK12 chart, now with the **uniform square** \(v^2=vR(c)\), \(R\in P_3\), and two fresh genuine first-seven inlets. Use the [uniform hull theorem](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-uniform-hull-and-hidden-endpoint/README.md) and the general \(\lambda\)/tail-kernel theorem of the [complete zero-pool exit](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-zero-pool-complete-causal-tail-exit/README.md), the latter being valid independently of the scalar pool branch through its §3.

**Exactly one complete equal-clock pair inside the five middle sites is impossible.** No complete middle pair is already excluded in the both-fresh case by the positive three-step sparse-endpoint argument. Therefore every possible uniform both-fresh tableau must have **exactly two** complete middle active/inactive pairs. The present proof does not exclude that last alternative, nor any other uniform or mixed-pool charts. The unrestricted real ERK12 interval remains **19--20**. Exact arithmetic, not native Lean.

## 1. Uniform cubic from four early active values

In this uniform branch all ten active \(v\)-sites have distinct numerical labels, \(v_i=R(c_i)\ne0\), and all five nondirty nonendpoint inactive sites have distinct labels. Thus the first active half/paired labels \(t,p=2t,r=1-u,q=1-2u\) are pairwise distinct, and \(t,u\ne0\). Normalize \(v\) and \(R\) by the nonzero forward harmonic amplitude so the first reads are
\[
R(t)=t^3,\qquad R(p)=-4t^3.
\]
Let \(k=R(r)\ne0\), so the genuine reflected pair value gives \(R(q)=-4k\). All these are actual uniform active values. Since \(\deg R\le3\), the four distinct reads uniquely determine \(R\) as a cubic polynomial affine in \(k\); lower-degree instances are allowed.

Let \(\Delta=\prod_{i>j}(x_i-x_j)\), with \(x=(t,p,r,q)\), a nonzero Vandermonde product. The Lagrange formula gives the integer polynomial numerator \(\mathscr R(t,u,k,X)=\Delta R(X)\) with coefficients affine in \(k\). This is a guarded scalar normalization; no division by a possibly zero coefficient of \(R\) is used.

In the fresh uniform inlet the exact earlier marker equation says
\[
D_5'(p)R(0)^2=-R(p)\bigl((20-1/t)R(0)+R'(0)\bigr).
\]
This follows from the true fresh harmonic cubic difference and its derivative calibration. The reflected equation is the same for \(R(1-X)\), giving
\[
D_5'(q)R(1)^2=-R(q)\bigl((20-1/u)R(1)-R'(1)\bigr),
\]
using the reflection symmetry of \(D_5'\). These identities are homogeneous in \(R\), so replace it by \(\mathscr R\) and clear \(t,u\). The resulting two genuine integer gates in \(t,u,k\) are
\[
\begin{aligned}
E_f={}&tD'(p)\mathscr R(0)^2+
\mathscr R(p)\bigl((20t-1)\mathscr R(0)+t\mathscr R'(0)\bigr),\\
E_r={}&uD'(q)\mathscr R(1)^2+
\mathscr R(q)\bigl((20u-1)\mathscr R(1)-u\mathscr R'(1)\bigr).
\end{aligned}
\]
Both are quadratic in \(k\), allowing actual leading-degree drops.

Their exact integer resultant in \(k\) has bidegree \((54,42)\). It is exactly divisible by
\[
t^{20}u^8(t+u-1)^4(t+2u-1)^4(2t+u-1)^4(2t+2u-1)^4.
\]
Every factor in this product is nonzero from the two half scales and the four distinct early active labels. The primitive residual gate \(G(t,u)\) has bidegree \((18,18)\) and must vanish on every possible uniform both-fresh tableau, independently of its middle-pair count.

## 2. Exactly-one pair: combine the universal causal tail gate

Under the presently considered exactly-one complete middle-pair chronology, the universal causal theorem allows reflection to orient this pair as the first two middle sites. Its actual clock is \(\lambda=n(t,u)/l(t,u)\), given by the positive paid ratio of two \(J^2\) scalar integrals, with \(l,n>0\) and \(\lambda\ne p\). The universal rank-three tail-kernel proof gives the necessary primitive gate \(T_0(t,u)=0\) of bidegree \((23,18)\), obtained after dividing only the earned nonzero guard factors in its reflected-derivative resultant. These facts do not assume zero \(Bv\)-pools.

The exact integer resultant \(\operatorname{Res}_u(G,T_0)\) has degree 738 in \(t\). Its primitive polynomial is **irreducible** over \(\mathbb Q\), as verified by the replay using full-degree squarefree partitions modulo 17, 23 and 31, the Rabin tests of each finite-field factor, and intersection of all possible characteristic-zero factor degrees. The intersection consists only of \(0,738\). Thus any actual \(t\) must belong to that algebraic field.

Use the good place at prime 43 with simple residue \(t=11\). The two bivariate gates \(G,T_0\) retain full degree 18 in \(u\) at this residue and have common gcd \(u-2\). Therefore any actual \(u\) is algebraic and integral at a place extending this one, with forced residue 2. At these residues both original marker polynomials \(E_f,E_r\) retain degree two in \(k\), and their common gcd is \(k-37\). The same integrality argument applies to the actual \(k\), whose forced residue is 37. The numerator polynomial \(\mathscr R\) then reduces to \([38,15,31,31]\) (ascending coefficients). The actual \(l\) is a unit there, and \(\lambda=n/l\) has residue 35.

## 3. The actual inactive hull forces a singular matrix, contradicted at the good place

A double label in the uniform chart necessarily has one active and one inactive peer, because the active and inactive labels are each separately distinct. Thus the actual five-label inactive hull \(H_5\) includes the two paired first-inlet labels \(p,q\) and the complete middle pair label \(\lambda\). All three are distinct and nonfixed. Write
\[
H_5=(X-p)(X-q)(X-\lambda)Q_2(X)
\]
with a monic quadratic \(Q_2\).

By the established weighted inactive Cauchy theorem, there is a nonzero scalar \(\sigma\) such that
\[
R H_5\equiv-\sigma K\pmod D,\qquad
K=42X^2(1-X)^2D'(X),\quad D=D_5 .
\]
Put \(J_3=(X-p)(X-q)(lX-n)\), clearing the already nonzero \(\lambda\) denominator. With \(\mathscr R=\Delta R\), the congruence implies a nontrivial linear dependence, modulo \(D\), of the four polynomial columns
\[
\mathscr R J_3,\quad X\mathscr R J_3,\quad
X^2\mathscr R J_3,\quad K .
\]
Indeed the three coefficients of \(Q_2\) (including its unit leading coefficient) and the scalar \(\Delta l\sigma\) give their actual nonzero relation. Thus their coefficient matrix in the five-dimensional residue space modulo \(D\) must have rank at most three in characteristic zero. This is a necessary polynomial-minor condition on the already reconstructed \(t,u,k\); it does not presume any integrality of the unknown quadratic coefficients.

At the specified good place \(D\) retains degree five and is squarefree. The coefficient matrix of these four columns in ascending residue-power order is exactly
\[
\begin{pmatrix}
14&27&20&4\\
39&33&14&17\\
3&11&25&11\\
8&30&31&30\\
38&17&8&28
\end{pmatrix}
\quad\pmod{43}.
\]
It has rank four. Since all the matrix coefficients and the leading divisor of the residue computation are integral with unit leading divisor at this place, a nonzero four-by-four minor in reduction contradicts the necessary characteristic-zero dependence. This rejects every possible algebraic lift of the irreducible degree-738 factor, completing the exactly-one-pair exclusion.

The earlier both-fresh positive three-step theorem already rules out zero complete pairs in the middle. There are only two active sites of this uniform chart in the middle (eight of the ten active sites are in the two fresh inlets), so there can be at most two complete active/inactive pairs there. Hence exactly two such pairs are now necessary.

## Replay

The exact standalone replay reconstructs the universal tail gate from its paid integral formula rather than merely trusting a numerical resultant. It then checks the two uniform derivative gates, the guarded resultants, degree-738 irreducibility, and the good-place inactive matrix rank. Read-only Dot cloud cold runtime 18.466s, exit 0.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
