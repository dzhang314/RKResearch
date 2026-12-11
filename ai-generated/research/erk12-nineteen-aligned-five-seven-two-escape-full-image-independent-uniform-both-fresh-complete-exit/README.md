# Uniform independent marker, both fresh and two complete middle pairs: full both-fresh exit

**Scope.** Retain the real width-nineteen full ordinary-image independent fifth endpoint-marker chart with uniform square \(v^2=vR(c)\), \(\deg R\le3\), and both genuine first-seven inlets fresh. The earlier [uniform exactly-one-pair exit](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-uniform-both-fresh-one-pair-exit/README.md) and positive three-step theorem have already excluded zero or one complete middle pair. The two active sites remaining in the middle must therefore each be paired with an inactive site.

**The entire uniform both-fresh chart is now excluded.** The proof below treats its last two-middle-pair alternative, allowing lower-degree \(R\) and without presupposing nonsingularity of any middle matrix. Other uniform chronologies with one or both repeated inlets, and mixed nonzero scalar pools, remain separate. The unrestricted real ERK12 interval remains **19--20**. Exact arithmetic, not native Lean.

## 1. Common active and inactive middle hull gives a simple polynomial span necessity

Use the exact [uniform hull recovery and Cauchy identity](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-uniform-hull-and-hidden-endpoint/README.md). Write \(H_{10}=H_A H_M\) for the monic active hull with its eight distinct early active labels and the two middle active labels. The monic inactive hull \(H_5\) has five distinct roots. The two initial paired clocks \(p=2t,q=1-2u\) are inactive as well as active, and are different from both complete middle pair labels. Since in this subchart both middle active labels have an inactive peer in the middle, \(H_M\) divides \(H_5\). Thus
\[
H_5=J_2 H_M (X-\eta),\qquad J_2=(X-p)(X-q)
\]
for the one remaining inactive label \(\eta\). This does not require that \(\eta\) be disjoint from the early active labels; they may share a physical inactive peer.

Normalize \(R(t)=t^3,\ R(p)=-4t^3\), and let \(k=R(r)\ne0\) at the reflected half \(r=1-u\), \(R(q)=-4k\). The forward and reflected harmonic polynomials are \(F=X^2(p-X)\) and \(K G\), where \(G=(1-X)^2(X-q)\), \(K=k/u^3\ne0\). The three early harmonic labels of the forward inlet are exactly the distinct roots of the cubic \(R-F\): it vanishes there and cannot be identically zero because \(R(p)\ne0=F(p)\). Let \(a_f\ne0\) be its leading coefficient. Likewise the three reflected early harmonic labels are the distinct roots of the cubic \(R-KG\), with leading coefficient \(a_r\ne0\). Together with their two first paired labels, all eight early active numerical labels are distinct by uniformity. Thus the monic early active hull is
\[
H_A=\frac{J_2 (R-F)(R-KG)}{a_f a_r}.
\]

The exact Cauchy identity from the uniform hull theorem gives, for nonzero weighted residue constants \(\tau,\sigma\),
\[
R\mathcal B=\frac{\tau}{H_{10}}+\frac{\sigma}{D H_5}
=\frac{\tau D H_5+\sigma H_{10}}{D H_5 H_{10}}.
\]
Here \(\mathcal B\) is the ordinary difference from the fixed Lobatto measure and \(D=D_5\). The numerator is divisible by \(R\), since \(R\) has no common root with the hulls or \(D\); its degree is at most \(r_0+7\), where \(r_0=\deg R\in\{1,2,3\}\), by the exact ordinary moments at infinity. Factor out the degree-four monic factor \(H_M J_2\), which is coprime to \(R\). The remaining bracket is therefore divisible by \(R\) and has degree at most \(r_0+3\). Multiplying by the nonzero scalar \(a_f a_r/\sigma\), this gives a true identity
\[
(R-F)(R-KG)+\Lambda D(X)(X-\eta)=R\,Q_3
\]
for some cubic-or-lower \(Q_3\) and some \(\Lambda\ne0\). Expanding the first term, and dividing by \(K\ne0\), proves the **polynomial span requirement**
\[
\boxed{B:=FG\in R P_3+D P_1.}                            \tag{1}
\]
The degree cap is important here: (1) holds even if the actual \(R\) has degree one or two. No generic cubic-leader or quotient division is required.

The seven polynomials
\[
R,\ XR,\ X^2R,\ X^3R,\ D,\ XD,\ B
\]
all have degree at most six. Consequently their seven-by-seven coefficient matrix in \(P_6\) must have determinant zero.

## 2. Exact determinant and fresh derivative gates

The four early distinct active reads \(R(t)=t^3,R(p)=-4t^3,R(r)=k,R(q)=-4k\) give exactly the same integer numerator \(\mathscr R=\Delta R\) affine in \(k\) by the Vandermonde-scaled Lagrange interpolation of the [uniform one-pair packet](../erk12-nineteen-aligned-five-seven-two-escape-full-image-independent-uniform-both-fresh-one-pair-exit/README.md). The Vandermonde factor \(\Delta\ne0\). Replace \(R\) by \(\mathscr R\) in the four columns of (1), without changing singularity. Let \(J(t,u,k)\) be this integer determinant. It has multidegree \((25,21,4)\), and after dividing the nonzero factor \(t^4\) and integer content the residual gate \(J_0\) has multidegree \((21,21,4)\).

The two true fresh uniform derivative equations give the same integer gates
\[
\begin{aligned}
E_f={}&tD'(p)\mathscr R(0)^2+
\mathscr R(p)\bigl((20t-1)\mathscr R(0)+t\mathscr R'(0)\bigr),\\
E_r={}&uD'(q)\mathscr R(1)^2+
\mathscr R(q)\bigl((20u-1)\mathscr R(1)-u\mathscr R'(1)\bigr).
\end{aligned}
\]
They both vanish. Strip \(t^7\) from \(E_f\) and \(t^2u^2\) from \(E_r\), giving the primitive quadratics \(A_0,A_1\) of multidegrees \((10,10,2),(10,13,2)\).

Put
\[
\mathcal C=(t+u-1)(t+2u-1)(2t+u-1)(2t+2u-1).
\]
These cross differences are all nonzero because the four initial active labels are pairwise distinct; \(t,u\) also are nonzero. The following are exact polynomial guard quotients of ordinary integer resultants, with the integer contents removed:
\[
\begin{aligned}
G_0&=\operatorname{pp}\frac{\operatorname{Res}_k(E_f,E_r)}
 {t^{20}u^8\mathcal C^4},\\
H_f&=\operatorname{pp}\frac{\operatorname{Res}_k(A_0,J_0)}
 {t^4u^8\mathcal C^8},\\
H_r&=\operatorname{pp}\frac{\operatorname{Res}_k(A_1,J_0)}
 {t^{16}u^8\mathcal C^8}.
\end{aligned}
\]
Their bidegrees are \((18,18),(38,26),(26,38)\). The replay verifies the exact divisions, that \(G_0\) is symmetric in \(t,u\), and that \(H_r\) equals \(H_f(u,t)\) up to sign. Every actual point has all three gates zero. This uses only the implication from an actual common root to specialization of a formal resultant, valid regardless of leading-degree drops.

## 3. Symmetric elimination and its entire degree-176 field

If \(t=u\), then the nonzero diagonal polynomials \(G_0(t,t)\) and \(H_f(t,t)\) have degrees 32 and 52 and exact constant gcd. Thus equal half scales are excluded.

For \(t\ne u\), form the symmetric polynomials
\[
S=H_f(t,u)+H_f(u,t),\qquad A=\frac{H_f(t,u)-H_f(u,t)}{t-u}.
\]
Both vanish; the quotient is exact and the divisor nonzero here. Set \(s=t+u,\ z=tu\). Converting \(G_0,S,A\) using \(t^j+u^j=s(t^{j-1}+u^{j-1})-z(t^{j-2}+u^{j-2})\) gives integer polynomials of bidegrees \((18,14),(36,23),(35,22)\) in \(s,z\).

The exact two integer resultants \(\operatorname{Res}_z(G_0,S)\) and \(\operatorname{Res}_z(G_0,A)\) have degrees 624 and 606. Their exact polynomial gcd, up to integer content, is
\[
(2s-1)^{20}P_{176}(s)
\]
where \(P_{176}\) is irreducible of degree 176. The first factor is an earned guard: \(2s=1\) would give \(p=2t=1-2u=q\), contradicting distinct active labels. Irreducibility of \(P_{176}\) is verified by full-degree squarefree partitions modulo 13,17,19, the individual Rabin tests and the intersection of possible integral factor degrees, which is \(\{0,176\}\).

Use prime 37 and its simple root \(s=22\) of this irreducible field. The three bivariate polynomials \(G_0,S,A\) retain full degrees 14,23,22 in \(z\) at that residue, with exact common gcd \(z-21\). Hence any actual \(z\) is algebraic and integral at an extended place, with residue 21. The half scales \(t,u\) solve the monic equation \(X^2-sX+z=0\); its reduction is \((X-21)(X-1)\), with distinct simple roots. Thus every actual place extension has one of the two ordered half-scale residue pairs \((21,1),(1,21)\), both of which will be tested.

At either pair, the two original marker quadratics \(E_f,E_r\) retain full degree two in \(k\). Their gcd with the original determinant \(J\) is linear: \(k-29\) at \((21,1)\) and \(k-31\) at \((1,21)\). Therefore \(k\) is algebraic and integral with these forced residues. The four initial active labels remain distinct and the Vandermonde factor is a unit at either pair, so the normalized actual polynomial \(R=\mathscr R/\Delta\) has its known integral reduction. No unknown hull coefficient has been assumed integral without this step.

## 4. The ordinary inactive Cauchy condition excludes both orientations

The uniform inactive theorem states that, with \(D=D_5\),
\[
Z\equiv42X^2(1-X)^2D'R^{-1}\pmod D,\qquad H_5=D/132-\sigma Z.
\]
The inverse exists in the actual field because \(R,D\) are coprime. The clock \(p\) is inactive and \(D(p)\ne0\), so \(Z(p)\ne0\) and \(\sigma=D(p)/(132 Z(p))\). Thus the inactive hull is uniquely determined by \(R,p\).

Both good-place orientations have unit leading divisor \(D\), squarefree reduction, coprime reduced \(R,D\), and nonzero \(D(p),D(q),Z(p)\). Hence every division in this uniquely determined \(H_5\) calculation is integral at the chosen place, and the required actual relation \(H_5(q)=0\) must hold on reduction. But the exact reductions, in ascending coefficient order, are:

| \(t,u,k\) modulo 37 | \(R\) | \(H_5\) | \(H_5(q)\) |
|---|---|---|---:|
| \(21,1,29\) | \([29,36,17,15]\) | \([24,1,24,24,5,1]\) | 27 |
| \(1,21,31\) | \([11,19,20,25]\) | \([25,23,10,34,18,1]\) | 21 |

Both residuals are nonzero. This contradicts that \(q\) is the actual first reflected paired inactive clock. Both ordered residue possibilities are covered, so this rejects the entire characteristic-zero degree-176 field, not merely one ordered specialization.

We have thus excluded the uniform two-complete-middle-pair both-fresh subchart. Together with the separate zero/one-pair causal exclusions, this exhausts the uniform independent-marker case with both fresh inlets. The argument does not assert anything about the remaining uniform repeated-inlet chronologies or mixed nonzero pools.

## Replay

The standalone exact FLINT replay verifies the polynomial span determinant, guard-divided resultants, symmetry, diagonal gcd, exact symmetric degree-176 gcd and irreducibility, and the two ordered good-place inactive hull calculations. Read-only Dot cloud cold runtime 21.038s, exit 0.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python replay.py | diff -u replay.expected.txt -
