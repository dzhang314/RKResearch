# The saturated monochromatic fit cannot have root one

**Theorem.** In the real 25-stage order-sixteen [monochromatic remainder with an effective quartic](../erk16-many-seed-monochrome-exact-quartic/README.md), suppose there are six numerical contrast labels. Then \(Q(1)\ne0\). In particular the literal origin cannot be a quadratic-seed site or a live site of the extra offseed restriction. The argument does not exclude an origin that is itself a true contrast.

## 1. Earn the scalar equations and factor the endpoint

The original physical census is saturated: fifteen singleton seed sites, \(h+|M|=3\) other designated sites, six physical contrasts at distinct clocks, and the literal terminal. If the literal origin is a seed, the unmarked \(Q_0\) is zero at \(1\) by its actual \(F_5\)-lift. If the origin belongs to \(M\), its clock is the unique extra clock \(\eta=1\), and \(Q=(Y-\eta)Q_0\) is again zero there. These are conclusions about the original stages, not merely the existence of clocks with numerical value \(1\).

As in the [actual mask proof](../erk16-many-seed-monochrome-exact-quartic/README.md), \(a\) is the latest contrast, \(b\) the latest different contrast, and \(u\) the earliest contrast different from \(1\). Put \(d=1-u\) and let \(Z_6\) be the monic hull of the six true numerical contrast labels. The earned equations are
\[
\begin{aligned}
 I_{0,a}(YQ)&=I_{0,a}(Y^2Q)=I_{0,b}(Y(Y-a)Q)=0,\\
 I_{u,1}((1-Y)Q)&=I_{u,1}(Y(1-Y)Q)=0,\\
 I_{0,1}(YQZ_6Y^j)&=0\qquad(0\le j\le4).
\end{aligned}
\tag{1}
\]
They require only the actual forward masks of degree two, reverse masks of degree one, and global scalar multipliers through degree ten. In particular \(a,b\ne0,\ a\ne b,\ a\ne u,\ d\ne0\). There is no extra reverse degree-two stop.

Normalize \(Q\) to be monic, and suppose \(Q(1)=0\). In the reflected coordinate \(X=1-Y\), write
\[
 Q(1-X)=X\bigl(X^3+\alpha X^2+\beta X+\gamma\bigr).
\tag{2}
\]
The two left equations become the moments of the cubic in parentheses against \(X^2,X^3\) on \([0,d]\). Since \(d\ne0\), they determine
\[
 \beta=-\frac{10d^2}{7}-\frac{4d}{3}\alpha,\qquad
 \gamma=\frac{4d^3}{7}+\frac{2d^2}{5}\alpha.
\tag{3}
\]
Consequently \(Q=(1-Y)(B+\alpha W)\), where
\[
 B\coloneqq(1-Y)^3-\frac{10d^2}{7}(1-Y)+\frac{4d^3}{7},
 \qquad
 W\coloneqq(1-Y)^2-\frac{4d}{3}(1-Y)+\frac{2d^2}{5}.
\tag{4}
\]
The first two right equations in (1) say \(L_j\alpha+M_j=0\) for \(j=0,1\), where \(L_j\) and \(M_j\) are the moments of \(W,B\) respectively against \(Y^{j+1}(1-Y)\) on \([0,a]\), divided by \(a^{j+2}\). The divisions are polynomial. The compatibility polynomial is
\[
 E\coloneqq (L_0M_1-L_1M_0)/a.
\tag{5}
\]
This too is a polynomial by exact division, and is zero at the actual \(a\ne0\).

## 2. Two exact projective tests on each nonzero chart

Fix either nonzero chart \(k=L_i\ne0,\ m=M_i\), and put
\[
 R\coloneqq kB-mW,\qquad Q^*\coloneqq(1-Y)R .
\tag{6}
\]
At the actual clocks, \(Q^*=kQ\). The last line of (1) therefore makes \(Z_6R\) a nonzero element of the span of the monic Jacobi polynomials \(J_5,\ldots,J_9\) for weight \(Y(1-Y)\) on \([0,1]\). The first five moment equations have rank five, since the rational Gram matrix through degree four is positive definite. The degree-nine polynomial \(Z_6R\) is divisible by \(H=-(Y-a)(Y-u)R\) with leading coefficient \(k\); it also vanishes at \(b\).

Form the five-by-five matrix of the \(J_j\) remainders after pseudo-division by \(H\). The true candidate gives a nonzero vector in its kernel, so its determinant is zero. Replacing the constant-coefficient row with the evaluations \(J_j(b)\) preserves this nonzero kernel vector; hence that replacement determinant is also zero. Expanding it along the replaced row gives a cofactor polynomial \(S\) in the putative value of \(b\). The omitted cofactor signs are one common sign, not relative signs. The exact replay removes only common factors dividing powers of \(k\) from the determinant and cofactor coefficients, so these vanishings survive.

The last stopped right moment in (1) supplies a second polynomial in \(b\):
\[
 P(Y)\coloneqq \frac{I_{0,Y}(X(X-a)Q^*(X))}{Y^2(Y-a)^2}
 \quad\text{at }E=0.
\tag{7}
\]
The anchored primitive vanishes to order at least two at zero. At \(a\) its value is a combination of the two right equations and its derivative is zero. Equivalently, monic division by \(Y^2(Y-a)^2\) has a remainder divisible by \(E\) as a polynomial in \(a,d,Y\), checked in the replay. Thus (7) is an actual equality at the candidate; \(b\) is distinct from zero and \(a\). The replay forms the cubic quotient \(P\), of leading coefficient \(k/7\), and uses the \(Y\)-resultant of \(P\) with the pseudo-remainder of \(S\) modulo \(P\). This resultant must vanish. Pseudo-division only multiplies the true remainder by powers of \(k/7\), which is nonzero.

Project these two necessary equations with \(E\) by fixed-degree \(d\)-resultants. The calculations below are exact over the rationals. When a specialization drops leading degree, a finite common root still forces the fixed-degree determinant to vanish.
\[
\begin{array}{c|r|r|c}
 k &\text{determinant projection degree}&
 \text{cofactor projection degree}&
 \text{monic gcd}\\ \hline
 L_0&200&924&\operatorname{monic}(\rho_0)^5\\
 L_1&195&891&\operatorname{monic}(\rho_1)^5
\end{array}
\]
Here
\[
\begin{aligned}
 \rho_0={}&1080a^9-17487a^8+109216a^7-320412a^6+305280a^5
           +394840a^4-1174560a^3+1069200a^2-432000a+64800,\\
 \rho_1={}&540a^8-7560a^7+42786a^6-129636a^5+228549a^4
           -239960a^3+146880a^2-48000a+6400 .
\end{aligned}
\]

## 3. Join the coefficient-zero cases

The replay checks three remaining possibilities without making any generic specialization assumptions. If both \(L_i\) are nonzero then both \(\rho_i(a)\) must vanish, but they are coprime. If exactly one \(L_i\) is zero then its \(M_i\) is zero too; their projected resultant is coprime to the opposite chart's \(\rho\). If both \(L_i\) vanish then both \(M_i\) vanish, and the three necessary projections of \((L_0,M_0)\), \((L_1,M_1)\), and \((L_0,L_1)\) have joint gcd one. This exhausts the cases and rules out \(Q(1)=0\).

Run the standalone exact check with `python -B replay.py` and python-flint 0.9.0. No native Lean result or unconditional stage floor is asserted here.
