# Two physical outer receivers exclude the remaining six diffuse contrasts

**Theorem.** In the original real width-25 order-sixteen diffuse many-label chart, six distinct numerical true contrasts are impossible. Here the eighth pure rank is nine, the first reverse seed is zero, the original reverse rank is seven, the quadratic seed has at least fifteen labels, and the extra offseed direction reaches \(J=\{i:d_i=0,\ y_i b_i\ne0\}\) and meets at least two different numerical clocks. The conclusion uses the separately earned [physical reduction](../erk16-many-seed-diffuse-six-saturated/README.md) and [clock-one exclusion](../erk16-many-seed-diffuse-six-endpoint/README.md). It leaves the seven-contrast case open and does not extend to the single-clock offseed charts.

In the remaining six-contrast case \(m=n=15,h=2\), and the literal origin is dead and offseed. The fifteen physical seeds, two blind sites, literal terminal and dead literal origin are four disjoint roles occupying nineteen physical slots. Every true contrast is in \(J\), physically outside those roles. Six distinct numerical contrasts thus use the remaining six slots exactly. In particular there are **exactly six physical contrast sites** and their numerical labels are distinct; no presumption about distinctness was imported. Let \(a\) be the physically latest and \(u\) the physically first such clock in the reflected variable \(Y\). Thus \(a\ne u\); both are nonzero, and \(u\ne1\) because the clock-one factor was excluded.

## 1. Two genuine left and two genuine right conditions

Take the actual cubic base \(Q_0(Y)\) of the fifth fit, made monic, and the true contrast of the earlier diffuse proof. Its genuine reverse primitive through \(L_5=D_5\) gives \(I_{0,a}(YQ_0)=I_{0,a}(Y^2Q_0)=0\) by strictness at the physical last contrast. The source degrees for \(YQ_0,Y^2Q_0\) are at most four and five, and the seed multipliers have degrees at most two and three, so these are exactly the twice-paid original right stops.

For the actual left ports the rank-two fifth seed kernel \(U\) equals the full compensated blind carrier because \(h=2\), as in the [cubic-degree port proof](../erk16-many-seed-diffuse-cubic-base/README.md). The rank-three fit gives a true \(F_4\)-lift \(\mathbf w_0\) of \(Q_0\). For \(M=Y-1,Y(Y-1)\), subtract \(M(Y)\mathbf w_0\) on the seed inputs and compensate the remaining blind inputs by a column in \(U\), allowing a terminal difference annihilated by \(A\). The literal dead origin input is killed by \(Y-1\). The first correction advances from \(F_6\) or lower to \(F_7\), and the second advances from \(F_5\) to \(F_6\); their \(J\)-reads are zero. The scalar primitive for \(MQ_0\) has input degree at most five and its original error is in \(F_6\). Since the physically first true contrast \(u\) has no preceding nonzero contrast input, the two stopped moments are \(I_{u,1}((1-Y)Q_0)=I_{u,1}(Y(1-Y)Q_0)=0\). Equivalently the two weight-\(X\) moments on \([0,d]\), \(d=1-u\ne0\), of the monic reflected cubic \(-Q_0(1-X)\) vanish.

## 2. Both linear coefficient charts and their exceptional set

Write \(Q_0(Y)=Y^3+\alpha Y^2+\beta Y+\gamma\). Solving the two right equations after dividing by the nonzero powers of \(a\) gives
\[
       \beta=-6a(\alpha+a)/5,\qquad
       \gamma=(3\alpha a^2+4a^3)/10 .
 \tag{1}
\]
Substitute (1) into \(-Q_0(1-X)=X^3-(3+\alpha)X^2+(3+2\alpha+\beta)X-(1+\alpha+\beta+\gamma)\). Divide its first and second weight-\(X\) moments up to \(d\) by \(d^2,d^3\), respectively, to obtain the two exactly specified rational polynomial equations
\[
             L_0(a,d)\alpha+M_0(a,d)=0,\qquad
             L_1(a,d)\alpha+M_1(a,d)=0 .
 \tag{2}
\]
All four coefficients are polynomials; their explicit formulas from this integration are in the replay. In particular \(E=(L_0 M_1-L_1 M_0)/d\) is an exact polynomial division and is zero at any candidate. For either chart \(\kappa=L_i\ne0\) use \(\alpha=-M_i/L_i\). The other chart and the exceptional zero leading coefficients are treated below, not discarded as nuisance solutions.

## 3. The actual weighted hull and exact resultant checks

With \(Z_6\) the monic true contrast hull, the scalar contrast moment law through multiplier degree eleven makes \(Z_6Q_0\) orthogonal to degrees zero through five for weight \(Y\) on \([0,1]\). It lies in the span of the monic weight-\(Y\) Jacobi polynomials \(J_6,J_7,J_8,J_9\). It is also divisible by the monic degree-five polynomial \((Y-a)(Y-u)Q_0\), since \(a,u\) are distinct true contrast labels, regardless of possible additional overlaps with roots of \(Q_0\).

In each nonzero chart substitute \(\alpha=-M_i/L_i\) and use the divisor multiplied by \(\kappa\) so it has leading coefficient \(\kappa\) over \(\mathbb Q[a,d]\). Polynomial pseudo-reduction of the four basis columns multiplies each degree-\(n\) remainder by \(\kappa^{n-4}\), nonzero in this chart. The five remainder coefficient rows must have a nontrivial kernel. Each of their five four-by-four minors is divisible by \(\kappa^9\), with exact polynomial divisions checked. This is a nonzero factor at a possible point in the chart. Compute exact resultants in \(d\) of the reduced minors with \(E\). Their degrees in \(a\) are
\[
                 (126,122,118,114,110),\qquad (121,117,113,109,105)
\]
for the \(L_0\) and \(L_1\) charts, respectively. The two monic gcds are \(\rho_0(a)^5,\rho_1(a)^5\) for monic \(\rho_0,\rho_1\) proportional to
\[
 \begin{aligned}
 &72a^5+567a^4-4696a^3+9240a^2-7200a+2000,\\
 &27a^4+54a^3-207a^2+180a-50 .
 \end{aligned}
\]
The exact replay checks the displayed degrees and gcds. A genuine common root in \(d\) makes each resultant vanish even if its degree drops on specialization.

If both leading coefficients in (2) are nonzero, \(a\) would be a common root of \(\rho_0,\rho_1\), which are coprime. If \(L_0=0\), its equation requires \(M_0=0\). Thus \(\operatorname{Res}_d(L_0,M_0)\) vanishes at \(a\), and is coprime to \(\rho_1\); this excludes \(L_0=0,L_1\ne0\). The symmetric exact statement excludes \(L_1=0,L_0\ne0\). If both are zero, both constants in (2) must be zero. The three necessary resultants \(\operatorname{Res}_d(L_0,M_0),\operatorname{Res}_d(L_1,M_1),\operatorname{Res}_d(L_0,L_1)\) have respective degrees \(5,4,3\) and exact gcd one. Thus that exceptional case is impossible as well.

All arithmetic is characteristic-zero polynomial arithmetic. No numerical approximation or specialization of unknown tableau weights is used, and no Lean formalization is claimed.
