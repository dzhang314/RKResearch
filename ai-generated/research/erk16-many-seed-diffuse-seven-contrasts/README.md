# Seven contrasts are impossible in the diffuse many-label ERK16 chart

**Theorem.** Let an original real strictly explicit 25-stage tableau have ordinary rooted order sixteen, \(f_8=9\), zero first reverse seed, and \(L_6=E_8^\perp\) of rank seven. Suppose the actual quadratic reverse seed has \(n\ge15\) numerical labels and the extra annihilator row has offseed support at at least two distinct clocks, with a nonzero restriction to \(J=\{i:d_i=0,\ y_i b_i\ne0\}\). Then seven numerical contrast labels are impossible. Together with the separate smaller-contrast results, this closes the diffuse many-label chart. It does not close the single-clock extra direction or give a larger unconditional stage floor.

Use the [diffuse rank and count reduction](../erk16-many-seed-diffuse-fifth-fit/README.md), the [cubic base theorem](../erk16-many-seed-diffuse-cubic-base/README.md), the [five-contrast exclusion](../erk16-many-seed-diffuse-five-cubic-contrasts/README.md) and the [saturated six-contrast result](../erk16-many-seed-diffuse-six-saturated/README.md). They give \(m=n=15,h=2\), an actual nonzero cubic base \(Q_0\) of the true rank-three fifth fit, and the genuine contrast \(\mathbf V=Y\mathbf b\odot Q_0(\mathbf y)-\mathbf d\odot YB_0(\mathbf y)\) supported on \(J\). Its ordinary contrast moments against multipliers through degree eleven are \(I_{0,1}(YQ_0P)\).

## 1. Physical saturation and the actual two-sided ports

For seven numerical contrasts the disjoint physical roles are fifteen seeds, two compensated blind sites, at least seven true contrast sites and the literal terminal. They exhaust all 25 positions. Thus the seven true contrasts are physically and numerically distinct; the original origin is a true seed or a true contrast. In the former case \(Q_0(1)=0\) by its pure lift at the origin. In the latter \(Q_0(1)\ne0\), and the unique true contrast at numerical label 1 is the actual first physical stage.

Let \(a,b\) be the latest and second-latest true physical contrast clocks, and \(u\) the first true contrast at a reflected clock \(u\ne1\). They are physically distinct, have distinct numerical clocks, and avoid 0 and 1. The right scalar inputs of degrees at most five, and seed inputs with multipliers of degrees at most three, have their errors in \(L_5=D_5\). Consequently the true right ports give
\[
 I_{0,a}(YQ_0)=I_{0,a}(Y^2Q_0)=I_{0,b}(Y(Y-a)Q_0)=0 .
 \tag{1}
\]
The last mask kills the only later true label \(a\). The compensated blind carrier is the rank-two pure fifth seed kernel since \(h=2\). The actual \(F_4\)-lift of \(Q_0\), multiplied by \(Y-1\) or \(Y(Y-1)\), lies in \(F_6\) or earlier. Its advance and the compensated blind correction vanish on \(J\) through \(F_7\); the scalar primitive for those masks has input degree at most five. At \(u\) the earlier possible true contrast at 1 is killed. This earns \(I_{u,1}((1-Y)Q_0)=I_{u,1}(Y(1-Y)Q_0)=0\), exactly as in the [paid two-sided six-contrast proof](../erk16-many-seed-diffuse-six-dead-origin/README.md). In particular none of these ports presumes an increase of the pure budget past grade seven.

Write \(Q_0=Y^3+\alpha Y^2+\beta Y+\gamma\) after normalization and \(d=1-u\ne0\). The first two right stops give
\[
 \beta=-6a(\alpha+a)/5,\qquad
 \gamma=(3\alpha a^2+4a^3)/10 .
\]
After reflecting the monic cubic to \(-Q_0(1-X)\), the two left stops divided by \(d^2,d^3\) are \(L_i(a,d)\alpha+M_i(a,d)=0\), \(i=0,1\). The exact polynomial formulas are those of the two-sided proof and are recomputed in the replay. Hence \(E=(L_0M_1-L_1M_0)/d=0\), with exact polynomial division. In a nonzero chart \(k=L_i\ne0\), put \(Q^*=kQ_0\) as given by \(\alpha=-M_i/L_i\); it is polynomial in \(a,d,Y\), with leading \(Y\)-coefficient \(k\). The third right stop in (1) is a zero of the actual quadratic
\[
                    P(Y)=I_{0,Y}\bigl(X(X-a)Q^*(X)\bigr)/
                                [Y^2(Y-a)^2]
 \tag{2}
\]
at \(Y=b\). The division is exact for all \(a,d\): the primitive vanishes to second order at 0 and at \(a\) by the paid right moments and the factor \(Y-a\) in the integrand. At the actual \(b\), the removed factors are nonzero. The leading coefficient of \(P\) is \(k/6\).

## 2. Two beta hull systems

Let \(Z_7\) be the monic numerical contrast hull. The product \(Z_7Q_0\) is divisible by \(Y-1\) in either origin case, and its quotient \(T\) has degree nine. The paid moments with multipliers \(Z_7Y^j\), \(j=0,\ldots,4\), place \(T\) in the five-dimensional span of the monic beta Jacobi polynomials \(B_5,\ldots,B_9\) (weight \(Y(1-Y)\)). The replay constructs these by Rodrigues and verifies their exact defining moments. Since \(b\ne1\) is a true contrast, \(T(b)=0\).

* If the origin is seed, the equation \(Q^*(1)=0\) holds, and \(T\) is divisible by the monic quartic \((Y-a)(Y-u)\operatorname{quo}_Y(Q_0,Y-1)\). Form the four rows of coefficient remainders of the five beta basis polynomials. Appending the row of evaluations at \(b\) must make a singular matrix. Its determinant as a polynomial in the last evaluation coordinate is a beta combination \(S(Y)\) with coefficients the four-by-four cofactors. Thus \(S(b)=0\), also if all those cofactors are zero.
* If the origin is contrast, \(T\) is divisible by the monic quintic \((Y-a)(Y-u)Q_0(Y)\), since the factor \(Y-1\) was contributed by \(Z_7\) at a clock distinct from \(a,u\). The five remainder rows are singular. Moreover each of the five matrices obtained by replacing one remainder row by the evaluations at \(b\) is singular. Expanding that row, again each of the resulting cofactor polynomials \(S(Y)\) satisfies \(S(b)=0\). These tests remain necessary if the original remainder matrix has larger kernel.

The proof does not require coprimality of \(Q_0\) and the contrast hull: every factor comes from its specified factor of the product. The scaled divisors in the replay use \(Q^*\) in place of \(Q_0\), do polynomial pseudo-division with leading coefficient \(k\), and clear each degree-\(n\) basis column by \(k^{n+1-\deg H}\) for its monic divisor \(H\). This alters no rank for \(k\ne0\). The candidate has \(P(b)=S(b)=0\). Reduction of \(S\) by the quadratic \(P\) with leading coefficient \(k/6\), followed by the exact resultant in \(Y\) with \(P\), gives a necessary polynomial in \(a,d\) which vanishes at this candidate. No choice or ordering of the two roots of \(P\) is imposed.

## 3. Exact coefficient charts and all zero-coefficient cases

In a nonzero \(L_i\) chart define the monic polynomials proportional to
\[
 \rho_0=72a^5+567a^4-4696a^3+9240a^2-7200a+2000,\qquad
 \rho_1=27a^4+54a^3-207a^2+180a-50.
\]
The replay performs the following independent exact rational operations.

* **Seed origin:** the four-by-four cofactors are exactly divisible by \(k^9\). After removing this nonzero factor, the three projected resultants in \(d\), using \(E,Q^*(1)\), and the necessary common-root polynomial for \(S,P\), have monic gcd precisely \(\rho_i\) (degree five or four according to the chart).
* **Contrast origin:** the determinant is divisible by \(k^{10}\); the four-by-four cofactors in each row replacement are divisible by \(k^6\). After these exact nonzero divisions, the projection in \(d\) with \(E\) of the determinant and the five necessary common-root conditions gives gcd \(\rho_i^5\). The common-root polynomials may first be reduced by \(E\), an exact polynomial congruence valid at every candidate.

In both origin cases a common root in an eliminated variable forces every corresponding resultant to vanish; no leading coefficient in a projected variable is inverted. In the parameter projection the only variable factors discarded are the nonzero \(d\) and the earned nonzero leading coefficients of the relevant \(L_i\) chart. The seed-origin triples of projected degrees are \((18,442,520)\) and \((17,407,485)\); the contrast-origin lists are \((130,398,406,414,422,430)\) and \((125,365,373,381,389,397)\). The replay verifies these degrees as well as the gcds.

The two \(\rho_i\) are coprime. Thus if both \(L_i\) are nonzero the two projections contradict each other. If \(L_i=0\), its left equation requires \(M_i=0\); the projected resultant of \(L_i,M_i\) is coprime to \(\rho_{1-i}\), so exactly one zero leading coefficient is also impossible. If both vanish then both constants must vanish. The three necessary resultants of \((L_0,M_0),(L_1,M_1),(L_0,L_1)\) are again coprime jointly. All of these guards are independently checked over the rationals, not inferred after specialization to a prime.

This excludes the actual seven-contrast chart. The earlier two-sided six-contrast exclusion then completes the diffuse many-label chart. Since a nonzero diffuse offseed row not reaching \(J\) is already excluded by the [literal offseed exit](../erk16-width25-eighth-nine-literal-offseed-exit/README.md), the remaining high-label rank-seven cases must be supported offseed on exactly one numerical clock, with a nonzero \(J\)-entry. Neither a single-clock fibre nor an unrelated lower label count is claimed excluded.
