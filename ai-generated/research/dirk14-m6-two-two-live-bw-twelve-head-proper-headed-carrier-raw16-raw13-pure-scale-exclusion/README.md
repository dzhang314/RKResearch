# Real DIRK14: the delayed pure inverse carrier has no original affine scale

**Scope.** Original real lower triangular order-14 Runge–Kutta with 19 stages, full \(E_{11}\), true \(M_6(2,2)\), live numerical \(q,bw\), twelve actual heads, escaping fourth, the unique proper formal mark \(a\) headed, and a shared proper headed \(d,e\) carrier \(\theta\ne0,1,a\) with four distinct amplitudes. The only weighted retained inverse \(\theta\) is raw16; raw14 is the actual consecutive exterior fourth and raw13 is a pure actual same-\(\theta\) row. This delayed-pure branch is impossible. This proof does not apply to a consecutive fifth without the pure raw13, another retained-root ordinal, or the real stage interval.

## 1. Four genuine original measurements before the fifth

By the [paid fifth-fibre theorem](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-raw13-pure-fifth-fibre/README.md), the normalized second weighted clock \(x\) is a root of its degree-25 polynomial \(F_{25}\); there is one necessary distinct fifth clock over that field. At it the first actual primitive and coefficient vanish and the second pair are nonzero. We do not reinterpret that vanishing first condition as a measurement or change the actual fifth. Instead, the four **earlier** measured or effective amplitudes already contradict the original fixed scalar numerator.

Use the actual normalization \(t=1-c_{17}\ne0\) and earlier weighted normalized clocks \(z_j=1,x,y,u\). The [delayed-pure fourth-curve proof](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-raw13-pure-curve/README.md) gives \(y,u,\omega,\rho,N\) as rational functions of \(x\) and the actual normalized amplitudes
\[
                      (B_1,B_x,B_y,B_u)=(-L(1),L(x)/\rho,-L(y),N).
 \tag{1}
\]
All are nonzero; \(B_x=-\ell F/G\) is the effective amplitude, not the measured \(\ell R_{16}/\beta_{16}\). At either corresponding exterior label with no mark, the [actual off-carrier ratio law](../dirk14-m6-two-two-live-bw-twelve-head-headed-formal-early-headed-carrier/README.md) uses the **same actual** original affine denominator as \(U=F\beta+GR\) at the carrier. Thus the regular value \(-\ell F/G\) at \(x\) fits that original law exactly, without assuming that the retained raw has this measured value.

Write \(a_*=1-a\), \(D=L_7'/56\) for the shifted Legendre derivative, and
\[
 F_{a_*}(V)=\frac{D(V)-D(a_*)}{V-a_*},
 \qquad
 D(V)=1-27V+225V^2-825V^3+1485V^4-1287V^5+429V^6 .
 \tag{2}
\]
This is ordinary polynomial division before evaluation; \(D(a_*)=0\) and so it is the original numerator \(D(V)/(V-a_*)\). The same fixed reflected numerator appears in the [actual scale law](../dirk14-m6-two-two-live-bw-twelve-head-proper-headed-carrier-raw16-unit-fourth-finite/README.md#2-the-remaining-scale-is-genuinely-finite-including-constant-affine-denominator) before its unit-specific formulas. The origin-lift equation for \(v\) yields that \(F_{a_*}(t z_j)/B_j\) agrees with one affine function of \(z_j\) on all unmarked earlier labels. The scalar normalizations only change the common nonzero multiplier of that affine function. At \(x\) it is valid with \(B_x\) because \(\theta\ne a\) and \(G\ne0\); no such law is imposed at an actual formal mark. Both constant and nonconstant original denominators are allowed.

For any three unmarked normalized labels \(z_i,z_j,z_k\), put \(P_i(t)=F_{a_*}(t z_i)/B_i\). The true collinearity requires
\[
               (z_j-z_i)P_k-(z_k-z_i)P_j+(z_k-z_j)P_i=0 .
 \tag{3}
\]
This has degree at most five in \(t\). If none of \(1,y,u\) is the mark, the \((1,x,y)\) and \((1,x,u)\) line polynomials have a common finite root \(t\). This includes the possibility that the **fifth**, rather than an earlier label, is the mark. If \(j\) among \(1,y,u\) is the mark, its actual scale is \(t=a_*/z_j\), so the other three earlier labels must satisfy their one remaining line equation at that very scale. These are all early mark placements, regardless of signs, constant denominator or nonmonotone normalized clocks.

## 2. Exact characteristic-zero transfer of the finite certificate

At prime 101 both fixed leading coefficients of \(F_{25},D\) are units, and their entire reductions have degrees 25,6. The reduction of \(F_{25}\) is a nonzero scalar times two distinct irreducibles of degrees 8 and 17. Over each of the two corresponding finite fields every denominator in the actual formulas (1) and in their defining rational curve is a unit. The four normalized labels are nonzero and distinct and each amplitude in (1) is a unit as well. These checks include the denominator \(\rho\) of the effective amplitude; no raw ordinary sign is imposed.

The standard backend splits \(D\) over each inverse-clock field and verifies at every root place that the two unmarked line polynomials are coprime and at least one has full degree five. These conditions imply the padded degree-\((5,5)\) resultant is nonzero, including at infinity. The three marked-scale comparisons are each nonzero at all those same root places. The independent standard-library backend verifies the two inverse-clock irreducibles by Frobenius and works over the *entire* algebra \(\mathbb F_{101}[x]/f\,[a_*]/D\) for each factor \(f\). It forms the padded \(10\times10\) Sylvester determinant by a division-free subset expansion in that quotient and proves its gcd with \(D\) is 1. It checks the three fixed marked values the same way. Together these methods cover every one of the 150 geometric pairs of roots, not a chosen split embedding.

For the lift, suppose an original characteristic-zero \(x,a_*\) satisfies the two fixed root equations. Choose a valuation above 101 in their number field. Both \(x,a_*\) are integral there by the unit leading coefficients; all intermediate denominators just checked are units at their reduction. Thus the two coefficient polynomials and their padded determinant reduce to the certificate at one of the covered pairs. A finite common root of the original two line polynomials makes that characteristic-zero determinant zero, a contradiction to its nonzero reduction. This needs **no integrality of \(t\)** and does not assume its reduction exists. In a marked case the actual \(t=a_*/z_j\) is integral since \(z_j\) is a unit, and the corresponding exact line value reduces to a nonzero certificate. The lift is thus valid for every original real embedding and every marked/unmarked placement. Therefore no delayed-pure actual raw13 can occur in the stated chart.

## Replay

The direct coefficient input \(F_{25}\) is loaded as a literal only from its predecessor's pinned manifest and source. The standard backend uses FLINT; the direct mode uses only the standard library and different determinant arithmetic. Neither backend assumes any unspecified high-grade rank or root order.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
env -u PYTHONPATH bash replay.sh direct | diff -u replay.txt -
~~~
