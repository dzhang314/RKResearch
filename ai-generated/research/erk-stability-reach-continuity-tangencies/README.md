# Continuity of RK stability reaches at nonzero tangencies

Scope: written mathematical proof and exact arithmetic examples. This supplements the preceding precision-dependent stability study and the independent robust-box stability theory. The tangent-disk continuity theorem is already proved there; it is used here, not repeated. The new points are sharp lower envelopes for nearby stability polynomials subject to exact paid Taylor conditions, actual independent binary-rounding counterexamples preserving full classical order two, and rational nonzero-tangency constructions at every ordinary order.

## 1. Four radii in a space of stability polynomials

Write \(P(z)=1+\sum_{j=1}^s a_jz^j\), with missing coefficients zero and \(a_1>0\). Its stability set is \(S(P)=\{z:|P(z)|\le1\}\). Let \(r_-(P),r_i(P),r_H(P),r_T(P)\) denote the largest contained negative-real segment, symmetric imaginary segment, closed left half-disk centered at zero, and disk centered at \(-r\) with radius \(r\), respectively. Each is a contiguous radius starting at the origin, not the largest isolated stable point on an axis.

First consider the affine class
\[
\mathcal P_{p,s}\coloneqq\left\{1+\sum_{j=1}^s a_jz^j:\ a_j=1/j!\quad(1\le j\le p)\right\},
\tag{1}
\]
where \(1\le p<s\). These are the exact first \(p\) *linear* order conditions. The parameter space fixes a maximum degree, not an assertion about a minimum possible RK stage count. The case \(s=p\) is a singleton, so all radii are trivially continuous within it. Ordinary order \(p\) implies membership in (1); the exact ordinary-order realizations below ensure the obstructions are not artefacts of considering scalar polynomials alone.

Let \(\nu\) be the least even integer strictly greater than \(p\). The first potentially nonzero coefficient of \(|P(iy)|^2-1\) in (1) is that of \(y^\nu\). Write \(\delta_j=a_j-1/j!\). Its value is
\[
\Gamma(P)\coloneqq
\begin{cases}
2(-1)^{(p+1)/2}\delta_{p+1},&p\text{ odd},\\
2(-1)^{(p+2)/2}(\delta_{p+2}-\delta_{p+1}),&p\text{ even}.
\end{cases}
\tag{2}
\]
To see this, expand \(P(iy)=e^{iy}+\sum_{j>p}\delta_j(iy)^j\) near zero, where the errors include omitted higher coefficients. In \(2\operatorname{Re}(e^{-iy}(P(iy)-e^{iy}))+|P(iy)-e^{iy}|^2\) the squared term starts at degree \(2p+2>\nu\); (2) follows. The lower even coefficients vanish identically on (1). Since \(s>p\), (2) is a nonconstant affine function of the free coefficient \(a_{p+1}\), including when \(a_{p+2}\) is absent.

In the unrestricted class of real polynomials of degree at most \(s\), constant one, \(a_1>0\) (\(s\ge2\)), the corresponding quantity is \(\Gamma(P)=a_1^2-2a_2\). It is again freely variable through zero. For \(s=1\), the real and tangent radii are \(2/a_1,1/a_1\) and the other two vanish identically.

Define \(\tau_-(P)\) as the first positive \(x\) for which \(|P(-x)|=1\). It exists, is positive and finite: the strict initial real stability follows from \(a_1>0\), and the nonconstant polynomial is unbounded along the ray. When \(\Gamma(P)<0\), define \(\tau_i(P)\) analogously as the first positive \(y\) for which \(|P(iy)|=1\). It too exists, is positive and finite. These are the *first contacts*, including a double root that does not end the stable interval.

**Theorem.** On (1), or the unrestricted positive-derivative coefficient class above, the exact lower envelopes of the four radii under coefficient convergence are
\[
\begin{array}{c|c}
\text{radius}&\displaystyle\liminf_{\widetilde P\to P}\text{ radius}(\widetilde P)\\ \hline
r_-&\tau_-(P)\\
r_i&0\quad(\Gamma(P)\ge0),\quad \tau_i(P)\quad(\Gamma(P)<0)\\
r_H&0\quad(\Gamma(P)\ge0),\quad \min\{r_H(P),\tau_i(P)\}\quad(\Gamma(P)<0)\\
r_T&r_T(P).
\end{array}
\tag{3}
\]
All four radii are upper semicontinuous. Thus (3) is also the complete continuity criterion in these coefficient classes: a radius is continuous at \(P\) exactly when its value equals the indicated lower envelope.

### Proof

For each of the four fixed compact shapes \(K\) of radius one, \(rK\) is nested in \(r\), including the tangent disk. The admitted set of radii is closed and bounded. If a sequence \(P_n\to P\) admitted a fixed \(r>r_K(P)\) infinitely often, uniform convergence on \(rK\) would imply \(|P|\le1\) there, a contradiction. This proves upper semicontinuity.

For any nearby polynomial with \(P'(0)>0\), the first negative-real neighborhood is uniformly strictly stable: \(|P(-x)|^2-1=-2a_1x+O(x^2)\) with a locally uniform remainder. For any \(r<\tau_-\), the remaining compact segment away from zero has a strict margin, which persists under convergence. Hence the negative lower envelope is at least \(\tau_-\).

For the imaginary ray, if \(\Gamma(P)<0\), its initial strict stability is uniform throughout a nearby coefficient neighborhood: all smaller even coefficients are identically zero in the affine class; the leading coefficient is bounded strictly below zero with a uniform higher-order remainder. The same compact strict-margin argument proves a lower bound of \(\tau_i\). If \(\Gamma(P)>0\), the nominal reach is already zero. If \(\Gamma(P)=0\), arbitrarily small allowed coefficient perturbations make (2) positive (or reduce \(a_2\) in the unrestricted class), giving imaginary reach zero exactly.

For the half-disk, \(\partial_x|P(x+iy)|^2\) is positive on a sufficiently small uniform neighborhood of zero because its value at zero is \(2a_1>0\). Thus the uniform initial imaginary stability for \(\Gamma<0\) implies uniform small left-half-disk stability by horizontal monotonicity. For \(0<r<\min(r_H(P),\tau_i(P))\), every nonzero point of the half-disk of radius \(r\) is strictly stable: on the imaginary axis use the first contact; in \(\operatorname{Re}z<0\) the point is interior to a larger stable half-disk and the maximum modulus principle for the nonconstant polynomial gives strictness. Away from zero this is a compact strict margin, proving the stated lower bound. If \(\Gamma\ge0\), the imaginary lower envelope zero also bounds the half-disk radius from above.

For sharpness of the contact bounds, any nonzero point \(z_0\) with \(|P(z_0)|=1\) can be made unstable by arbitrarily small *allowed* perturbations \(P_\epsilon(z)=P(z)+\epsilon z^k\), where \(k=p+1\) in (1) (or any free monomial in the unrestricted class). Indeed
\[
|P_\epsilon(z_0)|^2-1
=2\epsilon\operatorname{Re}(\overline{P(z_0)}z_0^k)+\epsilon^2|z_0|^{2k}.
\]
Choose the sign of \(\epsilon\) to make the first term nonnegative; the second is strictly positive. At the first negative or imaginary contact this gives an upper bound on the perturbed reach by the contact radius. If \(\tau_i<r_H(P)\) it also gives the corresponding half-disk upper bound. When \(\tau_i\ge r_H(P)\), upper semicontinuity already gives the desired bound. This proves sharpness and the first three rows of (3).

The last row is the previously established tangent-disk continuity theorem for consistent ERK polynomials (normalized circle polynomial and maximum modulus). It applies to arbitrary nearby real polynomials with derivative one, and normalization \(P(z/a_1)\) extends it to \(a_1>0\). In particular the tangent disk does not acquire either an interior-edge tangency obstruction or the order-two imaginary near-origin obstruction. This is not a new proof of that existing theorem. \(\square\)

Theorem (3) is a coefficient-space result. It yields sufficiency of its continuity criteria for any continuously parameterized RK subfamily preserving the indicated Taylor conditions; lack of continuity in (1) is not a claim that every same-stage RK subfamily realizes an adverse direction. The following explicit families do realize genuine ordinary order-two perturbations, including independent nearest-even rounding.

## 2. Exact pair-output realization with paid ordinary order

A pure unit chain of stage height \(j\) has a stage with one coefficient 1 on a predecessor of height \(j-1\); height zero is an unshifted stage. For any rooted tree \(t\) (height measured in edges), its stage weight by the usual recursion is exactly the indicator of \(\operatorname{height}(t)\le j\). Indeed the leaf always gives one, and an extension through the sole previous stage requires every child to have height at most \(j-1\). The difference of output weights \(+c\) on height \(k-1\), \(-c\) on height \(k-2\) therefore changes no elementary weight of order less than \(k\), and changes the scalar stability polynomial by exactly \(c z^k\) (the chains of every other size have equal indicators).

Thus, starting with any exact rational order-\(p\) ERK and adjoining pure-chain stages as necessary, all desired high coefficients of a rational target polynomial in (1) can be adjusted by output pairs, preserving *all* elementary weights through order \(p\). The stage layout can be fixed for a nearby coefficient family, with the output weights varying linearly. Exact rational order-\(p\) bases exist at every \(p\); no minimal stage count is claimed. When the target linear order is exactly \(p\), ordinary order is exactly \(p\). For completeness, the basis existence follows directly from Euler extrapolation. For \(n\) equal Euler steps a tree of order \(m\) has elementary weight \(n^{-m}\) times the number of stage-label assignments in \(\{1,\ldots,n\}\) strictly increasing from each child to its parent. If exactly \(k\) distinct labels are used, the count is an integer multiple of \(\binom nk\); the coefficient for \(k=m\) counts linear extensions of the tree's vertex order, namely \(m!/t!\) by induction on subtrees. Thus the elementary weight is a polynomial in \(1/n\) through degree \(m-1\), with constant coefficient \(1/t!\). Take \(p\) distinct positive integers \(n\) and the rational Vandermonde extrapolation weights that preserve the constant and cancel powers \(n^{-1}\) through \(n^{-(p-1)}\). The block-direct-sum explicit tableau, with its output weights scaled by these extrapolation weights, satisfies every condition through order \(p\).

For the following order-two examples, start with explicit midpoint's two dyadic stages. Its first stage is reused as the height-zero chain. A correction for \(z^k\) uses two distinct output stages of heights \(k-2,k-1\). If a height already has an output, create a duplicate with the same predecessor rather than adding output coefficients together. For \(k=3,4,5\) this uses six chain stages of heights \(1,2,2,3,3,4\), for a total of eight stages. All stage coefficients are dyadic (unit entries in the chain, \(1/2\) in midpoint). Its weights are
\[
(0,1,-a_3,a_3,-a_4,a_4,-a_5,a_5)^{\mathsf T}.
\tag{4}
\]
The six nonzero strict chain entries can be taken as \(a_{31}=a_{43}=a_{53}=a_{64}=a_{74}=a_{86}=1\). For a quartic simply omit the last two stages and last pair.

Importantly, independent nearest-even binary conversion preserves negation exactly: each signed pair in (4) remains opposite. Therefore, at every binary precision, the stored tableau still satisfies **all** classical order-two conditions exactly (sum of weights one and weighted abscissa \(1/2\)), and its stability polynomial is obtained by independently rounding just the real scalar coefficients \(a_3,a_4,a_5\). No balancing or post-conversion repair is involved.

For any fixed nonzero rational coefficient \(a\), in a precision range above its dyadic-denominator and binade thresholds, its nearest rounding error divided by \(u=2^{-q}\) is periodic in \(q\). If \(d\) is the odd part of its denominator, any \(L\) with \(2^L\equiv1\bmod d\) is a period for nondyadic \(a\). Indeed within its fixed binade the lattice spacing is \(2^{e+1-q}\); the fractional part of \(|a|/2^{e+1-q}\) repeats exactly after \(L\) increments, with no halfway ties in the nondyadic case. Exactly dyadic entries remain exact at sufficiently high precision. This proves that a fixed phase gives \(\widehat P_q=P+u_q E\) with one fixed perturbing polynomial \(E\), not only an asymptotic approximation.

## 3. Actual stored negative-real reach can have two distinct limits

Consider the rational polynomial
\[
P(z)=1+z+\frac{z^2}{2}-80z^3-\frac{7808}{27}z^4
=1+z(1+16z/3)^2(1-61z/6).
\tag{5}
\]
Its exact linear order is two. On the negative ray,
\[
P(-x)=1-x(1-16x/3)^2(1+61x/6).
\]
The first positive contact at \(+1\) is \(x=3/16\). On \(0<x\le3/8\) the subtracted quantity is nonnegative, zero only at that interior contact, and at most \((3/8)(77/16)=231/128<2\). Past \(3/16\), all three positive factors in the subtracted quantity are strictly increasing, so there is a unique later exit at value 2. In particular \(r_-(P)>3/8\); the sole interior contact is \(3/16\).

Realize (5) by (4) with its last pair omitted. The exact order-two conditions remain paid after rounding. For \(q\ge3\), the cubic coefficient is exact and the only scalar change is rounding \(-7808/27\). Direct rational nearest-even conversion gives
\[
2^{24}\left(\operatorname{RN}_{24}(-7808/27)+7808/27\right)=2048/27,\qquad
2^{11}\left(\operatorname{RN}_{11}(-7808/27)+7808/27\right)=-3584/27.
\tag{6}
\]
Since \(2^{18}\equiv1\bmod27\), the first sign repeats on \(q=24+18n\), and the second on \(q=11+18n\). The positive perturbation raises \(P(-3/16)\) above one, so the perturbed negative reach is at most \(3/16\) and tends to it by (3). The negative perturbation strictly lowers the value at the only interior contact. For every shorter segment than the nominal radius, its neighborhood is then stable, all remaining nonzero points have a strict margin, and the origin has uniform strict stability. Hence the reach tends to its nominal value on that phase. This proves
\[
\liminf_{q\to\infty}r_-(\widehat P_q)=3/16<
r_-(P)=\limsup_{q\to\infty}r_-(\widehat P_q)
\]
for actual independent binary rounding of one fixed rational ERK tableau, preserving classical order two.

## 4. Actual stored imaginary and half-disk reaches can jump at a nonzero tangency, even with uniform origin stability

Take \(r=1/16\) and the rational quintic
\[
P(z)=1+z+\frac{z^2}{2}
-\frac{121088}{14911}z^3-\frac{3968}{481}z^4-\frac{524288}{14911}z^5.
\tag{7}
\]
Write \(Q(w)=P(rw)\). The scaled coefficients of \(Q\), after the constant one, are
\[
1/16,\quad 1/512,\quad -473/238576,\quad -31/246272,\quad -1/29822.
\]
Exact elementary multiplication gives
\[
Q(i)=480/481+i\,31/481,\qquad
|Q(iy)|^2-1=
\frac{y^4(y^2-1)^2(y^2-6695039/65536)}{29822^2}.
\tag{8}
\]
In particular the first permissible nonzero even coefficient for order two (the \(y^4\) coefficient) is strictly negative. The imaginary reach is \(\sqrt{6695039}/4096\), and the first contact is \(r=1/16\). The normalized first contact is at \(y=1\), with strict stability on either side; it is not an origin gap.

The left half-disk extends strictly beyond that contact. For \(Q(w)=1+r w+\sum_{j=2}^5 q_jw^j\) and \(|w|\le2\), define
\[
M_0\coloneqq 2r+\sum_{j=2}^5 |q_j|2^j,\qquad
M_1\coloneqq\sum_{j=2}^5 j|q_j|2^{j-1}.
\tag{9}
\]
Then
\[
\operatorname{Re}(\overline{Q(w)}Q'(w))
\ge r-M_1-M_0(r+M_1)=32370056723/3642784497664>0.
\]
This follows from \(|Q-1|\le M_0\) and \(|Q'-r|\le M_1\). By (8) the entire imaginary segment in \(|w|\le2\) is stable, because \(6695039/65536>4\). Horizontal monotonicity therefore proves that the entire left half-disk of radius 2 in \(w\) is stable. Hence \(r_H(P)\ge1/8>1/16\). This is an interior imaginary-edge contact before the half-disk reach, with no nonzero contact in the interior of the open left half-disk by the maximum modulus principle.

Realize (7) by the eight-stage pair tableau (4). All ordinary order-two conditions survive every independent rounding. The odd denominators of the three high coefficients divide 14911 and \(2^{180}\equiv1\bmod14911\). At the exact contact \(z=ir\) direct rational nearest-even conversion gives
\[
\begin{aligned}
2^{24}\operatorname{Re}\!\left(\overline{P(ir)}(\widehat P_{24}(ir)-P(ir))\right)&=-157/3940352,\\
2^{113}\operatorname{Re}\!\left(\overline{P(ir)}(\widehat P_{113}(ir)-P(ir))\right)&=869/7880704.
\end{aligned}
\tag{10}
\]
These fixed signs recur on \(q=24+180n\) and \(q=113+180n\), respectively. On the second phase the unit contact is lifted for every such precision; both reaches are at most \(r\), and converge to \(r\) by (3) (uniform origin stability is retained because the first allowed coefficient stays negative).

On the first phase write \(\widehat P_q=P+u_q E\) with the exactly fixed rational polynomial from that rounding phase. The radial projection \(\operatorname{Re}(\overline P E)\) is strictly negative at \(ir\) by (10), and at \(-ir\) by real conjugacy. By continuity it is bounded strictly below zero on a neighborhood of those contacts. Consequently
\[
|\widehat P_q|^2-|P|^2=2u_q\operatorname{Re}(\overline P E)+u_q^2|E|^2<0
\]
throughout smaller fixed neighborhoods for all sufficiently large \(q\) in this phase. For any shorter imaginary segment or left half-disk than the nominal reach, the only possible nonzero contacts are these imaginary edge contacts; all other points away from zero and their neighborhoods have strict margins. The uniform origin argument of (3) finishes the lower bound. Hence the first phase's reaches converge to their nominal values, and upper semicontinuity gives
\[
\begin{aligned}
\liminf r_i(\widehat P_q)&=1/16,&
\limsup r_i(\widehat P_q)&=r_i(P)=\sqrt{6695039}/4096,\\
\liminf r_H(\widehat P_q)&=1/16,&
\limsup r_H(\widehat P_q)&=r_H(P)\ge1/8.
\end{aligned}
\]
Again these are actual RNE subsequences on an exact fixed ordinary order-two tableau, not independent error boxes. The earlier near-origin collapse of rounded RK4 is a different mechanism. The tangent-disk radius remains continuous in both examples by the prior theorem.

*How (7) was chosen.* One can enforce a nonzero tangency rather than guess coefficients. Prescribe the rational unit value \(E+iO=480/481+i31/481\) at \(w=i\) and the first two paid scaled coefficients \(r,r^2/2\). Write \(Q(w)=1+rw+Aw^2+Bw^3+Cw^4+Dw^5\), \(A=r^2/2\). The value and stationarity of \(|Q(i\sqrt v)|^2\) at \(v=1\) give three linear conditions on the remaining coefficients:
\[
C=E-1+A,\qquad
D=r-\frac32 O-\frac{E}{O}\big(A-2(1-E)\big),\qquad
B=r+D-O.
\]
The chosen small rational \(r\) and unit phase yield the exact double factor in (8) and the strict horizontal derivative margin (9). This describes the construction; the proof of the example uses only the resulting exact identities.

## 5. Rational nonzero tangencies preserving arbitrary classical order

The nonzero-contact obstructions occur at every paid order. In the imaginary and half-disk construction the first allowed even coefficient is strictly negative. The following constructions avoid a search over polynomial coefficients. They are existence results, not stage-optimality or actual RNE-phase claims for every order.

### Negative real axis

For fixed \(p\ge1\), put \(B(z)\) equal to the Taylor polynomial of degree \(p-1\) of
\[
\frac{e^z-1}{z(1+z/r)^2}
\]
at zero, for a sufficiently small positive rational \(r\). Then \(P(z)=1+z(1+z/r)^2B(z)\) has real rational coefficients and matches the exponential through degree \(p\). The coefficient of \(w^k\) in \(B(-rw)\) is
\[
\sum_{j=0}^k (k-j+1)(-r)^j/(j+1)!,\quad 0\le k<p.
\]
For \(0<r\le1\) these alternating terms decrease in magnitude, so the coefficient is at least \((k+1)-kr/2>0\) and at most \(k+1\). The same is true for the first omitted Taylor coefficient (\(k=p\)), after multiplying by \((-r)^p\); hence the first unpaid coefficient of \(P\) is not the exponential coefficient and its linear order is exactly \(p\).

For \(0\le w\le2\) we have \(1\le B(-rw)\le\sum_{k=0}^{p-1}(k+1)2^k\). Choose \(r\) so small that twice \(r\) times this sum is less than 2. Then \(P(-rw)=1-rw(1-w)^2 B(-rw)\) is strictly stable when \(0<w\le2\), except the contact \(w=1\) where it equals one. Thus first negative contact \(r\) precedes the nominal reach, which is at least \(2r\). Monomial perturbations preserving paid order give the discontinuity in (3); the chain pairs realize the fixed-layout perturbations by true order-\(p\) ERKs over the rationals (for rational perturbation parameters).

### Imaginary axis and half-disk

Fix \(p\ge1\) and \(\nu\) from (2). Choose an odd rational polynomial \(W(z)\) matching the Taylor expansion of \(\tanh(z/2)\) through degree \(p\). Its linear coefficient is \(1/2\). For even \(p\) choose its free odd coefficient at degree \(p+1\) different from the corresponding Taylor coefficient (for example add one), so \((1+W)/(1-W)\) has exact linear order \(p\). For odd \(p\), truncate \(W\) at degree \(p\), so this ratio matches the exponential through degree \(p+1\). The Taylor coefficients of \(\tanh(z/2)\) are rational, for example by its differential equation \(W'=(1-W^2)/2\) at the series level.

Take a small positive rational \(r\) and \(\omega=-iW(ir)\), a nonzero real rational number. Define a real rational polynomial in an ordinary scalar variable \(w\) by
\[
V(w)\coloneqq (-1)^{\nu/2}w^\nu
  \left(\frac{w^2+\omega^2}{1+\omega^2}\right)^2
  \begin{cases}
  1,&\nu\equiv0\bmod4,\\
  1-2w^2,&\nu\equiv2\bmod4.
  \end{cases}
\tag{11}
\]
At \(w=1\), \(V(1)=1\). Consequently the following expression is a **polynomial**, not just a rational function:
\[
P(z)\coloneqq(1+W(z))\frac{1-V(W(z))}{1-W(z)}.
\tag{12}
\]
Indeed \(1-V(w)\) is exactly divisible by \(1-w\) in \(\mathbb Q[w]\). As \(V(W(z))\) begins at degree \(\nu>p\), the exponential coefficients through \(p\) are unchanged. When \(p\) is odd, its nonzero leading term changes the coefficient at \(\nu=p+1\), so the linear order is exactly \(p\); when \(p\) is even, the deliberate odd coefficient choice already makes the linear order exactly \(p\).

On the imaginary axis \(W(iy)=i v(y)\) for real \(v(y)\) with \(v'(0)=1/2\). The first factor of (12) divided by \(1-W(iy)\) has unit modulus. For real \(v\),
\[
V(iv)=v^\nu
 \left(\frac{\omega^2-v^2}{1+\omega^2}\right)^2
 \begin{cases}
 1,&\nu\equiv0\bmod4,\\
 1+2v^2,&\nu\equiv2\bmod4.
 \end{cases}
\]
This is nonnegative. Choose \(r\) sufficiently small that \(v\) is strictly increasing on \([-2r,2r]\), and \(V(iv(y))<1\) there. Thus \(|P(iy)|=1-V(iv(y))\) on that segment, equals one only at \(0,\pm ir\), and is strictly less than one elsewhere. The leading coefficient of the squared-modulus defect, at precisely degree \(\nu\), is
\[
-2(1/2)^\nu\omega^4/(1+\omega^2)^2<0.
\]
It is precisely the robust first allowed even coefficient in (2).

As \(r\downarrow0\), \(\omega\to0\); the polynomial (12) and its derivatives vary continuously in \(\omega^2\). Every such polynomial has constant coefficient one and \(P'(0)=1\). Therefore \(\partial_x |P(x+iy)|^2>0\) uniformly on \(|z|\le2r\) for sufficiently small rational \(r\). Horizontal monotonicity gives stability throughout that left half-disk. The first imaginary contact \(r\) lies strictly before both nominal reaches, at least \(2r\), despite uniform origin stability within the paid order class. Theorem (3) establishes the discontinuity for arbitrarily small coefficient perturbations preserving every paid coefficient. The chain-pair construction realizes them by actual rational ordinary order-\(p\) ERKs on a fixed enlarged stage layout.

This completes all-order examples of nonzero-contact discontinuity. The scalar Taylor coefficient classification alone is not a replacement for the nonlinear order conditions; their preservation is explicitly paid by the stage-weight height argument.

## Reproduction

The exact Python replay checks the rational polynomial identities, stage-pair realization and exact nearest-even contact projections for the two compact examples, and rational coefficient/derivative margins for the general constructions through every \(p=1,\ldots,20\). The analytic proofs above apply to arbitrary integer \(p\). The tangent-disk continuity and robust-box derivative results are intentionally not reproved here. No ODE solve, new application-census credit, new intrinsic measure, or Lean-native formalization is claimed.

Exact replay: both literal 6/8-stage tableaux tested at all 249 precisions q=2,...,250, with exact order-two and scalar coefficient identities. 180 exact checks of (2) (p=1,...,20, including the missing p+2 case). Both rational all-order constructions verified for p=1,...,20; every imaginary construction uses r=1/16 and a certified strict horizontal derivative margin on the radius-1/8 left half-disk. The polynomials and coefficients/factors are generated, not stored as bulk data. Independent mathematical audit of §§1–5 passed; the complete fresh expected replay is required below.

    python3 verify.py --expected expected.json

Expected raw JSON: 112,449 bytes, SHA-256 33b490b4bd60ef2ecbe6aafbba74bc1c6795d8095b1089a7bb839163ae3880c5. Optional --out writes the exact generated JSON. The verifier uses only Python's standard-library rational arithmetic.
