# Complete exclusion of the stationary nonneutral protected four/four chart at width nineteen

**Theorem.** No real strictly explicit nineteen-stage tableau of ordinary order twelve satisfies all the [original protected nonneutral four/four hypotheses (1)](../erk12-nineteen-protected-four-four-nonneutral-rank/README.md) **and**
\[
                         K\operatorname{diag}(\mathbf w)\subseteq K .
\]
Here \(K\) is the clock-invariant line in the grade-five adjoint space and \(\mathbf w=A(A\mathbf c-\mathbf c^{\odot2}/2)\). In particular, a tableau satisfying those four/four hypotheses must have \(K\operatorname{diag}(\mathbf w)\not\subseteq K\). That different alternative, other nineteen-stage charts and the unrestricted real 19–20 interval are **not** eliminated by this result.

The [full original first-seven reduction](../erk12-nineteen-protected-four-four-nonneutral-stationary-three-canonical-exclusion/README.md) leaves four physical inlets, with fresh canonical clocks \(x=c_8,y=c_9\). The [zero-tap veto](../erk12-nineteen-protected-four-four-nonneutral-stationary-nonzero-ninth-tap/README.md) makes \(A_{98}\ne0\). Thus \(x\) is the unused third harmonic root in either distinct harmonic inlet, or \(x=0\) in either repeated-clock inlet. Let \(D_2\) be the polynomial of the first two canonical clocks. We use the true zero-through-seven column of fourth-grade model \(D\) from the [commutator theorem](../erk12-nineteen-protected-four-four-nonneutral-stationary-ninth-commutator/README.md). Set \(T=JD\), \(B=J^2D\). Its first and second advances vanish through 9 and 10 respectively. In the following, \(a\) is the later fixed failure clock, \(e\) the earlier, and \(\mu_i\) the three roots of the monic canonical cubic \(p_m\). All four fixed interpolation sites are distinct and positive.

### The canonical ninth stage excludes both distinct harmonic inlets at once

Here \(t=a/2\), \(D=X^2(X-a)^2\), and the three known canonical roots of \(p_m-m h_t\) are exactly the two in \(D_2\) and the new \(x\), with \(h_t=X^2(a-X)/t^3\). In particular \(D_2(S)(S-x)\) is a common nonzero constant times \(\mu_i^2(\mu_i-a)\) at \(S=\mu_i\). This removes all early free parameters. Define \(h\) by quadratic interpolation and \(H_B\) by cubic interpolation:
\[
 h(\mu_i)=\frac{T(\mu_i)}{\mu_i^2(\mu_i-a)},\qquad
 H_B(\mu_i)=\frac{B(\mu_i)}{\mu_i^2(\mu_i-a)},\qquad
 H_B(a)=h(a)\frac{B(a)}{T(a)} .
\]
Up to the same harmless normalization, these are the canonical traces of the two advances after dividing out \(D_2(S)(S-x)\). At the three \(\mu_i\) this follows from the prescribed scalar model; at \(a\) it follows from the actual nonzero two-raw calibration, the same for both columns. Here \(T(a)>0\). At \(y\), fresh and canonical, both advances are zero. Hence \(h,H_B\) would have a common root. Their literal degrees are 2 and 3 and their exact characteristic-zero gcd is one, for all four fixed-root orbits. This excludes both distinct harmonic inlets without requiring the spare's clock or amplitude.

### The two repeated-clock inlets

In these cases \(D_2(S)=(S-t)(S-\sigma)\), \(D=D_2 S(S-a)\), and **\(x=0\) is allowed** as a fresh canonical clock numerically coincident with the physical origin. For a repeated spare, \(t=a/2\) is fixed and the parameter is \(u=\sigma\); for the two raws at 6,7, \(u=t\), \(\sigma=2t\). Use the established clean input primitives \(F_i\), \(i=0,1,2\), whose input values at every canonical clock \(s\) are common multiples of \(D_2(s)(s-a)s^i\). The exact common rescaling of all three inputs used by the checker is nonzero at any physical parameter.

For \(m_i=D_2(\mu_i)(\mu_i-x)\), let \(h\) be quadratic with \(h(\mu_i)=T(\mu_i)/m_i\). For each \(f=F_0,F_1,F_2,B\) let \(H_f\) be the cubic with values \(f(\mu_i)/m_i\) and \(h(a)f(a)/T(a)\) at \(a\). As in the preceding case these are the true canonical traces after removing \(D_2(S)(S-x)\), by the two-raw calibration, the zeros through 8, and the grade-five/six degree ceilings. In particular \(h(a)\ne0\). The primitive \(T(a)\ne0\) on both real repeated-clock inlets by the earlier [two-canonical theorem, §2](../erk12-nineteen-protected-four-four-nonneutral-stationary-two-canonical-finite-nine/README.md#2-a-single-free-abscissa-parameter-in-each-physical-inlet). At the ninth clock the necessary equations are
\[
 \begin{aligned}
 h(y)=H_B(y)&=0,\\
 H_{F_1}(y)-xH_{F_0}(y)&=0,\qquad
 H_{F_2}(y)-x^2H_{F_0}(y)=0 .
 \end{aligned}
\]
Indeed only the eighth clean input can contribute to the ninth advance, and its three components are proportional to \((1,x,x^2)\). In particular the fixed-size \((2,3)\) resultant in \(y\) of \(h,H_B\) must vanish. After multiplying \(h\) by \(\prod m_i\) and all cubics by \(T(a)\prod m_i\), the checker builds it as an exact polynomial in \(u\). Its degrees are 17 and 33, respectively. Removing only physically nonzero guards leaves **degrees 8 and 13**, respectively, for each of the four root orbits. These are finite necessary conditions, not tableaus.

If stage 10 is the honest fixed failure, \(B(e)=0\), since the true second advance is zero through 10. If it is fresh canonical at \(z\), instead require
\[
 H_B(z)=0,\qquad
 \Psi_y(z)=0,\qquad
 \Psi_y(S)=H_{F_2}(S)-(x+y)H_{F_1}(S)+xyH_{F_0}(S).
\]
The second equation follows by taking the linear combination of the three clean inputs zero both at \(x\) and at \(y\); all its earlier values already vanish. Both displayed polynomials in \(S\) also vanish at \(y\) by the ninth-stage equations. Because \(z\ne y\) are separate canonical clocks, the two synthetic quotients by \(S-y\) have a common root. Thus their fixed-size quadratic resultant \(J(y)\) vanishes. The synthetic quotients may be formed before specializing \(y\): their remainders are zero at every physical \(y\).

The replay checks both tenth-stage possibilities on the exact degree-8/13 parameter sets. To exclude a common physical ninth clock it also takes resultants of \(h\) with the remaining ninth-stage equations and, for a canonical tenth, with \(J\) and several sums of these equations. No ninth resultant is divided out. All coefficients of these univariate tests are defined over the same good local reduction as the earlier certificates. The degree of the exact parameter polynomial is preserved modulo 5051 and the **quadratic leading coefficient of \(h\) is a unit on its entire reduced finite quotient**. Thus specialized right-polynomial degree drops alter a fixed-size resultant only by powers of a unit. Joint gcd with the honest or canonical tests is one on every quotient. Equivalently, their multiplication images span the full finite quotient modulo the prime and hence in characteristic zero, as in the [finite-rank certificate](../erk12-nineteen-protected-four-four-nonneutral-stationary-three-canonical-exclusion/README.md#exact-veto-on-both-sheets). There is no admissible tenth stage in either repeated-clock inlet. This exhausts the stationary alternative.

Written proof and exact characteristic-zero certificate, not a single native Lean theorem. With python-flint 0.9.0:

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
