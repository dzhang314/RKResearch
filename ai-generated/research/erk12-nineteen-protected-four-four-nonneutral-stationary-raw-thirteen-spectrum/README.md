# A finite spectrum at the remaining raw-13, failure-14 chronology

**Result.** In the [stationary nonneutral protected four/four chart](../erk12-nineteen-protected-four-four-nonneutral-stationary-fifteen/README.md), let a compensated unscored raw start at 13 and its later positive fixed failure occur at 14. The canonical stages 15, 16, 17 then have reflected abscissae \((x,z,u)\) in a finite necessary spectrum. For each of 20 physically ordered choices of fixed roots there is one squarefree quartic for \(u\); \(x,z\) are unique rational functions of that root. Across the twenty fixed choices, the quartics have **38 real roots in total**. These are candidates for the three late clocks, **not** RK tableaux, upper bounds, or a claim that the remaining equations are met.

Let \(a_0,a\) be the earlier/later positive fixed roots in physical order, \(A_*=1-a\), and let \(p\) be the monic reflected cubic on the other three interior fixed roots. Rescaling the actual \(P(1-y)\) to be monic does not change the canonical annihilations or amplitude ratios. The [localized sixth-grade input](../erk12-nineteen-protected-four-four-nonneutral-stationary-localized-sixth/README.md) at 13 has interval \([0,A_*]\). Its three required distinct first-advance canonical pools fill exactly 15,16,17: the adjusted score at 14 has zero amplitude, 18 has zero adjusted weight, and 19 is the zero-amplitude terminal. After 13 these are the only possible first-advance scores. The two separate noncanonical masses and canonical moments are
\[
 E=\frac{\int_0^{A_*}yp(y)\,dy}{A_*p(A_*)},\quad
 E_0=\frac{\int_0^{A_*}p(y)\,dy-Ep(A_*)}{p(0)},\quad
 m_k=\frac{A_*^{k+1}}{k+1}-EA_*^k-\mathbf 1_{k=0}E_0
 \quad(0\le k\le4).
\]
The fixed integrals and denominators used here are nonzero where required. The first-advance canonical weights are all nonzero. The second advance has no weight at 14. In this later-root input the distinct-endpoint argument for the [earlier-failure case](../erk12-nineteen-protected-four-four-nonneutral-stationary-joint-selectors/README.md#excluding-the-adjacent-fixed-failures-1314) degenerates: multiplying the first-advance rule by \(A_*-y\) already gives a valid degree-three rule on 15,16,17,19 with the required canonical \(p\)-moment zero. The additional equation below uses the *actual last two physical reverse primitives*, not that lost endpoint factor.

Let \(L(y^k)=m_k\). The monic cubic \(G\) on \(x,z,u\) and \(p\) both satisfy \(L(f)=L(yf)=0\). On quadratics the two rows have the nonzero cross product
\[
 q=(m_1m_3-m_2^2)+(m_1m_2-m_0m_3)y+(m_0m_2-m_1^2)y^2 .
\]
The checked last coefficient is nonzero at every ordered root choice. Thus \(G=p+\tau q\). At a canonical zero of \(G\), \(p\ne0\), hence \(\tau\ne0\) and \(q\ne0\).

By the [original last-two calculation](../erk12-nineteen-protected-four-four-nonneutral-stationary-fifteen/README.md#the-two-latest-physical-primitive-equations), \(u,z\ne0\), \(r=z/u\ne1\), and \(p(z)/p(u)=r^2(3-2r)\). The cubic relation gives this same equation for \(q\). For \(f(y)=\sum f_k y^k\) of degree at most three, write
\[
 D_f(v)\coloneqq 2f(v)+f_3v^3,\qquad L_f(v)\coloneqq f_0+f_1v.
\]
Expansion of \([f(ru)-r^2(3-2r)f(u)]/(r-1)\) gives
\[
                    D_f(u)r^2-L_f(u)r-f_0=0,\qquad f=p,q.
\]
Define \(D=D_pL_q-D_qL_p\), \(N=D_qp_0-D_pq_0\); eliminating the quadratic term gives \(D(u)r=N(u)\). Its only common numerator/denominator zero is zero: \(\gcd(D,N)=v\) for every ordered pair, and \(u\ne0\). Thus \(r=N(u)/D(u)\). Substitution back into **both** equations and gcd gives the candidate polynomial. Remove only factors supported on the impossible zeros of \(v,N,D,N-D,p,q\). The resulting monic quartic \(g\) is squarefree in all twenty cases. Finally
\[
 z=uN(u)/D(u),\qquad
 x=-p_2+p(u)q_2/q(u)-u-z
\]
follow from the sum of roots of the monic cubic. The checker verifies in the entire quartic algebra that all denominators are units, the three reconstructed reflections are distinct and nonzero, none equals \(A_*\), and \(p\) is nonzero on all three. No repeated-root or exceptional reconstruction case has been omitted.

Number the five fixed **forward** interior roots in increasing real order, 1 through 5. Rows below specify the later failure \(a\), columns the earlier \(a_0\). Entries count distinct real roots of \(g\); a dash is inadmissible.

| later / earlier | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| 1 | – | 4 | 2 | 2 | 4 |
| 2 | 2 | – | 2 | 2 | 2 |
| 3 | 0 | 0 | – | 2 | 2 |
| 4 | 2 | 2 | 0 | – | 2 |
| 5 | 2 | 2 | 2 | 2 | – |

The Sturm chains and gcds are formed over the exact degree-eight fixed number field. Signs of Sturm leading coefficients use a certified real isolating ball for the primitive element in \((1.7,1.8)\), and the induced increasing order of the five roots is also certified. No tested sign interval contains zero. The transcript includes the variations at both infinities for each pair. This is an intermediate arithmetic spectrum, not a Lean result.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
