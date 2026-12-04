# The ninth stage must use the eighth in every stationary four/four tableau

**Theorem.** In the original real width-nineteen stationary nonneutral protected four/four ERK12 chart, the actual matrix entry \(A_{98}\) is nonzero. Therefore, in the two repeated-clock inlets \(c_8=0\); in the two distinct harmonic inlets \(c_8\) is the unused third harmonic root, not a repeated selected root. The harmonic quadratic degree-drop inlet is impossible. No positivity of individual tableau entries is assumed.

Suppose \(A_{98}=0\). By the [ninth-stage commutator](../erk12-nineteen-protected-four-four-nonneutral-stationary-ninth-commutator/README.md), the early parameter belongs to one of the four small finite sets there. Use its notation: \(x=c_8,y=c_9\) are distinct fresh canonicals, \(D_2\) vanishes at the two earlier canonical clocks, \(s=(\mu_1,\mu_2,\mu_3,a)\) are the fixed sites, and \(F_0,F_1,F_2,B=J^2D\) are the models of the four advances. All four advances are zero through 9. The column of model \(B\) is also zero through 10 by the commutator. A tenth-stage fixed failure would therefore require \(B(e)=0\); the only other possible tenth stage is fresh canonical.

To test that alternative **without guessing** the eighth or ninth clock, put \(P(X)=(X-x)(X-y)\) and \(G(X)=\prod_j(X-s_j)\). Each advance's canonical trace is \(D_2 P H_f\), with \(\deg H_f\le2\), and
\[
             H_f(s_j)=\frac{d_j f(s_j)}{D_2(s_j)P(s_j)},\qquad
             (d_1,d_2,d_3,d_4)=(1,1,1,\xi),\quad \xi\ne0 .
\]
All denominators are nonzero. The cubic coefficient in the four-node interpolation of a quadratic is zero. Thus the matrix \(M=(f(s_j))\) kills the row of weights \(d_j/[G'(s_j)D_2(s_j)P(s_j)]\) viewed as a column.

Choose any three rows of \(M\) and let \(g_j\) be their alternating column-deletion minors. If the three rows have rank three, their kernel is one-dimensional, so these minors are proportional to the displayed nonzero weights. Write \(A_i=g_iG'(\mu_i)D_2(\mu_i)\) for \(i\le3\). The quadratic \(R=r_0+r_1X+r_2X^2\) interpolating \(R(\mu_i)=\prod_{j\ne i,,j\le3} A_j\) is proportional by a nonzero scalar to \(P\). Likewise, the quadratic \(K_f\) interpolating \(f(\mu_i)g_iG'(\mu_i)\) is proportional to \(H_f\) by the same scalar for every row \(f\). Only the three \(\mu_i\) appear, so no numerical value for \(\xi\) is needed.

If 10 is fresh canonical at \(z\), then \(K_B(z)=0\). The three clean inputs can reach 10 only from 8 and 9; their rows there are common multiples of \((1,x,x^2)\) and \((1,y,y^2)\). Consequently \(r_2K_{F_2}(z)+r_1K_{F_1}(z)+r_0K_{F_0}(z)=0\). The fixed-size resultant of this quadratic and \(K_B\) must vanish. The same resultant necessarily vanishes if the three selected rows have lower rank: then all four minors, and thus all the constructed polynomials, are zero. The criterion therefore works without a hidden nonzero-minor assumption.

The exact finite check excludes **both** types of tenth stage. In the repeated-spare, double-raw and first-spare cubic inlets the early polynomials have degrees 3, 5, 1 respectively. The earlier characteristic-zero polynomials retain their degree modulo the verified prime. \(B(e)\) is coprime to each and the four quadratic resultants jointly generate the unit ideal on each finite parameter quotient: this follows from the verified modular gcd by the finite multiplication-rank argument in the [three-canonical exclusion](../erk12-nineteen-protected-four-four-nonneutral-stationary-three-canonical-exclusion/README.md#exact-veto-on-both-sheets). Only the previously justified physically nonzero factors are cut. The separate harmonic degree drop already had no zero-tap candidate.

For the distinct-spare inlet, the old degree-two condition on \(\sigma\) is exactly divisible by \(\sigma\), which is physically nonzero. The remaining linear factor has unit leading and constant coefficients over the full fixed quadratic algebra for the other harmonic clock. At its root the code checks in characteristic zero that \(B(e)\), and the sum of the four resultant tests with coefficients 1, 2, 4, 8, are units **on both sheets**. Every calculation covers the four exact field orbits of all twenty ordered fixed-root pairs. No tenth stage remains under a zero tap, proving the theorem. Necessity of the eighth clocks is now the nonzero-tap part of the commutator theorem.

This does not exclude a nonzero ninth tap, produce a tableau, or change the unrestricted real stage bound. Written proof and exact computation, not native Lean.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
