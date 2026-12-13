# An exact quartic-centre first class for the remaining both-poles support

**Held selector, unrun.** Test only the single fixed quartic
\[
 h_4(T)=T^4+7T^3+28T^2+16T+10,\qquad \bar r=0
\]
from the [original guarded both-poles support receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-rank-zero-delta-support-selector/receipt.txt), in the shared paid real regular nineteen-stage zero-affine \(F\) chart at \(47\). Check for an exact common centre, then take the first genuine characteristic-zero classes in its two polynomial coordinates, and test both their ordinary rank equations and the exact both-poles kernel shape. A surviving direction is necessary only. This has no implication for unrestricted real ERK12, still **19–20**.

## 1. Why this is the fixed chart and which coordinates are exact

The global receipt has nine geometric pairs on five factors. The three rational pairs \((33,2),(38,2),(4,35)\) are excluded by the [exact original two-disc theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-leftover-two-exact-initial-complete/README.md) and the [actual tenth-square pivot theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-augmented-square-discs/README.md), respectively, with the same chart guards. The two conjugate \(r=2\) pairs are excluded by the [verified quadratic first-class receipt](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-leftover-two-quadratic-initial-selector/receipt.txt), including both finite and pole directions. Thus the **only** remaining geometric support for both new poles in this paid scope is the four conjugates of \(h_4\) at \(\bar r=0\). The rational proofs exclude pairs of residues in arbitrary extending residue fields, not just rational places. This join is not a closure of any different paid, singular, nonaffine, or unrestricted chart.

Use the fixed exact quartic
\[
\begin{split}
 Q_t&=528t^4-528t^3+180t^2-24t+1,\\
 w(t)&=(tQ_t'(t)+2Q_t(t))/3168\\
     &=(3168t^4-2640t^3+720t^2-72t+2)/3168 .
\end{split}
\]
The [earlier secant identity](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-odd-m-pole-leftover-zero-guarded-axis-projection/README.md) is \(W=V_0-L=20t(tQ_t'+2Q_t)\). Here it supplies only the exact polynomial and its sign/convention: the earlier odd-degree \(m\)-pole exclusion cannot eliminate an even quartic or supply a valuation of \(m\) in this chart. The checked monic reduction of \(w\) is \(h_4\), with unit leader before normalization \(3168\equiv19\bmod47\). This determines a genuine degree-four auxiliary field: monic factorization over \(\mathbb Q\) would have coefficients integral at \(47\) (by integrality of the roots and of their symmetric polynomials), hence would give a monic factorization of the preserved degrees modulo \(47\). The reduction is irreducible and separable. No actual scale is assumed equal to an auxiliary centre.

In the shared paid scope \(t,r\) are integral, \(t\), the filled marker, and the evaluated degree-36 \(r\)-leader of \(F\) are units. The driver checks these residue guards at precisely the fixed scale algebra. The [literal characteristic-zero chart ingress](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md#1-construct-the-integer-polynomial-tests-only-on-the-paid-subchart) has \(r\notin\{0,2\}\). Thus \(s=r\) is a **nonzero actual** element of positive valuation; the hypothesis is \(\bar r=0\), not actual \(r=0\). Also \(v(w(t))>0\), with \(v(0)=+\infty\). There is no assumption of a unit from any other old rational calibration.

## 2. Exact axis test and exact first classes, not a residue Taylor test

Take \(F,M\) as the canonical primitive integer polynomial and **one common** twelve-entry primitive integer matrix. They are reconstructed by the [verified integer-normalization prefix](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-singular-late-product-pencil-discs/replay.py), before its unrelated shifted late-product test, which itself reconstructs the stock exact source once, before any minor or resultant. No new characteristic-zero determinant construction or factor projection is run. For each polynomial \(P\) write \(P(t,r)=\sum_j p_j(t) r^j\). For every nonzero \(p_j\), use exact monic division by \(w\) over \(\mathbb Q\) to obtain the greatest \(e_j\) such that \(p_j=w^{e_j}v_j\), and a nonzero remainder \(c_j=v_j\bmod w\). The driver checks this multiplication back and the degree of every nonzero remainder. The \(j=0\) remainder before removing powers tests exact vanishing at every root of \(w\): \(p_0=0\) or \(e_0>0\) gives zero; otherwise the nonzero degree-\(<4\) remainder is nonzero at every root of irreducible \(w\). Report exact centre vanishing for \(F\) and all twelve entries, independently of their already known zero reductions. No presumed centre is required for the subsequent checks; order zero and identically-zero specialized first classes are allowed.

Let \(n_P=\min_j(e_j+j)\). Exact division gives
\[
 P(t,r)=\sum_{e_j+j=n_P} c_j(t)w(t)^{e_j}r^j
          +\sum_{e+j>n_P} h_{e,j}(t) w(t)^e r^j .
\]
Every displayed coefficient lies in \(\mathbb Z_{(47)}[t]\): monic division by \(w\) preserves coefficients in \(\mathbb Z[1/3168]\), including the final quotient in the remainder identity \(v_j=c_j+w \cdot u_j\). The second sum is a finite polynomial identity whose terms have higher **true** \((w,r)\)-weight, not just higher reduced order. Use \(n_F\) for \(F\), but \(n_M=\min_{i,j} n_{M_{i,j}}\) for the **entire** matrix, giving a zero entry of the first matrix class when that entry's own order is higher. No individually normalized entries are combined in a minor. Original bidegrees are \((126,36),(131,33)\); the original \(F(t,0)\) has degree \(60\), so \(0\le n_F\le15\) and \(0\le n_M\le65\). No first order is inferred from a reduced degree.

For \(v(w(t))\ge v(r)\), including exact \(w(t)=0\), use \(z=\overline{w(t)/r}\). Divide \(F\) by **actual** \(r^{n_F}\) and all \(M\) by **actual** \(r^{n_M}\) before reduction. The higher weight terms vanish for any positive real valuation, even at ramified places. This gives the univariate \(F_0(z),M_0(z)\) from the simultaneous homogeneous classes. For \(v(w(t))<v(r)\), independently divide by the corresponding actual powers of \(w(t)\) and set \(r/w(t)=0\) in residue: the value is the homogeneous \((w,r)=(1,0)\) direction. These are the only two valuation alternatives. The pair \((w,r)=(0,0)\) in characteristic zero cannot be actual because \(r\ne0\). The finite quotient \(z\) may lie in any extension of the fixed degree-four residue field. A gcd equal to \(1\) excludes such roots in **every** extension. The zero input ideal is retained as all directions. The result is simultaneous on all four conjugates since both data and coefficient evaluations commute with Frobenius.

## 3. True kernel shape and independent conclusions

The original exact canonical matrix has rank at most two at an actual point; a common scalar normalization preserves its vanishing maximal minors. At both new poles the [true normalized kernel](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-local47-both-poles-canonical-five-entry-valuation-ladder/README.md#1-exact-pole-normalization-and-forward-reciprocals) is the genuine quadratic
\[
                      Q_p(Z)=(1-Z/z_\rho)(1-Z/z_y)\equiv1.
\]
It lies in the kernel of the **actual** matrix after the actual filled-factor removal and is valid with nonzero common scale even if the original or new normalized residue matrix is zero. Thus the first column of the normalized matrix also vanishes in reduction; this adds four equations without a rank or minor division.

For finite directions the driver computes the gcd of \(F_0\) and the four maximal minors, then the stronger gcd with the four first-column reads for only the both-poles scope. It separately reports the corresponding five and four pole-direction values. If both finite and pole alternatives fail already for the ordinary rank equations, this excludes the entire paid quartic residue disc. If they fail only after the first-column test, this excludes both poles on the quartic (and, joined with §1, the both-poles branch in the shared paid chart). A zero coefficient, surviving gcd or incomplete execution is not an exclusion. No further order, alternate field, reconstruction, or slope search is attempted; the fixed field sees this gcd directly.

The exact prefix plus quartic class have a single 120-second cap, the fixed residue field at most 12 seconds, hard 137-second external timeout, a 3 GiB address-space cap and a 64 KiB regular-file cap. One optional argument names only the same hash-verified canonical research parent. Execute only after independent review:

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    timeout --signal=TERM --kill-after=2s 137s python -B replay.py
