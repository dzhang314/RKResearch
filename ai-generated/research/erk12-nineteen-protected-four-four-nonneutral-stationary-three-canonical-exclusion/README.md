# The original stationary four/four chart has exactly two canonical stages in its first seven

**Theorem.** In every original real width-nineteen ERK12 tableau in the stationary nonneutral protected four/four chart, the first seven physical stages contain exactly two canonical stages. They contain **both** distinct nonbinary raws at the later positive fixed root \(a\), the spare, the origin and the dirty second stage. Consequently stages 8 and 9 must both be canonical. At the shared abscissa of physical 4,5 there are only these possibilities:

1. \(2c_3=a\), and 4,5 are the two raws at \(a\); or
2. \(2c_3\ne a\), and 6,7 are the two raws at \(c_6=c_7=a\); 3 and one of 4,5 are canonical, and the other of 4,5 is the spare.

The [original finite-ten theorem](../erk12-nineteen-protected-four-four-nonneutral-stationary-finite-ten-clocks/README.md) leaves exactly two or three canonicals in the first seven. The [third-raw exclusion](../erk12-nineteen-protected-four-four-nonneutral-stationary-third-raw-exclusion/README.md) has already eliminated an \(a\)-raw at 3. To finish, suppose there are **three** canonicals. The sole early \(a\)-raw must be at 6 or 7, and the other of those two is canonical at \(z\); stage 3 is canonical at \(t=c_3\). The remaining canonical and the spare share \(\sigma=2t\) at 4,5. The nonzero clocks \(t,z,\sigma\) are distinct, and all avoid the later fixed root and the three roots of the fixed monic cubic \(p_m(X)=X^3+p_2X^2+p_1X+p_0\).

## One affine quadratic cover includes the possible harmonic degree drop

The stage-3 amplitude fixes \(p=p_m/p_m(t)\). The two canonical harmonic reads at \(t,z\) give \(p_m(z)=p_m(t)(z/t)^2(2-z/t)\). Divide out the known root \(z=t\), which is distinct from the other physical clock. With \(r=z/t\), put
\[
 \alpha=t^3+p_m(t),\qquad \beta=p_0+p_1t,\qquad
 \Delta=\beta^2+4p_0\alpha .
\]
The resulting equation is \(\alpha r^2-\beta r-p_0=0\). Setting \(y=2\alpha r-\beta\) gives
\[
                y^2=\Delta(t),\qquad (y-\beta)r=2p_0 .
\]
The last right-hand side is nonzero. Thus \(z=2p_0t/(y-\beta)\) is valid on **every** finite physical solution, including \(\alpha=0\); no root of a leading coefficient is silently omitted. The cubic \(\Delta\) has leading coefficient \(8p_0\ne0\), so it is not a square in \(K(t)\), for the fixed Lobatto field \(K\). The computation below need not divide by a discriminant or discard a ramified point.

For the construction of the four genuine inputs in the finite-ten proof, take \(D_2(X)=(X-t)(X-z)\) and \(D_3(X)=(X-2t)D_2(X)\). The amplitude of the first raw at \(a\) is now its genuine harmonic value \(v=(a/t)^2(2-a/t)\), which is neither zero nor \(p(a)\); use this value in the interpolation formula for its accessory. The strengthened equations of the third-raw proof remain necessary: their derivation uses the three early canonical sites, one raw and the spare, not \(t=a\). Specifically, if 8,9 are both canonical use the cross-product equations and the zero of the first harmonic advance at 8; if 8 is raw and 9 canonical use the four cofactor triples; if 8 is canonical and 9 raw use the three common-root resultants with that same harmonic advance. These are the exhaustive possibilities since the first honest positive failure is at least stage 10. The raw-eighth cofactor equations do not require full rank.

## Exact veto on both sheets

The replay constructs every necessary equation in \(K[t,y]/(y^2-\Delta)\), clearing only denominators known nonzero at a physical point. Each cleared equation is \(E_i=a_i(t)+b_i(t)y=0\). Named denominator factors are elements of this quadratic algebra, not their norms: a reduction of a rational expression cancels a factor only by an exact division and only when it is already a denominator. The true nonzero guards include the distinct early clocks and nonbinary mismatch, the accessory and fixed interpolation values, and the branch-specific cofactors or raw calibration factors explicitly justified in the third-raw proof.

A necessary parameter polynomial is \(H=a_0^2-\Delta b_0^2\), the norm of the first nonzero equation. The following procedure tests all its roots, including common roots of a guard norm. For each actual nonzero guard \(g=g_0+g_1y\):

* Remove the roots of \(k=\gcd(H,g_0^2-\Delta g_1^2)\) from the remaining \(H\), with all multiplicities, and handle them **separately**. If \(g_1=0\) there then \(g_0=0\), which is inadmissible. Otherwise the two possible sheets have \(y=\pm g_0/g_1\). Only the **positive-sign algebraic expression** \(y=g_0/g_1\) remains after imposing \(g\ne0\); no sign is assumed for its real value. If \(g_0=0\) both sheets give zero guard and neither remains.
* On that surviving sheet discard only the roots where some other true guard \(h=h_0+h_1y\) actually vanishes: test \(h_0g_1+h_1g_0\), **not** its norm. The required equations there are \(a_i g_1+b_i g_0=0\). The implementation verifies that the corresponding finite univariate ideal is the unit ideal.
* On the rest of \(H\), irrespective of sheet, all \(a_i^2-\Delta b_i^2\) and \(a_0b_i-b_0a_i\) must vanish. Their finite univariate ideal is likewise the unit ideal.

Here \(\gcd\) and the guard divisions are over the characteristic-zero field. For each finite univariate ideal, the code certifies the final rank exactly by a good reduction: the specified field map \(w\mapsto4190\pmod{5051}\) is defined on the computed coefficients, and the candidate \(H_*\) retains its full degree. Divide by its unit leading coefficient in the local ring. The reductions of the other generators have gcd one jointly with \(H_*\), so their multiplication images span the free quotient with basis \(1,t,\dots,t^{\deg H_*-1}\) after reduction. Some full-size minor of the combined multiplication map is therefore nonzero modulo the prime, hence nonzero in characteristic zero. The generators span the entire quotient over \(K\), proving the claimed exclusion. This is not an inference from a bounded modular search. Within polynomial arithmetic a pairwise coprimality shortcut is also rigorous whenever at least one input retains full degree (the fixed-size resultant then remains nonzero); nontrivial factors and divisions are checked in \(K[t]\).

For each of the four exact Galois representatives (covering all twenty ordered root pairs), the first norm degrees are **48, 127, 70** in the three chronological cases above. The remaining degrees away from guard norms, retaining multiplicities, are **32, 26, 40**. In the latter two chronologies one genuinely nonempty exceptional conjugate-fibre polynomial requires the separate sheet check, and it passes. No physical early parameter remains. With three early canonicals eliminated, the two stated physical possibilities follow from the [two-canonical accounting](../erk12-nineteen-protected-four-four-nonneutral-stationary-two-canonical-finite-nine/README.md#2-a-single-free-abscissa-parameter-in-each-physical-inlet).

This is a necessary original-coordinate structural theorem; the four two-canonical clock families remain, and it does not improve the unrestricted real interval. Written proof plus exact arithmetic, not native Lean. With python-flint 0.9.0:

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B check.py | diff -u check.expected.txt -
