# Integral singular \((4,25)\): compensated old donors and the actual twelfth

**Theorem.** In the paid zero-affine regular real nineteen-stage \(F\) chart, no actual point has \(t\equiv4,\ r\equiv25\) at one place over 47. The old harmonic and late quadratics have the **same reduction**, but their actual distinct and nonoverlapping clocks remain the ones in the original chart. This proof does not exclude the \((32,14)\) common-pole disc, cases with actual old-factor overlap outside the chart, or the unrestricted interval **19–20**. Written exact proof with arithmetic replay, not native Lean.

Use the [original old-clock and tenth equations](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-generic-finite-scales/README.md), the [symmetric physical eleventh/twelfth calibration](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-symmetric-regular-f-projection/README.md), and the [common exact calibrated row formulas](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-genuine-cubic-silent-distinct-distinct-zero-affine-exact-resultant-degree/README.md). In the actual chart the old harmonic and late quadratics \(Q,\mathcal T\) have distinct roots, none of the actual late roots is a root of \(Q\) or the literal label \(1\), and the full paired label \(2\) is unavailable for a new row. These are actual statements; no distinctness is inferred from residue. The polynomial factors divided out below are precisely the ones specified, not all coincidences in residue.

## 1. Cancel old-label factors before reducing

For an affine feature \(g(X,V,W)\), write \(g_h=g(X,f(X),w_h(X))\) and use the literal head \((1,1,0)\) at \(X=1\). In a harmonic coefficient pair, replace \(g_h\) by \((g_h-g_h(1))/(X-1)\) before reducing modulo \(Q\). This is a polynomial quotient. At the actual harmonic roots the old two rows are equivalent to the new ones once the literal row is retained, since the roots do not equal \(1\). Likewise, in the old interpolants the harmonic datum has a presentation \(N_g/f\), and the linear literal interpolant \(L_g\) agrees with it at \(1\). Divide \(N_g-fL_g\) by \(X-1\) exactly and invert only \(f(X)(X-2)\) in the \(Q\) quotient. In particular we never invert an artificial residue separation \(Q(1)\).

For the late quotient use the exact original identities
\begin{equation}
 S\coloneqq(X-1)Q,\qquad
 h\coloneqq Z_*/X,\qquad
 V_T-f=S/h,\qquad
 W_T-w_h=(V_T-f)(W_*h-m),\qquad
 W_*\coloneqq (X-2)a(X-r)/12 .
\end{equation}
Here \(Z_*\) is the original second secant and \(a\) is the original harmonic leading parameter. The last two identities follow from the safe secant and \(N-Df=S a(X-r)\), together with \(W_T=P-mV_T\). The auxiliary \(h\) in this formula is an expression on the two actual late donors, not a replacement of either clock. At the actual donors \(X\ne0,2\), \(S\ne0\), and \(Z_*\ne0\), so \(h\) and \(V_T-f\) are nonzero. In the two-variable residue calculation \(X\) and \(X-2\) remain units modulo \(\mathcal T\).

In each calibrated late ratio \( (A_i+B_iV_T)/(K_0+K_1 V_T)\), the canonical terms \(A_i+B_i f\) and \(K_0+K_1 f\) are divisible by \(S\); they vanish at the literal and harmonic data by the corresponding interpolants. Divide these terms in the polynomial ring, then compute the ratio using
\[
    \frac{h(A_i+B_i f)/S+B_i}{h(K_0+K_1 f)/S+K_1}.
\]
Only its displayed compensated denominator needs to be a unit modulo the late quadratic for the residue computation. The actual \(S\ne0\) is needed for equivalence. The normalized two late squares are obtained by multiplying each true equation by \(h^2/S\) and cancelling the canonical harmonic terms before taking the \(T\)-remainders; their two-by-two determinant is a unit in this disc.

A useful general form of the same normalization uses the original driver rebate
\begin{equation}
 \Delta_X\coloneqq \frac54 (X-2)(V_T-f(X)).
\end{equation}
For \(g=g_0+g_V V+g_W W\), subtract the known harmonic remainder \(g_h\bmod S\) from the late calibration row. The resulting row coefficient divided by \(\Delta_X\) is exactly
\[
 \frac{h\,\operatorname{quo}_S(g_h)+g_V+g_W(W_*h-m)}
      {(5/4)(X-2)} .
\]
Here \(\operatorname{quo}_S\) is polynomial quotient, so the subtraction of the remainder is implicit. Its evaluation depends on the integral compensated quantities, not on recovering unweighted tap coefficients by an inverse Vandermonde in residue. The harmonic remainder represents a combination of the actual literal and harmonic rows, so the same operation is applied to the right-hand side of any calibration. For a donor residual that already vanishes at those old rows the remainder is zero. The formula also applies when \(\bar S=0\), without ever dividing by that residue.

## 2. Move the two physical weighted moments past each new donor

Let \(c=(X-2)(N-DV)/12\) for the current row, and write \(c_j=W_j-W_0(X_j,V_j)\) for an earlier donor. The lower marker gives \(\sum_j\tau_j\Delta_j=c\). The exact combination with coefficients \((3/2,3/2,1)\) of the three calibrated rows gives
\[
                   \sum_j\tau_j(X_j\Delta_j+c_j)=Xc .
\]
The replay checks the underlying polynomial identities in the generic field: the blended \(A,B,E+FV,\ell\) are \(K_0,K_1,(X-2)\Delta,1\), respectively. Thus neither of these moment equations is an extrapolation that treats a true donor as one at the current clock. The extra term \(c_j\) is essential for the fresh tenth and eleventh donors. At the two actual old late donors \(c_j=0\).

For the old two donors, the weighted unknowns are \(\sum_{j=y,z}\tau_j\Delta_j\) and \(\sum_{j=y,z}\tau_j X_j\Delta_j\). The two displayed equations express them in terms of \(c,Xc\) and the later actual taps. Conversely, in characteristic zero these weighted unknowns determine the original two taps because both \(\Delta_j\ne0\) and the two actual old clocks are distinct. After substituting the moments, the remaining head and constant columns are exactly divisible by \(X-2\); the column scaling is done as polynomial division, not by inverting \(\bar X-2\).

At \((4,25)\) the original unit-led \(B_{10}\), independently of the reduced determinant of an unnormalized donor system, reduces to \(8(X^2+14X+20)\). This irreducible quadratic covers both possible tenth residues. Write \(Y\) for its root in the quadratic residue field. Both original head pivots are units, and the marker/moment equations give the integral true head and two weighted moments with reductions \(19Y,\ 9-21Y,\ 21Y-3\). The compensated old late squares have unit determinant and give \(k=17,\ u=22\), consistent with the actual tenth square. No original tenth pivot is inferred merely from an old clock coincidence modulo 47.

## 3. The paid eleventh and twelfth

After the two moment substitutions, each lower head column has degree at most two, the constant column has degree at most five, and the later tap columns are constant in the receiver clock. Indeed before the exact division by \(X-2\) those degree bounds are three and six, retained when subtracting the moment terms because \(D,N\) have degree at most one and four. Thus two calibrated original rows supply the eleventh coefficient determinant \(D_{11}\) and head numerator \(H_{11}\), of degrees at most two and five. The square cleared with these two polynomials has degree at most ten: \(P,m,R\) have degrees at most five, two, three respectively, and the square's \(W\)-coefficient is linear. Dividing by the six old factors leaves degree at most four in characteristic zero. Their reductions are coprime, and the determinant is a unit at every reduced label of \(1,Q,\mathcal T,X_{10}\). The earlier actual rows, padded by zero later taps, therefore exclude every **exact** repeat of those clocks: at an exact repeat the head, later taps and two old moments are uniquely fixed by the corresponding earlier row. The original old input inverse then gives the same padded actual row, forbidden in this chart. Label \(2\) is already the filled pair. No factor at \(X=0\) is discarded. These repeat checks are separate from the residue factors of the quadratics.

The original eleventh square after exact removal of those six padded factors has a unit quartic leader. The true eleventh clock is integral and its coefficient solve is a unit over the entire quartic residue algebra: the norm of \(D_{11}\) there is \(17Y+6\ne0\). This accounts for all geometric eleventh roots, and supplies its actual head and the scaled tap to tenth, then its two true weighted old moments from the same marker/combined equations.

For the actual grade-seven fit, use the normalized affine feature formula of §1 on the two late rows, including their right-hand sides. The nine-row determinant has norm \(-14Y-12\ne0\), so the reconstruction is integral at every eleventh residue. Apply both moment substitutions to the original three lower and three grade-seven rows at twelfth, with the actual tenth and eleventh donor drivers. In each new grade-seven row the head and constant columns have degree at most four and seven before normalization (respectively at most three and six afterwards), and the two extra taps are constant in the receiver clock. An original four-row augmented determinant therefore has degree at most nine. After exact division by the seven padded factors \((X-1)Q\mathcal T(X-X_{10})(X-X_{11})\), its quotient has degree at most two in characteristic zero, and the replay checks a unit quadratic leader (norm \(12Y-3\)). For these label factors the replay verifies a unit original coefficient solve at the literal \(1\), on both quadratic factors, at the tenth and at the eleventh. Thus an actual repeat at any of them would again give the uniquely determined padded duplicate. This argument does not identify the two old quadratics over characteristic zero because their reductions agree. Monic division by their product is valid including its repeated residue factors.

The true twelfth coordinate is therefore integral and satisfies the quadratic and each original divided square. Their quadratic resultants have multiplication norms \(23-22Y,\ 11-16Y,\ -5Y-12\), all nonzero in the actual tenth residue field. A true eleventh/twelfth pair would evaluate one of these resultant elements to zero. That is impossible for a unit in the quartic algebra. This excludes both tenth conjugate branches and all extending residue choices, without using unit inversion of any unnormalized old donor block.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
