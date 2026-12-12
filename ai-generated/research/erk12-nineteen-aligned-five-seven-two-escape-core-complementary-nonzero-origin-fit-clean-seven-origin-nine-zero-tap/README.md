# A nonzero raw eighth does not feed a raw origin ninth

**Theorem.** In the real nineteen-stage aligned full-spread two-escape multiclock core with \(Bv=0,\ \mu\ne0,\ N_1(X)=\nu X\) and \(\nu R_3(0)\ne0\), suppose physical7 is clean, physical8 is raw at a nonzero clock, and physical9 is raw at numerical origin. Then the actual coefficient \(A_{98}\) vanishes. Thus simultaneous permutation of rows, columns and weights at positions 8,9 is still explicit, has all the same elementary weights, and transfers this configuration to the raw origin8 branch. No condition on \(\lambda\) or on either geometric origin fibre is used. This is an exact original-row theorem, not native Lean. By itself it does not change the unrestricted real interval 19–20.

## 1. Use the original three grade-six equations at origin

Use the [corrected paid normalization](../erk12-nineteen-aligned-five-seven-two-escape-core-uniform-cubic-zero-marker-seven-nine-corrected/README.md) and [original ordinary-silent inventory](../erk12-nineteen-aligned-five-seven-two-escape-core-complementary-nonzero-marker-two-pairs/README.md#1-earn-the-eight-living-labels-before-pooling). Put \(t=c_3\ne0,\ X=c/t,\ V=v/v_3,\ W=w/(t^2v_3)\), and \(S=X_6=X_7\), \(r=X_8\ne0\). The early harmonic and clean heads use only the genuine lower flags and singleton \(d\). In particular \(S\notin\{0,1,2\}\), \(r\notin\{1,2,S\}\), the five old donor columns at \(3,\ldots,7\) form the paid frame at labels \(1,2,2,S,S\), and
\[
 \mathcal V(X)=\frac{X[(S-4)X^2+6X-2S]}{2-S}
                     +\kappa(X-1)(X-2)(X-S).
\]
Here \(\kappa\ne0\) because \(R_3(0)\ne0\), and \(\mathcal V(r)\ne0\) because physical8 is raw. In contrast to the [two nonzero raw clocks test](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-nonzero-raw-nine-conic-zero-tap/README.md), the receiver clock here is exactly zero, so no formula that divides by it is used.

On the paid frame, each of \(F=X^5,X^2V,W\) has an actual grade-six advance \(s_F+VP_F+WL_F\). The two clean rows 5 and 7 fix its affine \(L_F\). The three old raw rows 3,4,6 interpolate a quadratic part \(P_F^0\) in the cubic \(P_F\); the actual raw8 equation fixes the remaining coefficient of \(U=(X-1)(X-2)(X-S)\) without a pole because \(U(r)\mathcal V(r)\ne0\). Eliminate the old five taps in physical9 but keep the additional literal tap \(A_{98}/t\). In the original equation, its added driver coefficient is the difference between the actual input \((r-1)\mathcal V(r)\) and its old paid interpolation, exactly \(-5rU(r)\), not the ninth \(W\)-advance.

Concretely, let \(I_F\) denote the five-old-donor base advance and \(\Phi_F=(I_F-s_F-W_0 L_F-\mathcal V P_F^0)/U\) on the raw profile. The numerator vanishes at the three old raw anchors, so this quotient is polynomial in the trial clock. The base residual at \(X=0\), after also calibrating at \(r\), is \(2Sr/\mathcal V(r)\) times
\[
 d_F=\left.\frac{\Phi_F(X)\mathcal V(r)-\Phi_F(r)\mathcal V(X)}{X-r}\right|_{X=0}.
\]
Write \(e_F\) for the added tap coefficient after dividing by \(U(r)\). Both removed common factors are nonzero, so the three two-column minors of \((d_F,e_F)\) vanish. Conversely \(d_F=0\) for all three tests and one nonzero \(e_F\) force the true tap to vanish. The replay constructs these evaluations directly from both the actual paid input matrix and its required advance column.

## 2. Both exact algebraic branches force a nonzero added column and zero base

Put \(T=3S^2-15S+20,\ Q=3S^2-13S+18,\ d=3S^3-15S^2+24S-4,\ n=2SQ\), and \(\chi=9S^3-39S^2+50S-12\). The three minors, after clearing nonzero paid denominators and removing the common \(S\kappa\), are quadratics in \(\kappa\). The gcd of their three pairwise \(\kappa\)-resultants is, up to a nonzero rational constant,
\[
                (S-2)^8 r^6(r-2)^4(r-S)^4\,\chi\,(dr-n).
\]
The resultants are all zero at any actual common root, even if some specialized leader drops. The displayed guards therefore force \(\chi=0\) or \(dr=n\).

If \(\chi\ne0\), the latter equation forces \(d\ne0\) since \(S\ne0\) and \(Q>0\) over the reals. Substitute \(r=n/d\). The three numerator polynomials share a factor affine in \(\kappa\) whose two coefficients have constant gcd. After dividing this common factor the gcd of the new resultants is a nonzero constant times \(S(S-2)^2(S-1)TQ^2\chi\); none of these factors can vanish here. The common affine factor must therefore vanish, and its \(\kappa\)-leader is nonzero at any root because its two coefficients are coprime. At the exact recovered \(\kappa\), all three actual \(d_F\) vanish, while the three numerator polynomials for \(e_F\) have gcd a nonzero constant times \(S^2Q\). Hence at least one added coefficient is nonzero.

If \(\chi=0\), work in the exact cubic coefficient field, not a finite field. A difference of two minors is, after removing a nonzero constant and \(r^3\), linear in \(r\) and has a unit leader. It fixes \(r=(18S^2-63S+90)/17\). A nonzero linear remaining equation fixes \(\kappa=-27S^2/32+153S/16-9/8\). The exact original-base coefficients all vanish there, while the first added coefficient is nonzero, by a gcd check in the cubic field. This covers every embedding of the field and does not impose an extra real sign or numerical order on the clocks.

Both branches prove the true adjacent tap is zero. Swapping the two actual rows and columns then introduces no above-diagonal entry, because the only interdependence that could obstruct this adjacent swap is this zero entry. The simultaneous swap of the weights preserves the elementary weight of every rooted tree by permutation covariance, so this is a transfer of actual tableaux, not just a resemblance of row equations.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
