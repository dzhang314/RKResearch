# Corrected actual-row proof of the zero-marker seven/nine obstruction

**Restoration.** This append-only packet replaces the arithmetic certificates in the [six-quiet zero-marker chronology](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-zero-marker-clean-seven-nine-exit/README.md) and its [singleton uniform-cubic transfer](../erk12-nineteen-aligned-five-seven-two-escape-core-uniform-cubic-zero-marker-zero-seven-nine-transfer/README.md). Their scoped conclusions are restored, not expanded: with zero marker and the stated real singleton-\(d\) uniform-cubic core, literal \(v_7=v_9=0\) is impossible. In particular the prior six-quiet chart and the eligible \(\mu\ne0\) branches retain the same exclusions. The historical checksummed files remain unchanged, but their old candidate cubics and numerical counts must not be used. Unrestricted real ERK12 remains **19–20**. These are exact written proofs and replays, not native Lean certificates.

## 1. Source of the error and what does not change

Recall the normalized rows \(X=c/t,\ V=v/v_3,\ W=w/(t^2v_3)\), with \(W=N((X-1)V)\) and \(N=A/t\); \(\ M\) is the five-input evaluation matrix on original physical3–7. In the older replay the adjustment to the value of \(W\) at a new receiver used the **donor's \(W\)-read**, i.e. the donor's advance of \((X-1)V\). The correct adjustment uses the **donor input read \((X-1)V\)**. They are not interchangeable. The original proof text described the input correction, but the old program had used its advance.

The first-seven and first-eight calculations do not use that adjustment. They separately follow from the actual quadratic through quintic primitives and their lower five-input inverse, and are checked again here. The Hermite cutoff for fresh clean8 uses only those flags and remains valid. In particular \(V_7=0\) implies the original clean7 has \(X_7=S=X_6\) and \(W_7\ne0\), and stage8 must have nonzero \(V_8\). Its clock \(r\) differs from \(1,2,S\), since a repeated nonzero \(V\)-clock there would reproduce the old padded row under the invertible five-input recovery. A numerical \(r=0\) is not initially forbidden.

The earlier transfer to the uniform-cubic chart needs only singleton \(d\), the true \(F_5,F_6\) flags of the core, the uniform nonzero-\(v\) fit, and the zero terminal marker. No six-quiet or special weight count enters the corrected forward calculations. In the narrow chart these hypotheses are already established.

## 2. Derive the correct donor columns

Let \(b(X,V)\) denote the five **input values** at a physical donor, and let \(g(x,v)\) denote the five **required advances** at a receiver. A receiver at \((x,v)\) using only those first five donors has tap vector \(M^{-1}g(x,v)\). If it also has a tap \(\tau\) to an additional donor, whose input column is \(b(r,V_8)\), its old five taps are
\[
                    M^{-1}\bigl(g(x,v)-\tau b(r,V_8)\bigr).
\]
For any input row \(f\), let \(f_0\) record its five old donor reads and \(f_8\) its actual read at the new donor. Relative to the five-tap reconstruction, the extra advance of \(f\) per unit tap is \(f_8-f_0^{\mathsf T}M^{-1}b(r,V_8)\). In particular put \(u=(X-1)V\). The extra \(W\)-read per unit tap is \(u_8-u_0^{\mathsf T}M^{-1}b(r,V_8)\), with \(u_8=(r-1)V_8\). This is the stated correction, not \(W_8-u_0^{\mathsf T}M^{-1}b(r,V_8)\).

For the three genuine grade-six tests \(f=X^5,X^2V,W\), use exactly the true affine \(W\)-multipliers \(L_f\) calibrated from clean5 and clean7, and the correct scalar primitives \(s_f\). At a new clean receiver \(x\), the three donor corrections \(f_8-f_0^{\mathsf T}M^{-1}b(r,V_8)-L_f(x)[u_8-u_0^{\mathsf T}M^{-1}b(r,V_8)]\) constitute the column \(A(r)+V_8 B(r)\). The actual \(W_8\) remains the **correct** \(f_8\) in the third test \(f=W\). Only its use in place of the input \(u_8\) was erroneous. Denote the three base differences by \(D(x)\) as in the earlier proof. The actual equations at clean9 are
\[
                     D(x)+\tau A(r)+\zeta B(r)=0,\qquad
             \tau=N_{9,8},\quad \zeta=\tau V_8 .
\]
The polynomial degrees in \(r\) of \(A,B\) are at most five and two.

## 3. Exact doubled old factors and the corrected single new clock

At either \(r=2\) or \(r=S\), the old five donors have two genuine statuses, with \(V=0\) and with a distinct nonzero \(V\). At both statuses the correction is identically zero: the true donor input, true \(f\)-read, and true \(u\)-read are old reads already exactly interpolated by the invertible old basis. The correction is affine in the donor \(V\); hence **both** \(A\) and \(B\) vanish identically at each of those two scalar labels. Each cross-minor therefore has two factors at \(2\) and two at \(S\). At \(r=1\) there is an old raw donor giving proportional \(A,B\), and at \(r=0\) one has \(A(0)=0\). Consequently the common *exact* factor is
\[
                      J(r)=r(r-1)(r-2)^2(r-S)^2 .
\]
Since the cross-minor degree is at most seven, dividing by \(J\) leaves degree at most one. This applies to both the repeated and the new clean9 tests.

For repeated clean9 labels \(x=0,2,S\), \(D(x)=0\). At the new good place all the deflated linear minors have unit leader and constant gcd. Thus \(A,B\) have full rank off the old factor roots, and the actual extra tap is zero. The possibilities \(r=1,2,S\) were already ruled out for a repeated nonzero \(V\)-read. At \(r=0\), at least one \(B(0)\ne0\); because \(V_8\ne0\), the zero extra tap still follows. The repeated clean9 row would therefore be an actual padded duplicate.

When \(x\) is a new clean9 label, the exact symbolic determinant has the sharper factorization
\[
 \det\!\left[\frac{D(x)}{x^2(x-2)(x-S)},A(r),B(r)\right]
 =
 -\,\frac{5 J(r)(x-r)}{12(3S^2-15S+20)}\Gamma(S,x),
\]
where
\[
 \Gamma(S,x)=
 (-9S^3+21S^2+8S-20)x+
 (6S^2-18S+8)x^2+
 18S^3-66S^2+60S .
\]
The two-old-label and zero guards make all displayed receiver divisors legal. The replay verifies the symbolic rational identity independently of the fixed-place computation. The nonzero linear leader at all sixty new fixed tuples proves \(\Gamma(S,x)\ne0\) there. If \(r=0\), the checked rank of \(D,B(0)\) rules out the actual equations; \(r=1,2,S\) are forbidden. It follows that **\(r=x\)**: the only possible raw8 is paired in clock with the fresh clean9, rather than belonging to the old cubic list. The two-column unit minor fixes \(\tau,\zeta\), both units at the good place; thus it fixes \(V_8\) and the two original rows. The real early rank and the six-quiet or uniform-cubic hypotheses are not changed by this calculation.

## 4. Corrected literal10 gates and independent original-row check

For a prospective 10 use the same five-input inverse with two further actual taps to donors8 and9. Now the \(W\)-rebates use the correct input reads \((r-1)V_8\) at donor8 and \(0\) at donor9, not their \(W\)-reads. At a repeated clean label, the corresponding earlier padded row is already a solution; two-column rank makes it the only one. At each of the remaining fixed clean labels, the three-by-three compatibility determinant is nonzero.

For a new nonzero \(V\)-clock at 10, interpolate the true cubics \(\mathcal V\) and \(\mathcal M\) from the four earlier nonzero \(V\)-sites as before. All denominators are actually units after the changed prefix reconstruction. The deflated quadratic of \(F(tX)-\mathcal V(X)\mathcal M(X)\) has a unit leader, simple roots and the stated old-label and \(\mathcal V\)-coprimality guards. All its candidates fail an original grade-six compatibility determinant. At a repeated nonzero \(V\)-clock the uniform value and the actual rank force the earlier padded row; the exact repeated-label tests are included for the wider transfer.

The replay independently assembles the actual triangular normalized rows through 9, checks their strict support, advances \((X-1)V\) directly, and reproduces the true rows at literal9 without using the residual formula. It also verifies every stage-10 conclusion by a separate direct matrix: its first five equations are the original input evaluations on physical3–9; the final three use the complete original inputs \(f_j-L_f(y)(X_j-1)V_j\) with right side \(s_f(y)+V_yP_{3,f}(y)\). For genuine new clocks the augmented eight-column matrix has rank eight, ruling out a seven-tap solution. For repeated clocks the seven-tap matrix has rank seven; the known earlier padded row is forced. This independent check does not reuse any formula for a post-interpolation \(W\)-rebate.

At split prime **1609** the five fixed \(D_5\)-roots are \(256,464,805,1146,1354\), with unit leader and simple distinct roots. There are sixty repeated-nine linear gcd tests and sixty new-nine prefixes (one each), 240 repeated and 120 fresh clean10 tests, 240 repeated raw10 rank tests and 120 fresh raw10 quadratic candidates. Fixed labels reduce without collisions. The actual new paired clock \(r=x\) is already fixed and integral; the prefix recovery uses only verified unit inverses, and the new raw10 quadratic's unit leader guarantees integrality of its candidate roots before reduction. The quadratic residue extension contains all of them. No arbitrary tap or amplitude was assigned a residue. All counts pass in the corrected program, including the independent original-row matrices.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
