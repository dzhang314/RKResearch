# Shared affine marker: two clean middle rows force the last raw at stage 10

**Theorem.** In the real width-nineteen aligned full-spread two-escape multiclock core with \(Bv=0,\lambda=\mu=0\), retain the [six-quiet inventory](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image/README.md). Suppose \(N_1\) is the nonconstant affine marker with shared fixed interior root \(\eta\), \(v_7\ne0\), and stages 8 and 9 are both clean. Then stage 10 has nonzero \(v\); the two remaining early clean clocks, at 11 and 12, have an exactly recovered quadratic hull. The raw stage-10 chart is not excluded by this theorem. Real unrestricted ERK12 stays **19–20**. This is exact arithmetic on the original tableau, not native Lean.

## 1. Marker-independent forward calculations

Use \(X=c/t,\ t=c_3,\ V=v/v_3,\ W=w/(t^2v_3)\), \(N=A_{\rm RK}/t\), and the same paid inputs and genuine degree-six forms as in the [raw seventh inlet](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-zero-marker-raw-seven-mixed-inlet/README.md), §§1–3. Those calculations transfer: the harmonic seventh uses only the earlier paid equations and distinct true raw clocks, the affine slopes use the true eighth row, and the compensated commutator uses the genuine sixth-grade identities, not the terminal marker. The only clean-calibration guards required are \(a\ne0,2\) and \(T(a)\ne0\), where \(T(X)=3X^2-15X+20>0\). They hold here because the six early clean clocks are pairwise distinct and already include literal origin and clean5 at 2. There is no assumption of an earlier fixed-clock clean label in this transfer.

Write \(a=X_8,b=X_9\). They are distinct, with \(N_{98}=0\) by the compensated commutator. Set \(s=a+b\), \(e=X_6+X_7\), \(h=X_6X_7\). Simultaneous clean calibration at \(a,b\) gives the two exact relations
\[
          3ab-8a-8b+20=0,\qquad ab(e-2)=h(s-2).
\]
The first follows by comparing the \(X^5+X^2V\) slopes \(2(y-2)^2/T(y)\) at the two clean rows. The second follows from the ratio of the \(X^5\) and \(X^5+X^2V\) slopes, \((2y^2-3ey+2y+3h)/(2y(y-2))\). Thus the clean pair's hull is \(U(X)=X^2-sX+(8s-20)/3\), and the corresponding true \(X^5+X^2V\) slope is \(2(s-4)/(3(s-5))\). The denominators here are earned: \(a,b\ne0,2\), \(h\ne0\), \(s\ne5\) from \(T(a)=(s-5)(3a-8)\), and \(3a-8\ne0\) from the first relation.

## 2. A finite characteristic-zero inlet

Let \(P_\eta(Y)=D_5(Y)/(Y-\eta)\), a fixed quartic for each of the five possible \(\eta\)'s. The later shared clean host is physical 15/16, so no early clean label equals \(\eta\). The true clean marker, calibrated by \(W_5=-4/3\), is therefore
\[
                W(X)=-\frac{2}{3}X\frac{P_\eta(tX)}{P_\eta(2t)} .
\]
Here \(P_\eta(2t)\ne0\) by the nonzero clean5 read and the nonzero marker at its clock. Both clean rows 8 and 9 have base \(W_0(X,0)=-X^3T(X)/12\), because no earlier new donor appears in the eighth row and the ninth has zero adjacent tap. Consequently \(U\) divides the genuine cubic
\[
                   J(X)=\frac{8P_\eta(tX)-P_\eta(2t)X^2T(X)}{X-2}.
\]
Write \(J=\sum_{i=0}^3 J_i X^i\). If \(J_3=0\), \(J\) must be a nonzero quadratic (its constant term is nonzero and there are two distinct actual roots). Then \(3J_0+8J_1+20J_2=0\) by comparison to \(U\). At split prime 1697 the quartic \(J_3\) has unit leading coefficient and constant gcd with this extra equation for all five fixed hosts, excluding this branch.

Otherwise the two remainders modulo \(U\), of bidegrees at most \((4,2)\) in \((t,s)\), are
\[
 R_0=J_0-\tfrac{8s-20}{3}(J_2+sJ_3),\qquad
 R_1=J_1+sJ_2+(s^2-\tfrac{8s-20}{3})J_3 .
\]
Their exact resultant in \(s\) is \(t J_3^2\) times a polynomial of degree seven in \(t\), before specializing \(\eta\). Since \(t\ne0\) and \(J_3\ne0\), that degree-seven polynomial must vanish. At 1697 the five host roots are \(216,337,849,1361,1482\). For every host the degree-seven leader is a unit, its seven residue roots are simple, both \(R_i\) retain degree two in \(s\) there, and their common gcd is monic linear. Thus \(t\) and \(s\) are both algebraic and integral at a good place, with their residues covered by the 35 exact pairs over their factor fields. No unknown raw amplitude is reduced.

## 3. Stage 10 cannot be a third clean receiver

Suppose stage 10 is clean with normalized clock \(z\ne0,2,a,b\), by distinctness. The only new inputs beyond the old five donor columns are the two clean donors \(a,b\); both retain their base \(W_0\) reads. Normalize each added donor column by \((y-2)(V_y-f(y))\), which for these donors is the unit \(y^2(y-2)^2\) in the characteristic-zero field. Use the combined inputs \(F_+=X^5+X^2V,\ F_*=\tfrac32F_++W,\ F_0=X^5\) with their genuine affine calibrations. The actual compatibility determinant has exact factor
\[
 \frac{5h z^2(z-a)(a-2)(3a-10)(z-2)(3az-8a-8z+20)}
              {384a(2a-5)T(a)}
             \left[(s-8)z^2+(s+10)z-8s+20\right].
\]
The displayed prefactor is nonzero: \(3a-10=0\) would give \(b=a\), \(2a-5=0\) would give \(b=0\), and the last factor in the prefactor is \((3a-8)(z-b)\). The quadratic bracket must therefore vanish. The symbolic replay computes this determinant from the actual old-input inverse, the actual corrected two donor columns, and the calibrated true rows.

The \(F_*\) equation makes the clock-weighted sum of the two normalized new taps equal \(z\) times their sum. The \(F_+\) equation then determines this sum; its coefficient is \(((s-10)z+4s-10)/(6(s-5))\). If it were zero, the base \(F_+\) residual would have to vanish, which occurs at a clean clock only at \(0,2,a,b\) by the same calibrated formula. Hence it is nonzero, and advancing the true driver yields
\[
                 W(z)=-\frac{z^4(s-5)(z^2-6z+10)}
                              {4[(s-10)z+4s-10]} .
\]
Compare this with the clean marker of §2 and clear the earned denominators. The resulting polynomial is
\[
       3z^3(s-5)(z^2-6z+10)P_\eta(2t)
            -8[(s-10)z+4s-10]P_\eta(tz).
\]
For every one of the 35 good residue pairs the quadratic leader \(s-8\) is a unit, and this marker polynomial has constant gcd with the quadratic. An actual \(z\) would be integral by the unit-leading quadratic and violate the residue gcd. Thus a clean tenth row is impossible.

## 4. The remaining two early clean clocks

If 10 is raw, it is the fifth and last actual nonzero-\(v\) site; 11 and 12 are clean. In reflected coordinates \(Y=1-tX\), the known factor of their six-clock early clean hull is
\[
 E_4(Y)=(Y-1)(Y-1+2t)
              [(Y-1)^2+ts(Y-1)+t^2(8s-20)/3].
\]
Write the two unknown reflected clocks' monic hull as \(Y^2-uY+v\), and the full early hull as \(E_4(Y)(Y^2-uY+v)\). The [exact Cauchy condition](../erk12-nineteen-aligned-five-seven-two-escape-six-dirty-marker-census/README.md#6-exact-early-hull-remainder-condition-for-the-shared-marker), transferred by the six-quiet theorem, sets the degree-three and degree-four coefficients of the appropriate fixed remainder to zero. Substitution of this early hull gives a two-by-two **linear** system for \(u,v\). All 35 residue pairs have unit determinant; its monic solutions are simple and disjoint from the known early labels and the shared host at the good place. Thus the order of 11 and 12 is the only ambiguity in recovering these two clean clocks once the inlet \((t,s,\eta)\) is fixed. This conclusion fixes neither the last raw clock nor the still-free \(h\); it does not exclude the raw tenth case.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
