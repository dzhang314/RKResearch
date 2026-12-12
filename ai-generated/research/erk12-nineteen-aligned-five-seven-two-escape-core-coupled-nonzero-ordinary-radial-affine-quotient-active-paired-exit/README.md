# The radial affine marker cannot have an active origin and a literal sixth/seventh pair

**Theorem.** In the real strict nineteen-stage aligned full-spread two-escape multiclock core, take \(Bv=hP_1(c)\ne0,\ \lambda\mu\ne0,\ N_1=\nu X\ne0\). Suppose \(M_3=X M_2\) with \(M_2\) genuinely affine, and the literal origin is \(h\)-active. Then physical stages 6 and 7 have distinct clocks. The silent literal origin and the distinct-sixth/seventh alternative are not excluded. The unrestricted real ERK12 interval remains **19–20**. Written characteristic-zero proof with exact arithmetic replay, not native Lean.

## 1. The pair fixes one exact scale field

Use the [actual core](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md) and [radial physical pole budget](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-nonzero-marker-must-be-radial/README.md). Stages \(3,\ldots,18\) are active, at most two active stages have the same clock, and at a pair their \(v\)-values are distinct. The first repeated clock \(a=2t,\ t=c_3\ne0\), satisfies \(F(a)\ne0\). Since literal1 is active, \(P_1(0)=R_3(0)=0\); every numerical origin has \(v=0\).

Normalize \(x=c/t,\ V=v/v_3,\ W=w/(t^2v_3)\). At every nonzero nondirty nonterminal stage the actual marker becomes
\[
        P(x)=m(x)V+W,\qquad m(X)=M_2(tX)/(\nu t^2).
\]
From the actual 4,5 heads \((-4,0),(k,-(k+4)/3)\), with \(k+4\ne0\), one gets \(m(2)=1/3\) and
\[
        P(X)=-\frac{4D_5(tX)}{3D_5(2t)},\qquad
        m(X)=\tfrac13+\beta(X-2),\quad
        \beta=\frac{D_5(2t)+4D_5(t)}{3D_5(2t)}.
\]
Here the slope uses the actual third head \((1,0)\). There is no division by \(D_5(2t)=0\), since \(F(a)\ne0\). No value is assigned through this marker at a numerical origin.

Set \(f(X)=X^2(2-X),\ w_h(X)=X^2(X-1)(3X-7)/3,\ T_2(X)=3X^2-15X+20\). The [actual first-six equations and compensated inlet](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-one-nonfixed-primitive-exit/README.md#1-the-actual-harmonic-inlet-and-where-the-parameters-enter) give a harmonic sixth \((S,f(S),w_h(S))\) with \(S\notin\{0,1,2\}\). At a repeated sixth/seventh clock \(S\), the [actual four-input inverse](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-two-nonorigin-shared-fixed-complete/README.md#1-the-two-true-pairs-permit-two-affine-column-substitutions) makes their \(W\)-line have slope \((14-3S^2-3S)/12\) in \(V\), with virtual \(V=0\) read \(-S^3 T_2(S)/12\). Since the two actual heads differ, the marker has that same slope, so \(S=4\beta-3\) (the other slope root is 2). At the virtual read the same actual affine relation yields \(16D_5(tS)=D_5(2t) S^3T_2(S)\).

Let \(A=D_5(2t), B=D_5(t), u=16B-5A, d_s=3A\), so \(S=u/d_s\). Clear \(d_s^5\) in the last equation. The resulting integer polynomial is exactly divisible by \((u-d_s)(u-2d_s)\), representing the two physically forbidden clocks 1 and 2. Its primitive deflation has degree twenty and irreducible full-degree reduction at 19. Thus every possible actual scale is an embedding of the **same** number field \(K\), defined by this degree-twenty polynomial. No assumption that the scale is rational or that only one real embedding matters is made.

## 2. The original paired base marker

Work in the [actual paired old frame](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-two-nonorigin-shared-fixed-complete/README.md#2-three-grade-six-rows-and-the-original-square) on compensated \((x,V)=(1,1),(2,-4),(2,0),(S,f(S)),(S,0)\). Both extrapolations at \(V=0\) are invertible paid changes of basis; they are not physical stages. Write \(W_0(x,v)\) for its true old driver \(A((C-tI)v)\) in the normalized basis. Since its \(V\)-coefficient is quadratic with leading coefficient one and agrees with the two full pair slopes at 2 and \(S\), one has identically
\[
                  m(X)+W_{0,V}(X,V)=(X-2)(X-S).
\]
For example the driver paid input \((x-1)V\) interpolates by \(5[x^4+(x-1)V/5]-5[(3+S)x^3-(2+3S)x^2+2Sx]\) on these five old columns, giving that leading coefficient directly. Consequently a base receiver away from the paired clocks has the polynomial profile
\[
       V=G(x),\qquad G=(P-W_0(X,0))/[(X-2)(X-S)] ,\qquad \deg G\le3.
\]
Both divisions are exact from the two actual paired lines. In particular \(G(1)=1\).

No new active stage at 2 or \(S\) is possible because both active peers are already filled. The eighth uses only the old frame. If at zero, then \(V=0\) by the active-origin square, and the old inverse gives \(W=0\), violating the distinct local features at the literal origin. At 1 the base profile and old inverse reproduce the third local features. Thus \(y=X_8\notin\{0,1,2,S\}\), and \(V_8=G(y)\ne0\) by \(Bv=hP_1(c)\) and the nonzero physical clock.

Put \(J=(X-1)(X-2)(X-S)\). For the three actual grade-six inputs \(X^5,X^2V,W\), write \(C_i(x,v)=A_i(x)+v B_i(x)\) for the old-frame base residual before its free cubic coefficient \(\ell_i\), which enters as \(C_i-vJ\ell_i\). Let \(\Delta(y,v)\) be the driver-input rebate of an added donor, and \(E_i(y,v;z)\) its corrected coefficient in equation \(i\). These are the original quantities in the linked paired frame, with the true old \(W_0\) at a base donor. The [combined paired identities](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-two-nonorigin-shared-complete/README.md#1-a-paired-frame-identity-removes-the-adjacent-tap) give
\[
         6C_0+C_1-C_2=vJ(x),\qquad 6E_0+E_1-E_2=5yJ(y)(y-z).
\]
The eighth calibrates \(6\ell_0+\ell_1-\ell_2=1\), since \(V_8J(y)\ne0\).

## 3. Different later clocks: two impossible original squares

If \(z=X_9\ne y\), the combined identity forces zero adjacent tap. Then the same old inverse excludes clocks 0 and 1, and 2 and \(S\) are already filled. Both clocks use \(G\), with \(G(y),G(z)\ne0\). Define \(\widetilde C_i=C_i(X,G)/J\); the factor is exact at the third anchor and both full paired lines. Its degree is at most three, since the cleared grade-six base residual has degree at most six. Equality of the calibrated \(\widetilde C_i/G\) at the two actual clocks makes the signed cofactor row \((r_0,r_1,r_2,r_3)\) of \(G,\widetilde C_0,\widetilde C_1\), in ascending coefficient order, proportional to
\[
 G(z)(1,y,y^2,y^3)-G(y)(1,z,z^2,z^3).
\]
Indeed the checked \(r_1^2-r_0r_2\ne0\) proves coefficient rank three. Their actual clock polynomial is then \(X^2-sX+\pi\), with
\[
       s=(r_1r_2-r_0r_3)/(r_1^2-r_0r_2),\qquad
       \pi=(r_2^2-r_1r_3)/(r_1^2-r_0r_2).
\]
The true active-origin square has normalized \(q(X)=-3kX/2\) and \(R\)-constant zero. Interpolation at \(0,1,2,S\) gives \(\mathcal R=R_0+kR_1\): \(R_0\) has values \(0,1,-4,f(S)\), and \(R_1\) vanishes at \(0,1,2\) and takes value \(3S w_h(S)/(2f(S))\) at \(S\). Thus both clocks satisfy the true square as \(C=kK_0\), with
\[
       C=\frac{G^2-GR_0}{X-1},\qquad
       K_0=\frac{GR_1-\frac32X W_0(X,G)}{X-1}.
\]
The exact third-anchor division is legal at both clocks. Their remainder coefficient rows modulo the actual monic quadratic must be dependent; the checked determinant \(1131\bmod1609\) proves they are not. This uses no field-division by the free \(k\), by an actual \(K_0\)-value, or by a receiver separation after reduction.

## 4. Same eighth/ninth clock

Here the actual \(V_9\ne V_8\) by the physical pair rank. The marker gives
\[
 (y-2)(y-S)(V_9-V_8)+\tau\Delta(y,V_8)=0
\]
for the original normalized adjacent tap \(\tau\), so \(\tau\ne0\). In each grade-six equation subtract the eighth calibration. The base coefficient of \(V_9-V_8\) is \(B_i(y)-\ell_i J(y)=-A_i(y)/V_8\). Substitution of the marker difference requires each polynomial
\[
     G(X)(X-2)(X-S)E_i(X,G(X);X)+A_i(X)\Delta(X,G(X))
\]
to vanish at \(y\). The true upper degree cap is ten: the evaluated donor coefficients have degree at most five, \(G\) degree at most three, \(A_i\) degree at most six and the driver rebate degree at most four. At 2 and \(S\), across the entire old affine line, the true fitted base, old donor correction, and driver rebate all vanish. Consequently each displayed polynomial has a double zero there. At 1 the actual third anchor gives the additional simple factor. Remove the exact \((X-1)(X-2)^2(X-S)^2\), all forbidden at eighth. The three true deflated degree-five polynomials have unit leaders and constant common gcd at the checked place.

The degree-twenty field has a simple place above \(1609\) with \(t=1263,\ S=872\). All **base** operations have denominators nonzero there: the scale \(3D_5(2t)\), normalizing powers of \(2,3,4,5\), the old distinct labels and old-inverse pivots, the virtual paired \(W\)-read in the affine fit, and \(f(S)\) in \(R_1\). The secant denominator is also a unit. Each real embedding of \(K\) transports the exact same coefficient identities and divisions back to \(K\), so a single good place proves characteristic-zero nonvanishing for **every** conjugate. In the same-clock case an actual \(y\) is algebraic and integral at an extension of this place by a full unit degree-five leader before reducing the gcd. No unknown physical tap is reduced. This closes only the active-origin paired affine leaf.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
