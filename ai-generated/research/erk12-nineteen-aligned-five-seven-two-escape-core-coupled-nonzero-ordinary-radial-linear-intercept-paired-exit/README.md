# A genuinely linear \(M_3\) with nonzero intercept forbids a sixth/seventh pair

**Theorem.** In the real strict nineteen-stage aligned full-spread two-escape multiclock core with \(Bv=hP_1(c)\ne0,\ \lambda\mu\ne0,\ N_1=\nu X\ne0\), suppose \(M_3\) is genuinely linear and \(M_3(0)\ne0\). Then the original sixth and seventh stages have distinct abscissae. This theorem does not exclude the distinct-sixth/seventh branch or any higher-degree \(M_3\). The unrestricted real ERK12 interval remains **19–20**. Written characteristic-zero proof with exact arithmetic replay, not native Lean.

## 1. Reduce a repeated early pair to a single coefficient field

The [core equations](../erk12-nineteen-aligned-five-seven-two-escape-core-cubic/README.md) and [radial structure theorem](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-nonzero-marker-must-be-radial/README.md) make all physical stages \(3,\ldots,18\) active for \(h\). Each clock contains at most two active sites, with distinct cubic values at a nonorigin pair. Since a silent literal origin would force \(X\mid M_3\), literal1 is active, \(P_1(0)=R_3(0)=0\), and every numerical origin has cubic value zero.

Normalize \(x=c/t,\ V=v/v_3,\ W=w/(t^2v_3)\), where \(t=c_3\ne0\). The true nonterminal marker on the nondirty stages becomes \(P(x)=m(x)V+xW\), with \(m(X)=M_3(tX)/(\nu t^3)\). For the [actual early heads](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-one-nonfixed-primitive-exit/README.md#1-the-actual-harmonic-inlet-and-where-the-parameters-enter), stage 3 has \((x,V,W)=(1,1,0)\), and stages 4 and 5 have \(x=2\) and \((V,W)=(-4,0),(k,-(k+4)/3)\), with \(k+4\ne0\). Thus \(m(2)=2/3\). Put \(A=D_5(2t),\,B=D_5(t)\), where
\[
           D_5(X)=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
Here \(A\ne0\) because the original first-pair marker value is nonzero. The marker and third head fix
\[
       P(X)=-\frac{4X D_5(tX)}{3A},\qquad
       m(X)=\frac{2}{3}+\frac{2A+4B}{3A}(X-2).
\]

At the original sixth, only the three physical compensated donors at 1 and 2 are available. For each such label \(x_i\), \(x_i^3-3x_i^2+2x_i=0\). The corresponding combination of the first three paid advances is \((x-2)(V-x^2(2-x))/4=0\). Since 2 already has both permitted active peers, \(V_6=f(S)\), where \(S=X_6\) and \(f=X^2(2-X)\). The first two advances give the tap to the third stage as \(S^2(S-1)/3\); subtracting it from the fourth advance \((1-S)V_6\) gives \(W_6=w_h(S)=S^2(S-1)(3S-7)/3\). The labels 0 and 1 would reproduce the literal origin or third local features, so \(S\notin\{0,1,2\}\).

Let 7 share this normalized clock \(S\). The [original paid four-input line](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-two-nonorigin-shared-fixed-complete/README.md#1-the-two-true-pairs-permit-two-affine-column-substitutions) gives their affine \(W\)-slope \((14-3S^2-3S)/12\) in \(V\), with virtual \(V=0\) read \(-S^3(3S^2-15S+20)/12\). Since their two true heads differ, comparing both marker reads at \(S\) gives
\[
    3AS^2+9AS-4A-16B=0,\qquad
    16D_5(tS)-AS^3(3S^2-15S+20)=0.                 \tag{1}
\]
For the first equation we used \(m(S)+S(14-3S^2-3S)/12=0\) and \(S\ne2\); the second uses \(P(S)=S W_0(S,0)\) and \(S\ne0\).

The resultant in \(S\) of (1) has degree 35 in \(t\). Exact division removes \(A-2B\) and \(13A-8B\), giving a primitive degree-25 polynomial \(Q\) after discarding the constant content. If \(A=2B\), the quadratic in (1) has roots \(1,-4\), and at \(-4\) the second equation is exactly coprime to \(A-2B\). If \(13A=8B\), the roots are \(2,-5\), and the analogous exact gcd at \(-5\) is constant. The discarded values \(1,2\) were physically forbidden. Thus any true scale is an embedding of \(K=\mathbb Q[t]/(Q)\), where \(Q\) is irreducible by full-degree reduction at 151.

Use the simple place of this field above 1609 with \(t=1168\). In dividing the second polynomial of (1) by the first over \(K\), the leading coefficient \(3A\) is a unit at this place; the remainder has degree at most one and has nonzero linear coefficient there. Thus the actual \(S\) is recovered by its unique linear root in \(K\), reducing to \(591\). In particular no extension for \(S\) and no choice among its residue roots are silently assumed. Every actual embedding transports its scale and recovered \(S\) to the same abstract field. All subsequent formulas use this one good place.

## 2. Recover the original eighth profile and the two ninth-stage alternatives

Use the [original paired five-column inverse](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-two-nonorigin-shared-fixed-complete/README.md#2-three-grade-six-rows-and-the-original-square) on compensated \((x,V)=(1,1),(2,-4),(2,0),(S,f(S)),(S,0)\). The two virtual zero heads are invertible paid changes of columns, not extra physical stages. Let \(W_0(x,V)\) be the older-driver contribution in the original receiver, before an adjacent eighth tap. It is affine in \(V\); its quadratic \(V\)-coefficient is monic (interpolate the paid input \((X-1)V\) in these five columns). Its two prescribed slopes at 2 and \(S\) give
\[
  W_{0,V}=X^2-\frac{11+5S}{4}X+\frac{7}{6}+\frac{5S}{2},\qquad
  m+XW_{0,V}=(X-2)(X-S)D,\quad D=X-\frac{3+S}{4}.
\]
The last factor follows from (1), the first paired slope and the cubic coefficient. Consequently a base receiver away from the filled pair labels and the pole has \(V=N/D\), where
\[
             N=\frac{P-XW_0(X,0)}{(X-2)(X-S)},\qquad \deg N\le4 .
\]
Both divisions are exact from the old paired reads. At the checked place the root \(\rho=(3+S)/4\) of \(D\) is \(953\), distinct from \(0,1,2,S\); \(N(\rho)=879\ne0\). It cannot be a base receiver. Also \(N(0)=0\) and \(N(1)=D(1)\) by the physical third read. At \(0\) the old inverse and true \(V=0\) would reproduce the literal origin features; at \(1\) the profile and old inverse would reproduce the third features. Both violate the original local rank. At \(2,S\) both permitted peers are already present. Therefore the eighth, necessarily a base receiver, is at \(y\notin\{0,1,2,S,\rho\}\). Its \(V_8=N(y)/D(y)\ne0\) by \(Bv=hP_1(c)\), since this \(y\ne0\) and the physical eighth is active.

Write \(J=(X-1)(X-2)(X-S)\). In the three original grade-six rows \(X^5,X^2V,W\), write the original older-inverse residual before subtracting the free coefficient as \(C_i=A_i+V B_i\), with the free term \(VJ\ell_i\) subtracted. The true corrected adjacent donor coefficient is \(E_i(x,V;z)\) and its driver rebate is \(\Delta(x,V)\). These are the functions of the linked paid inverse. The [paired identities](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-zero-marker-two-nonorigin-shared-complete/README.md#1-a-paired-frame-identity-removes-the-adjacent-tap) give
\[
               6C_0+C_1-C_2=VJ,\qquad 6E_0+E_1-E_2=5yJ(y)(y-z).
\]
Thus the eighth fixes \(6\ell_0+\ell_1-\ell_2=1\); if ninth has a different clock \(z\), then its tap to the eighth is zero. This dichotomy uses the original two rows, not a scale comparison after reduction.

## 3. Different later clocks

Both are now base receivers with the preceding clock exclusions. At a regular clock the calibrated quantity \(C_i/(VJ)\) is \(\widetilde C_i/(N/X)\), where
\[
                  \widetilde C_i=\frac{D A_i+N B_i}{XJ}.
\]
The origin with \(V=0\), the third head and the two whole old affine lines give the exact factors. Here \(\deg A_i\le6\), \(\deg B_i\le3\) (the driver \(V\)-coefficient is quadratic and is multiplied by an affine function), so \(\deg\widetilde C_i\le3\). The two clocks therefore give the [paired secant](../erk12-nineteen-aligned-five-seven-two-escape-core-coupled-nonzero-ordinary-radial-affine-quotient-active-paired-exit/README.md#3-different-later-clocks-two-impossible-original-squares) for \(N/X,\widetilde C_0,\widetilde C_1\). Its ascending coefficient cofactor row \((r_0,r_1,r_2,r_3)\) has \(r_1^2-r_0r_2\ne0\) (value \(258\) at the place), so the common clock polynomial is
\[
       T=X^2-\frac{r_1r_2-r_0r_3}{r_1^2-r_0r_2}X
             +\frac{r_2^2-r_1r_3}{r_1^2-r_0r_2}.
\]

The true active-origin square has normalized \(q=-3kX/2\). The third, fourth and sixth square reads and the origin give \(\mathcal R=R_0+kR_1\), where \(R_0\) at \(0,1,2,S\) takes \(0,1,-4,f(S)\) and \(R_1\) takes \(0,0,0,3S w_h(S)/(2f(S))\). These formulas only divide by the already legal \(f(S)\) and distinct interpolation differences; the free fifth value \(k\) is never divided out. Let \(W_{\mathrm{num}}=D W_0(X,N/D)\). At both clocks the original square requires \(U=kV_*\), with
\[
         U=\frac{N^2-ND R_0}{X^2(X-1)},\qquad
         V_*=\frac{ND R_1-\frac32 XD W_{\mathrm{num}}}{X^2(X-1)} .
\]
The double origin factors follow from \(N(0)=R_0(0)=R_1(0)=W_{\mathrm{num}}(0)=0\); the simple factor at 1 from the third read. These denominators are therefore exact factors and nonzero at each physical receiver under test. The two degree-one remainders modulo \(T\) must be proportional, but their coefficient determinant at this good place is \(959\), so that is impossible in \(K\) and every real embedding.

## 4. Equal later clock

Now \(V_9\ne V_8\) by distinct local features at a nonorigin pair. The original marker difference gives
\[
          (y-2)(y-S)D(y)(V_9-V_8)+y\tau\Delta(y,V_8)=0
\]
for the adjacent original tap \(\tau\), hence \(\tau\ne0\). In each original grade-six row the eighth calibration leaves coefficient \(-A_i(y)/V_8\) on \(V_9-V_8\). Substituting this difference gives the polynomial equations
\[
    N(X)(X-2)(X-S)E_{i,\mathrm{num}}(X)
                      +X A_i(X)\Delta_{\mathrm{num}}(X)=0
\]
at \(X=y\), where \(E_{i,\mathrm{num}}=D E_i(X,N/D;X)\) and \(\Delta_{\mathrm{num}}=D\Delta(X,N/D)\). Their degree is at most 12: the two donor numerators have degrees at most 6 and 5, respectively, and \(\deg A_i\le6,\,\deg N\le4\).

All three polynomials have the exact common factor \(X^2(X-1)(X-2)^2(X-S)^2\). At the origin \(N,E_{i,\mathrm{num}},\Delta_{\mathrm{num}}\) vanish, and the second term carries another explicit \(X\). At 1 both donor corrections vanish at the old actual head. At either paired label the first term has its explicit factor and the donor numerator vanishes along the entire paired line; in the second term both \(A_i\) and the rebate vanish. All removed labels were prohibited for the physical eighth. The three degree-at-most-five quotients have full-degree reductions and constant common gcd.

All normalization and base fit denominators are units at the good place, including \(A\), the old distinct labels and old-inverse pivots, the virtual \(W\) read at \(S\), the factor \(f(S)\), and the secant minor. The replay also checks that \(m(0)\) is nonzero at this place. In the equal-clock case each actual \(y\) would be algebraic and integral at an extending good place because the quotient has a unit degree-five leader. Hence a common exact root would reduce to a common residue root, impossible. No unknown actual adjacent tap is reduced. This proves the claimed paired exclusion only.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
