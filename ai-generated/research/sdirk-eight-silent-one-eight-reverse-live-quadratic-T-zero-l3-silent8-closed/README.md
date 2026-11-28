# Quadratic reverse numerator, affine multiple of the fourth Legendre, actual silent eighth

This excludes the genuine quintic branch \(S=(X-\rho)\ell_4\) of the ten-stage strict SDIRK8 one-defect reverse-live nine-site chart over characteristic-zero fields. Physical first is ordinarily and reversely silent and has the sole nonzero quadratic defect. All nine later clocks are distinct. Physical eighth, ordinarily silent and actually reverse-live, is the only subsequent row with zero ordinary weight. The other eight rows are ordinarily active. Here \(\deg T=2\), and a common scaling of \(T,S\) makes \(S\) monic. This is the zero \(\ell_3\) coefficient in the representation \(S=(X-\rho)\ell_4+\eta\ell_3\), not in the standard Legendre basis \(\ell_3,\ell_4,\ell_5\). Both literal fronts and both algebraic signs are retained.

## Paid cancellation, including the actual ordinary hole

Use the [nine-site deflation](../sdirk-eight-silent-one-nine-site-pade/README.md) and the [ordinary eight-node identity](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-pure-quintic-silent8-closed/README.md#paid-ordinary-signed-cofactor). Write \(D=D_8\) for the monic polynomial of the eight ordinary clocks, \(I(X^j)=1/(j+1)\), \(W_F(X)=I_Y((F(X)-F(Y))/(X-Y))\), and \(B(F,G)=F W_G-G W_F\). The actual node relation is \(S(c_i)=T(c_i)h_i\) on all nine sites. At the ordinary sites, the paid relation \(b_i h_i D'(c_i)=\mu T(c_i)\), \(\mu\ne0\), and precision through seven give
\[
                    B(S,D)=\mu T^2.
\]
For \(S=(X-\rho)\ell_4\) we have \(W_S=(X-\rho)W_{\ell_4}\); the additional term from \(I(\ell_4)\) is zero. Therefore \(T=(X-\rho)Q\) with \(Q\) genuinely affine. At every nonfirst clock other than \(\rho\) the actual relation reduces to \(Q(c_i)h_i=\ell_4(c_i)\). It also holds at \(\rho\), if that clock is physical:

* The actual reverse-live extra site has \(T(c_8)\ne0\), so it cannot be the root \(\rho\).
* The \(\mathbf{b}\)-weighted sum of \(Q(C)\mathbf{h}-\ell_4(\mathbf{c})\) is zero: the paid degree-zero and degree-one defect moments vanish, and the scalar integral of \(\ell_4\) is zero. There is at most one ordinary discrepancy, since the nine nonfirst clocks are distinct and the first weight is zero.
* If that ordinary root occurs, its individual weight is nonzero, so the actual discrepancy must vanish there too. The original signed ordinary relation then gives its **actual \(h_i=0\)** because \(b_iD'(c_i)\ne0\). Thus \(\ell_4(c_i)=0\) there. No assignment of a continued quotient at a shared root is made.

In the divided cofactor law,
\[
 B(\ell_4,D)=\mu(X-\rho)Q^2,\qquad
 B\bigl(\ell_4,(X-\rho)Q^2\ell_5\bigr)=(X-\rho)Q^2/44100.
\]
The second identity uses \(B(\ell_4,\ell_5)=1/44100\) and the fact that the cubic multiplier of \(\ell_5\) passes through the divided integral by its first three paid rational integral zeros. In particular \(\gcd(\ell_4,W_{\ell_4})=1\) from the same adjacent identity. Subtraction and reduction modulo \(\ell_4\) show
\[
           D=44100\mu(X-\rho)Q^2\ell_5+\ell_4 R_4,\qquad \deg R_4\le4.
\]
The degree-four term cannot be replaced by a monic degree-three cofactor; both summands can have degree eight.

## Actual terminal, fourth, and reconstruction of the remaining ordinary cubic

Use the [degree-independent literal silent-eighth law](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure8-closed/README.md#a-paid-physical-inverse-column-and-the-fixed-gap). Put \(a=\gamma A_0=c_2,\ b=\gamma B_0=c_3,\ x=c_{10}=1-\gamma,\ c=c_9=x-\gamma u\) and \(k=1+2u-u^2\), where \(u^3-4u^2-u+2=0\). The physically silent clock is \(c_8=2c-x\); \(b_9=b_{10}\ne0\) and \(2h(c)=kh(x)\). At each of the four genuinely ordinary pegs \(a,b,c,x\), the actual amplitude is nonzero, so the original signed and mixed reads give \(T,S\ne0\), and hence \(Q,\ell_4\ne0\), there.

With \(\Delta=b-a\ne0\), the literal first two normalized amplitudes give
\[
 \widehat Q=\Delta Q=(b-X)\ell_4(a)/h_a+(X-a)\ell_4(b)/h_b .
\]
The actual penultimate amplitude comparison then gives the exact, undeflated \(\gamma\)-degree-nine polynomial
\(\Gamma=2\ell_4(c)\widehat Q(x)-k\ell_4(x)\widehat Q(c)\).
For \(s=c_4/\gamma\), the actual fourth amplitude \(H_4(s)\) is the true two-predecessor expression from the first **three** paid moments after separating stage one. Explicitly, those taps satisfy \(M_2=(A_0+B_0)M_1-A_0B_0M_0\), with the actual three moments as in the next section. Solving gives \(H_4\) with the fixed nonzero denominator \(-4/3+2(A_0+B_0)-2A_0B_0\) in either literal phase. This does not require the different pure-four directions to be independent after shared cancellation. The actual fourth obeys
\[
 \frac{\Delta\ell_4(\gamma s)-\widehat Q(\gamma s)H_4(s)}
      {(s-A_0)(s-B_0)}=0 .
\]
Both divisions are exact pads at literal earlier clocks, and the actual distinct clocks permit cancellation. The quotient is quadratic, valid even if the actual fourth is the ordinary shared root by the preceding discrepancy argument.

Scale \(D_*=\Delta^2D/(44100\mu)\). Its full cofactor is
\[
 D_*=(X-\rho)\widehat Q^2\ell_5+\ell_4\{ R_3(\rho)+\nu E_4\},
 \qquad E_4=\prod_{e\in\{a,b,c,x\}}(X-e).
\]
Here \(R_3(\rho)\) is the unique degree-at-most-three polynomial with values \(-(e-\rho)\widehat Q(e)^2\ell_5(e)/\ell_4(e)\) at the four true pegs. Its coefficients are affine in \(\rho\). Retain \(\nu\), including its possible zero. The full finite arithmetic below first checks every actual fourth candidate \(q=\gamma s\) has \(\ell_4(q)E_4(q)\) a unit in its chosen local field. This is not a source assumption excluding shared holes. It then permits use of \(D_*(q)=0\) to eliminate \(\nu\) affinely in \(\rho\), so \(D_*=D_0+\rho D_1\). The original signed reads at \(c,x\) give the actual derivative gate
\[
 k\widehat Q(x)(x-\rho)D_*'(c)
       -2\widehat Q(c)(c-\rho)D_*'(x)=0 .
\]
This is quadratic in \(\rho\); no leading factor or ordinary contact is removed. The quotient of the resulting \(D_*\) by the five established ordinary factors \(a,b,c,x,q\) is the true missing cubic \(K\) in \(X\). The actual fifth is among its roots.

## Actual fifth signed determinant and all finite fibers

Use the [actual four-row fifth determinant](../sdirk-eight-silent-one-eight-reverse-live-constant/README.md#3-full-quartic-exclusion-and-conditional-pure-quintic-control) from the saturated grade-four flag \(F_4=\operatorname{Ann}(W_3)\). This flag has dimension four and contains the first coordinate axis because the grade-three paid dual rows all vanish there. Its restriction to rows other than first therefore has rank at most three. In particular the four-by-four determinant on physical rows **2–5** of the columns
\(\mathbf{h},C\mathbf{h},A\mathbf{h},\boldsymbol\tau_4\), with
\(\boldsymbol\tau_4=A\mathbf{c}^{\odot3}-\mathbf{c}^{\odot4}/4\), vanishes. Here \(A,C\) are the tableau and clock matrices. This argument does not assume independence of the columns, nor a higher ordinary scalar precision.

At the actual normalized fifth \(Y=c_5/\gamma\), the earlier nonfirst clocks \(A_0,B_0,s\) are distinct, and the three taps to them are determined by
\[
 M_0=Y-1-2h,\quad M_1=Y^2/2-Y-2h,\quad
 M_2=Y^3/3-Y^2-4h/3.
\]
The tap to first is \(2h\), and the normalized diagonal is one. Interpolate the actual earlier amplitudes and the earlier cubed clocks in degree at most two, to express the fifth \(A\mathbf{h}\) and \(\boldsymbol\tau_4\) reads. Multiplying only the fifth determinant row by \(W_{D_*}(\gamma Y)\), replace its amplitude product by the actual paid read
\[
    h\, W_{D_*}(\gamma Y)
       =\Delta\,(\gamma Y-\rho)\widehat Q(\gamma Y)/44100 .
\]
This is the signed ordinary relation and the true scale of \(D_*\), not \(S/T\) at an unknown root. At an actual ordinary shared hole the signed product remains valid and the actual amplitude is zero. The first three rows use their actual, unscaled values. The resulting polynomial has exact pads \(Y-A_0,Y-B_0,Y-s\): at such a clock interpolation gives the corresponding fifth row as a multiple of the existing physical row. The replay also explicitly verifies all three pads in each complete residue field. They are distinct from the actual fifth, so the padded fifth quotient of degree at most eight must vanish there, alongside \(K(\gamma Y)\).

At \(p=1031,\ u=316,\ t=279,752\) the defining cubic and quadratic roots are simple. The cubic is irreducible by the rational-root test and is disjoint from the \(2t^2=1\) field by the degrees. Thus these are genuine places of the degree-six coefficient field. At each place all displayed exact \(\Gamma\) coefficients are integral and its degree remains nine, making actual \(\gamma\) algebraic and integral. The full factor degrees are \(1,2,6\) for star at both places, \(1,1,2,5\) for the first arithmetic sign, and \(1,1,2,2,3\) for the other. The exact fourth parent remains full quadratic in every field. The known clock and \(\ell_4\) pivots, including the fourth \(\ell_4(q)E_4(q)\), are units in every retained field. The exact \(\rho\) parent remains full quadratic everywhere. At the resulting **4+4** star and **11+14** arithmetic fields, \(K(\gamma Y)\) retains its full cubic degree, so actual \(Y\) would likewise be integral at the place. Its gcd with the degree-eight signed literal fifth is one in every field. This contradicts their genuine common root. Factorizations are complete, and no reduced denominator or candidate is silently discarded. No coefficients of an unknown tableau are reduced.

Run `python3 check_cofactor.py` and `python3 zero_local.py` with `python-flint==0.9.0`. These reconstruct the identities and finite fibers without other packet code or network access. The [native weighted discrepancy and scaling](../../lean/RKCert/ReviewedNative/SDIRK8QuadraticReverseSharedQuinticScalar.lean) check the two guarded elementary steps with Lean and matching Mathlib `4.36.0`. Chronology, saturation, and exact finite replay are source-level. This does not claim a general mixed-quintic exclusion for quadratic \(T\), another actual silent placement, or another support pattern. The unrestricted strict SDIRK8 interval remains **10–11**.
