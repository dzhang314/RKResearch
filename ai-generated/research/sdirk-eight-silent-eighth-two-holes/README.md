# Two literal ordinary holes are impossible in the mixed-quintic star chart

Over every characteristic-zero field, consider the ten-stage strict SDIRK8 saturation with physical one the sole quadratic-defect row and both ordinarily and reversely silent, nine pairwise distinct subsequent clocks, and physical eighth the only subsequent ordinarily silent row and actually reverse-live. In the star front let the reverse numerator have degree two and the mixed numerator be a genuine quintic
\[
 T\ne0,\qquad S=(X-\rho)\ell_4+\eta\ell_3,\qquad\eta\ne0
\]
after a common scale. The \(\ell_j\) are shifted monic Legendre polynomials. **Then \(\deg\gcd(S,T)\le1\).** In particular there cannot be two ordinarily active stages with vanishing actual cubic amplitude. No assumption of positive weights, ordered clocks, or coprimality at an untested stage is made.

## What fixes the four nonhole heads

The [physical localization](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-hole4/COMMON-ROOT-LOCALIZATION.md) proves that every common root in this chart is a *simple common factor at an actual ordinary stage 4–7*. At such a stage the original signed read gives actual \(h_i=0\), not the value of a canceled rational profile. Conversely an ordinary \(h_i=0\) makes both \(T(c_i),S(c_i)\) zero. The [actual fourth-hole exclusion](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-mixed-quintic-silent8-hole4/README.md) and the [cubic](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-fifth-hole/README.md) and [noncubic](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-noncubic-fifth-hole/README.md) fifth-hole exclusions give \(h_4h_5\ne0\) in the star front. Suppose the common factor has degree two: it is exactly \((X-c_6)(X-c_7)\) up to a unit. The quotient \(H=S/T\) is now a genuine cubic polynomial. On each nonhole it equals the actual amplitude by the [original mixed read](../sdirk-eight-silent-one-nine-site-pade/README.md); **this equality is not imposed at stages 6,7**.

The [complete cubic-star ledger](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-star-cubic-regular/CUBIC-STAR-EXACT-COVERAGE.md) excludes four cubic star heads, so physical fifth must be noncubic. Write \(g=\gamma\ne0\), \(s=c_4/g\), \(y=c_5/g\). The [paid fifth graph](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md#head-graph-pivot-and-the-true-literal-fifth) gives
\[
 y=(3s-1)/2,\quad E_2(Y)=Y^2-4Y+2,\quad
 H_4(Y)=(-Y^3+9Y^2-18Y+6)/8.
\]
The two true early normalized clocks are the distinct roots of \(E_2\); their order can be either sign. Their amplitudes and physical fourth's equal \(H_4\) there. Define
\[
 \begin{aligned}
 L(Y)&=2(Y-3)\ell_4(gY)\bmod E_2(Y),\qquad
 D(Y)=[\ell_4(gY)-L(Y)H_4(Y)]/E_2(Y)=d_2Y^2+d_1Y+d_0,\\
 E&=4D(s)(5-s)/3+L(y),\qquad U=d_2(s+y)+d_1 .
 \end{aligned}
\]
These definitions use only division by the *monic polynomial* \(E_2\) or fixed rational constants. The calibrated \(L\) is correct because \((Y-3)(Y-1)=1\bmod E_2\), and the two true early amplitudes are \((Y-1)/2\).

Here is the fifth-amplitude calculation written out. The star graph has \(R_A=R_\tau=1/4\), and the common slope on this noncubic branch is \(E_A=E/4\). Indeed the quadratic interpolant of \(H_4\) on the first three nonholes is \(H_4(Y)+E_2(Y)(Y-s)/8\). Its coefficients, in ascending order, are \((6-2s,4s-16,5-s)/8\); their contraction with the three genuine predecessor amplitude slopes \((-2,-2,-4/3)\) is \((5-s)/3\). The fifth residual quotient is \(P_A=(D(s)-D(y))/(4(y-s))=-U/4\), with \(y-s\ne0\) by chronology. The earlier total-fifth-slope exclusion in the [same packet](../sdirk-eight-silent-one-eight-reverse-live-quadratic-T-regular-fifth-slope-closed/README.md) gives actual \(E\ne0\), since the two slopes agree here. Thus
\[
 E(h_5-H_4(y))=U E_2(y)(y-s).
\]
The two cubics \(E H(gY)\) and \(E H_4(Y)+U E_2(Y)(Y-s)\) agree on four distinct physical nonholes and are identical. In physical coordinates the polynomial
\[
 \widehat H(X)= E(-X^3+9gX^2-18g^2X+6g^3)
         +8U(X^2-4gX+2g^2)(X-gs)
        =8g^3 E\,H(X)
\]
is a true nonzero multiple. No division by the fifth slope is used in the computational parents.

## Three scalar conditions without either hole amplitude

Let \(x=c_{10}=1-g,\ c=c_9=x-gu,\ d=c_8=2c-x\). The [actual silent-eighth tail](../sdirk-eight-silent-one-eight-reverse-live-affine-coprime-quintic-pure8-closed/README.md#a-paid-physical-inverse-column-and-the-fixed-gap) gives
\[
 u^3-4u^2-u+2=0,\quad k=1+2u-u^2\ne0,\quad
 w_9/w_{10}=k,\quad 2h_9=k h_{10}.
\]
The true four nonhole head clocks have monic polynomial
\[
 P(X)=(X^2-4gX+2g^2)(X-gs)(X-gy).
\]
For the [nine-site reverse cardinal](../sdirk-eight-silent-one-nine-site-pade/README.md), \(w_i=T(c_i)/D_9'(c_i)\). Since \(T\) is proportional to the actual hole factor, at *nonholes only* this is a fixed nonzero multiple of \(1/[P(X)(X-d)(X-c)(X-x)]'|_{X=c_i}\). In particular \(w_9/w_{10}=-2P(x)/P(c)\); the factor 2 comes from the two actual tail gaps, and \(P(c)\ne0\). Together the two terminal equations read
\[
 W=kP(c)+2P(x)=0,\qquad R=2\widehat H(c)-k\widehat H(x)=0 .
\]

Finally let \(m_j=I(X^j\widehat H)\) for \(j=0,\ldots,4\), where \(I(X^n)=1/(n+1)\). The [paid orthogonality](../sdirk-eight-silent-one-nine-site-pade/README.md#three-scalar-numerators) is \(I(X^j S)=0\) for \(j=0,1,2\). Since \(T\widehat H=8g^3E S\) identically, the nonzero coefficient vector of \(T\) is in the kernel of \((m_{i+j})_{0\le i,j\le2}\), hence
\[
 M=\det(m_{i+j})_{0\le i,j\le2}=0 .
\]
Equivalently the defect quadrature for \(H\) through degree four leaves only the two physical hole contributions. This uses at most degree seven of ordinary scalar precision. In neither proof is \(S/T\) substituted for the *physical amplitude at a hole*.

## Exact projection, including all rank and infinity contacts

All three parents are in \(K[g,s]\), \(K=\mathbb Q[u]/(u^3-4u^2-u+2)\); the cubic is irreducible by the rational-root test. The bidegrees in \((g,s)\) are respectively \((4,2),(7,3),(21,9)\). The fixed Sylvester determinants
\[
 A(g)=\operatorname{Res}_s(W,R),\qquad B(g)=\operatorname{Res}_s(W,M)
\]
use sizes \(5,11\). The formal degree bounds are \(3\cdot4+2\cdot7=26\) and \(9\cdot4+2\cdot21=78\); the exact computation attains both. At **any** putative pair \((g_0,s_0)\), the evaluations of these fixed matrices are singular, even if a parent drops \(s\)-degree at \(g_0\): the evaluations of their monomial rows vanish at the finite \(s_0\). Thus \(A(g_0)=B(g_0)=0\) without dividing a leading coefficient. No polynomial factor was discarded.

At the place \((193,88)\) of the coefficient algebra all fixed rational denominators are units. The leading coefficients reduce to **68 and 98**, so neither degree drops. The full reduced arrays have a coefficientwise Bézout identity equal to 1 with multipliers of degrees 77 and 25. Consequently the fixed degree-\((26,78)\) Sylvester determinant in \(g\) is nonzero mod 193 and hence nonzero in \(K\). The exact parents have no common root in any extension of \(K\). No unknown clock, shape or physical tableau was reduced. The distinct simple places \((977,754),(1031,316)\) independently give the same degree-preserving coprimality.

From this directory run:
```sh
python3 twohole_exact.py   # python-flint 0.9.0: exact parents then their finite images
python3 independent.py    # standard library only: direct physical samples and fixed Sylvester matrices
```
The second implementation reconstructs the two degree-bounded reductions by interpolation; its complete coefficient arrays and normalized Bézout vectors agree with the first. The [Init-only Lean module](../../lean/RKCert/ReviewedNative/SDIRK8StarTwoOrdinaryHolesFinite.lean) kernel-checks the lengths, leading coefficients, and complete finite Bézout identity at 193 on 4.34.1, 4.35.0, 4.36.0 and 4.37.0-rc1. See [exact](exact-replay.txt) and [Lean](portable-replay.txt) receipts. The chronological and characteristic-zero bridge is mathematical, not an end-to-end Lean tableau statement.

The one-shared-root and coprime star charts, the arithmetic front and other physical supports are not excluded. The unrestricted real interval remains **10–11**.
