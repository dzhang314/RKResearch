# Real DIRK14 M6 (1,2): the genuinely nondiagonal clean-four straddle opening has a finite cubic locus

**Exact scope.** Use the real ordinary order-14 width-19
M6 class-head straddle of the
[nonzero first strict tap proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-no-late-clean-five-straddle-second-tap/README.md),
including full \(E_{11}\), the original rank and
cancellation chart, the actual ordinary-zero
nonproper \(\theta\) pair \(p<i_2<j<i_3=15\), and
all original no-late guards. The first four true
proper reverse rows \(a,b,c,r\) are fixed distinct
positive Lobatto labels in physical reverse order.
They have exactly the literal terminal before
them, with no intervening original nonordinary
rows. For each of the 360 ordered placements the
actual normalized cubics \(X=D_b,\ Y_*=D_c,\ Z=D_r\)
lie in a finite necessary set of size at most
\(20\cdot2\cdot2=80\). The truly diagonal first
tap is already impossible in this chart.
The axial \(\theta\) and optional other signed gap
row have **not** been reconstructed or eliminated
here. Finite candidate cubics are not order-14
prefixes certified beyond these four comparisons.
No unrestricted stage bound changes.

## 1. True moment construction in the original field

Write \(y=1-c_{\mathrm{forward}}\), \(N=A^{\mathsf T}\)
in inverse order, \(v\) the original ordinary
covector, and \(D_t=d^\sharp_t/v_t\) at actual
proper rows, with the same true normalization
\(d^\sharp=N(vy^2)-vy^3/3\).
Here \(X,Y_*,Z\ne0\) at the actual proper rows:
off \(\theta\), the uncanceled clean signed
pools or actual shared mismatches are nonzero.
The literal terminal has \(y=0,d^\sharp=0\).
The true first proper gives \(D_a=a^3/6=e\).
At the second row its only earlier proper tap
and diagonal are forced in ordinary normalization by
\[
 u=(b^3/6-X)/[a(b-a)],\qquad
 \delta_b=b/2-(a/b)u .
\]
Let \(l(t)=X L_4(t)\), \(h(t)=X H(t)\) denote the
scaled true affine scalar degree-three and signed
\(Nd^\sharp\) comparators. Their original samples
give
\[
\begin{split}
 l(t)&=3aX/2+\frac{t-a}{b-a}
                  \left((b-a/2)X+b^3(b-2a)/12\right),\\
 h(t)&=aX/2+\frac{t-a}{b-a}
                  \left(X(\delta_b-a/2)+e u\right).
\end{split}
\]
In the first formula one may use the exact
\(y^3=(a+b)y^2-ab y\) on the true weighted prefix
\(0,a,b\). These are identities of degree at most one
and two in \(X\), respectively, with fixed nonzero
clock differences.

At actual row \(c\), let \(S_t=X\,N_{c,t}v_t/v_c\)
on \(t=a,b,c\). The true first three scalar
moments give
\[
 (\sum tS_t,\sum t^2S_t,\sum t^3S_t)
   =(Xc^2/2,\ Xc^3/3+X Y_*,\ Xc^4/4+Y_*l(c)).
\]
They determine \(S_t\) of bidegree at most
\((1,1)\) in \(X,Y_*\) by a nonsingular fixed
moment matrix. The true actual signed read
\(Nd^\sharp=d^\sharp H(y)\) gives the necessary
polynomial
\[
 P(X,Y_*)=eS_a+X S_b+Y_* S_c-Y_*h(c)=0 .
\]
It has degree at most two in each variable.

The actual scalar and signed quadratics
\(L_5,K_1\) are the paid \(M_5\) comparisons on
\(N(vy^4)-vy^5/5\) and \(N(yd^\sharp)\).
The scaled quadratic samples at \(a,b,c\) are,
respectively,
\[
\begin{array}{c|ccc}
 &a&b&c\\ \hline
 X Y_* L_5&
 9XY_* a^2/5&
 Y_*(u a^4+\delta_b b^4-b^5/5)&
 \sum t^4 S_t-Xc^5/5\\
 X Y_* K_1&
 X Y_* a^2/2&
 Y_*(e a u+X b\delta_b)&
 \sum tD_t S_t
\end{array}
\]
with \(D_a=e,D_b=X,D_c=Y_*\) in the last sum.
This determines \(X Y_* L_5(r)\) and \(X Y_* K_1(r)\)
by exact three-node interpolation, with bidegree
bounds \((1,1)\) and \((2,2)\) respectively.

At the next actual proper row \(r\), scale each
weighted tap by \(XY_*\) and call it \(B_t(Z)\),
\(t=a,b,c,r\). Four genuine scalar reads give
\[
(\sum t^k B_t)_{k=1}^4 =
\bigl(XY_*r^2/2,\ XY_*(r^3/3+Z),\
 XY_*r^4/4+Y_*l(r) Z,\
 XY_*r^5/5+XY_*L_5(r) Z\bigr).
\]
Write \(B_t=XY_* q_t+Z B_t^1\), where \(q_t\)
is the unique actual constant term after removing
\(XY_*\); it solves the four pure scalar moments
\(\sum t^k q_t=r^{k+1}/(k+1)\).
All \(B_t^1\) have bidegree at most \((1,1)\).
The focus remains the two genuine signed equations
at the fourth, now on this original nondiagonal chain:
\[
\begin{split}
 P_4(Z)&=eB_a+X B_b+Y_* B_c+ZB_r-Y_* h(r)Z=0,\\
 Q_4(Z)&=aeB_a+bX B_b+cY_* B_c+rZB_r-XY_*K_1(r)Z=0 .
\end{split}
\]
Their degrees in \(Z\) are at most two; there is
no division by a leading coefficient, no imposed
fourth diagonal, and no head donor yet in reverse.

## 2. Padded finite eliminant, including a dropped linear slope

The combination \(L(Z)=Q_4(Z)-rP_4(Z)=L_0+L_1 Z\)
cancels the actual own quadratic term.
Define
\[
 U=\sum_{t=a,b,c}D_t q_t,\qquad
 V=\sum_{t=a,b,c}(t-r) D_t q_t .
\]
Then \([Z^0]P_4=XY_*U\) and \(L_0=XY_* V\).
Put \(p_2=[Z^2]P_4,\ p_1=[Z]P_4\).
Any joint root of \(P_4,L\) gives the polynomial
\(p_2 L_0^2-p_1 L_0 L_1+[Z^0]P_4 L_1^2=0\)
even when the linear slope \(L_1\) is zero.
Indeed it is \(L_1^2 P_4(Z)\) after using
\(L_1 Z=-L_0\). Divide the exact common factor
\(XY_*\) (nonzero on the original actual chart) to obtain
\[
       F=p_2\,XY_* V^2-p_1 V L_1+U L_1^2=0.
\]
Here \(p_2\) has bidegree at most \((1,1)\);
\(p_1,L_1\) at most \((2,2)\); \(U,V\) are affine.
Thus \(F\) has bidegree at most \((5,5)\).
At each fixed ordered real \(a,b,c,r\) define
\[
                  R(X)=\det \operatorname{Syl}_{2,5}^{Y_*}(P,F)
\]
using the **padded** \(2,5\) degree limits.
A common actual finite \(Y_*\) puts its
nonzero evaluation column in this matrix's
kernel at \(X\), regardless of any degree
drop upon specialization. By five shifted
rows of \(P\) and two of \(F\), \(\deg_X R\le20\).
No formal \(X\) factor is divided from \(R\);
in particular, the resultant observation that
a modular degree is smaller is not used as a
characteristic-zero leading bound.

The independent arithmetic verifies that this
characteristic-zero polynomial is not identically
zero at each ordering. It suffices to test
one fixed \(X=1\): at all 360 placements in
each of three complete split primes, the
padded seven-row determinant has nonzero
reduction at **that same probe**. This makes
\(R\) nonzero over the original field and
leaves at most 20 actual \(X\) values. Probe
evaluation does not reduce an unknown
tableau root.

## 3. The two singular remaining fibres do not open continua

The only possible value where the \(Y_*^2\)
coefficient of \(P(X,Y_*)\) vanishes is
\[
          X_0=\frac{b^3(b-2a)(c-a)}
                     {12(b-c)(b-a/2)} .
\]
Indeed the quadratic coefficient is
\([l(c)-(a+b)X]/[c(c-a)(c-b)]\);
the coefficient of \(X\) in its numerator
is \((b-a/2)(c-b)/(b-a)\ne0\) on
all fixed pairs/triples (the half/double
guards are checked). At **this** \(X_0\)
the fixed arithmetic verifies \(P(X_0,0)\ne0\)
at all 120 ordered actual triples.
Thus \(P(X,Y_*)\) is never the zero
polynomial in \(Y_*\), including this
linear (or constant) degree drop.
For each \(X\) there are at most two \(Y_*\).

For fixed actual \(X,Y_*\ne0\), a continuum of
\(Z\) would require both \(P_4,L\) identically
zero, so \(U=V=0\). The fixed pure coefficients
\(q_a,q_b,q_c\) are nonzero as independently
verified; the two equations in \(X,Y_*\) thus
have the sole possible fixed values
\[
 X_*= -\frac{e q_a(c-a)}{q_b(c-b)},\qquad
 Y_{**}= \frac{e q_a(b-a)}{q_c(c-b)} .
\]
Their determinant is nonzero using the
distinct \(b,c\) and true nonzero tap values.
The complete check finds \(P(X_*,Y_{**})\ne0\)
at all 360 fixed ordered quadruples.
Hence there is always at least one nonzero
equation of degree at most two in \(Z\),
and this fibre has size at most two even if
\(L_1\) vanishes. The conclusion is an
original-field finite bound of 80, not a
residue-field candidate census.

## 4. Exact fixed-source controls and transfer

Use the reflection-invariant six proper
Lobatto roots of the fixed polynomial in
the parent. Its monic normalization by
\(429\) is integral at \(1237,202751,202987\).
Each prime splits all six into distinct
nonzero values, and every fixed coefficient
denominator above is checked to be a unit.
Thus at any place of the fixed splitting
field above one of these primes, the ordered
fixed labels specialize to one of the tested
ordered distinct cases. Reduction commutes
with each of the padded determinant entries
and fixed rational tests, including the two
singular-fibre guards. Nonzero reductions
prove the stated characteristic-zero tests;
no unknown \(X,Y_*,Z\) has been assumed integral.

Standard mode uses fixed-node moment cardinals
and modular Gaussian determinants. Direct
mode independently solves literal scalar
moment systems with exact rational Gaussian
elimination, reconstructs the pre-cancellation
polynomial separately to check its exact
\(XY_*\) identity, and uses a signed integer
row-denominator-cleared subset determinant.
Both reproduce all fixed checks and the
same product receipts. This does not lift
a modular degree drop to a characteristic-zero
degree claim.

~~~sh
sha256sum -c SHA256SUMS
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

Both modes also replay the pinned original
nonzero-first-tap result. No compiler is used.
