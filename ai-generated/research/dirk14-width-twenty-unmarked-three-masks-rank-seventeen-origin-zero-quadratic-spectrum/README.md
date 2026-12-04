# A hidden-origin zero quadratic has at most thirteen fifth clocks and a nonzero fourth diagonal

**Necessary conditions.** Consider the real ordinary width-20 order-14, cleared non-\(C(2)\) three-mask \(f_4=4\), nonzero-moving rank \((e_6,e_7,e_8,e_9,e_{11})=(13,14,15,17,20)\) cell, invariant adjoint rank three, no irregular poles, and a repeated exterior terminal **pair**. Suppose the literal projected exterior weighted origin is strictly between the fifth and sixth distinct proper projected witnesses. The fifth clock \(r=z_5\) belongs to a list of at most thirteen positive real numbers, all at most one, and none of the first five proper clocks is a live pole. The fourth proper projected diagonal is necessarily nonzero. These are necessary conditions for this placement in nonproper geometries, not a closure of it or of other width-twenty cases.

## 1. The two surviving normalized polynomial shapes

The [actual origin-pivot proof](../dirk14-width-twenty-unmarked-three-masks-rank-seventeen-origin-pivot-exclusion/README.md) applies irrespective of \(K=M_4\cap U\) to refund the weighted origin after fifth, using only its genuine unanchored degree-five input and commutator. Its strict-origin cut extends the fifth-head ratio to all five proper witnesses:
\[
             w_i=z_i W'(z_i)/\ell(z_i),\quad
     W=V_5=(x-r)V,\quad V=V_4,\quad \ell=a+bx ,
\]
with all five \(\ell(z_i)\ne0\) and no proper head split through the strict origin prefix. That proof already excludes \(Q_2(V)\ne0\) in this placement, so take its remaining actual \(Q_2(V)=0\). The original \(M_5\) pure degree-four error is affine; the quadratic correction vanishes for this precise input. Thus the two literal pure reads through fifth and through the origin are
\[
                \ell L_1 V=D W'+E W,\qquad
                \ell L_1 W=A W'+B_0 W ,
 \tag{1}
\]
where \(L_1=x^{-1}J\), \(D\) affine, \(E\) constant, \(A\) at most quadratic, \(B_0\) affine. The weighted origin really gives \(A(0)=0\). The prior paired elimination now gives
\[
 A=s x(x-r),\quad A'+B_0=k(x-r),\quad
 s x(D'+E)=kD,\quad
 b=6(k+3s),\quad a=(s-k)r,\qquad s\ne0 .
\]
Here the identity \(A(r)=0\) still follows from the first four proper roots and \(\ell(r)V(r)\ne0\), independent of the top of \(D\). Also \(D\not\equiv0\), or the nonzero quartic \(L_1 V\) would have five roots (all where \(\ell\ne0\)).

Write \(t=k/s\). If \(k=0\), \(t=0\). If \(k\ne0\), the differential identity gives \(D(0)=0\), so \(D=d x,\ d\ne0\). At zero the first identity in (1) then gives \(E=k-s\), since \(W(0)=-rV(0)\). Thus \((s-k)(d-s)=0\). If \(k=s\), \(t=1\). Otherwise \(d=s\) and the leading first identity \(b/5=5d+E=4s+k\) gives \(t=2\). The complete literal second equation, after factoring \(s\), is
\[
 ((1-t)r+6(t+3)x)L_1 W
                  =x(x-r)W'+((t-2)x+(1-t)r)W .
 \tag{2}
\]
Rescale \(x=r y\), which affects only algebra, not chronological order. Write \(\widehat W(y)=r^{-5}W(ry)\), monic. For \(i=1,\ldots,5\), the ratios of its consecutive coefficients are determined by
\[
             i^2(i+t)\widehat W_i
                =(i+1)(i-6)(i+t+3)\widehat W_{i-1};
\]
the denominators are nonzero on the three listed charts. At \(t=2\) the recovered polynomial fails the first identity (1) with \(D=x,E=1\) on \(r=s=1\); for the normalization \(W(0)=1\) the residual is
\(-x(18x^3-45x^2+40x-15)/30\ne0\).
The two possible monic normalized shapes are therefore
\[
\begin{array}{ll}
 t=0:&\widehat W=(y-1)(336y^4-539y^3+261y^2-39y+1)/336,\\
 t=1:&\widehat W=(y-1)(126y^4-224y^3+126y^2-24y+1)/126 .
\end{array}
\tag{3}
\]
Both have simple nonzero roots, consistent with the five actual distinct proper labels. No assertion about the sign ordering of those labels is used.

## 2. Actual Legendre relation and exact resultant checks

Normalize the real shifted Legendre function in reflected clock as \(L(x)=P_7(1-2x)\), so \(L(0)=1\). The actual exterior relation proved in the [core/regular analysis](../dirk14-width-twenty-unmarked-three-masks-no-pole-rank-exclusion/README.md) is \(w(x) S(x)=L(x)\) for the same polynomial \(S\) of degree at most three, including equality at any genuine regular pole. In particular \(S(0)\ne0\) because the original exterior terminal head is defined, finite and nonzero. Put \(\widehat \ell(y)=1-t+6(t+3)y\). Using the genuine amplitudes at the five proper roots, the degree-at-most-four interpolant
\[
 \mathcal I_t(y;r)=
       \left[\widehat\ell(y)L(ry)/(y\widehat W'(y))\right]\pmod{\widehat W}
\]
equals \(r^4 S(ry)/s\) on these roots and hence as a polynomial. The notation denotes multiplication by the exact inverse of \(y\widehat W'\) in the quotient ring; it exists because the physical roots are distinct and nonzero. No denominator \(S\) or formal pole value is divided out. Its fourth coefficient must vanish, and the primitive exact polynomials for that coefficient (up to nonzero scales) are
\[
\begin{split}
 P_0(r)&=(r-1)(429r^6-1287r^5+1485r^4-825r^3+225r^2-27r+1),\\
 P_1(r)&=(r-1)(2288r^6-6721r^5+7535r^4-4015r^3+1025r^2-109r+3).
\end{split}
\tag{4}
\]
Each has six simple roots in six rational positive disjoint intervals below one, and the additional simple root one (exact signs replayed). For \(t=1\), the gcd of \(P_1(r)\) and \(\mathcal I_1(0;r)\) is exactly \(r-1\), hence \(r=1\) is impossible by \(S(0)\ne0\). This gives at most thirteen actual \(r\)'s across the two branches. The resultant of \(\widehat W(y)\) and \(L(ry)\) is coprime to \(P_t(r)\) in both branches (verified exactly). Thus none of these five actual clocks is a Gaussian zero, and none is a live pole.

## 3. A genuinely explicit fourth would contradict the literal terminal head

Suppose additionally that the full projected fourth diagonal were zero. Partially project all nonterminal local classes, leaving both actual exterior origin rows unchanged. Even for an arbitrary nonproper \(K\) its proper diagonal agrees with the full one (same proper input reinsertion and output class sum). The partner \(p\) is later than fifth, so the partial strict fourth has only the physical \(s\) origin. The earlier [strict-fourth terminal calibration](../dirk14-width-twenty-unmarked-three-masks-rank-seventeen-proper-plane-mixed-origin/README.md#1-a-partial-projection-keeps-the-actual-first-origin-to-calibrate-its-head) uses only the degree-five projected moving \(h\mathcal P_2\) proper budget on this partial cut, the absence of a split proper label, and this explicit diagonal. The degree-five budget holds even if the partial core contains non-\(K\) lines, since \(NU\subset M_6\) and the single leftover local line is supported only at the two origins. The head ratio is not proportional to \(x-r\) because \(\ell(r)\ne0\). Hence that exact calibration gives
\[
                     w_s=-rV(0)/\ell(0)=W(0)/\ell(0).
 \tag{5}
\]
In particular \(\ell(0)\ne0\) and only \(t=0\) remains. From the literal Legendre relation at coordinate \(s\), \(S(0)=1/w_s=\ell(0)/W(0)\). In normalized variables this says \(\mathcal I_0(0;r)=1/\widehat W(0)\). The exact gcd of this equation's polynomial with \(P_0\) is one: the terminal polynomial up to a nonzero factor is
\[
 205920 r^7-840840 r^6+1397088 r^5-1212750 r^4
      +588000 r^3-158760 r^2+23520 r-2569 .
\]
This is impossible along with (4), and establishes the genuinely nonzero fourth diagonal. In particular by its actual commutator coefficient formula both \(Q_2(xV_3)\) and \(1-\tau_2\) must be nonzero. No proof that the remaining thirteen normalized real clocks are feasible tableaus is given.

## Replay

Both exact modes solve the five-node interpolation by different rational procedures, verify the correct coefficient signs and recurrence, and check the gcd and resultant guards over \(\mathbb Q\). The input spectra are physical consequences of the upstream original signed/ordinary order conditions, not a full-width theorem.
