# Shared affine marker: exclude the clean-first mixed pair

**Theorem.** In the real width-nineteen aligned full-spread two-escape multiclock chart with \(Bv=0,\lambda=\mu=0\), retain the six-quiet inventory and its nonzero affine terminal marker with shared fixed interior root \(\eta\). Suppose \(v_7\ne0\). It is impossible for stages 8 and 9 to be clean then raw at the same clock. This treats only the clean-first common-clock arrangement. The raw-first arrangement and the unequal clock cases remain separate. Real unrestricted ERK12 remains **19–20**; exact original-coordinate proof, not native Lean.

## 1. The shared clock and the actual clean tenth row

Use the original compensated normalized inputs of the [fresh raw seventh inlet](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-raw-seven-two-clean/README.md#1-marker-independent-forward-calculations). Write \(t=c_3,\ a=X_8=X_9,\ b=X_{10}\), and let \(S,R\) be the harmonic raw sixth/seventh labels. Put \(e=S+R,\ h=SR\ne0,\ q(X)=X^2-eX+h,\ f(X)=X^2(2-X),\ T(X)=3X^2-15X+20\). The uniform cubic gives
\[
                  \mathcal V(X)=f(X)-4(X-1)q(X)/q(2).
\]
Stage 8 is distinct from the earlier clean labels \(0,2\), while its partner raw clock also avoids \(1,S,R\). Stage 10 is clean because all five raw-\(v\) coordinates already occur by 9; thus \(b\ne0,2,a\) by distinctness of the early clean clocks. The true \(F_+=X^5+X^2V\) slope at clean8 is \(\ell=2(a-2)^2/T(a)\).

At the raw ninth receiver the \(F_+\) base residual is \(d\,\mathcal V(a)(a-2)^2/(6T(a))\), where \(d=\mathcal V(a)-f(a)\ne0\). The added clean8 contribution to that test is \(a^2(a-2)^2\) times \(a(a^2-6a+10)/(2T(a))\). The ninth tap is therefore nonzero. The ratio of the \(F_0=X^5\) and \(F_+\) base residuals agrees for the two statuses at \(a\), with the ratio of their clean slopes; the corresponding ratio of the added donor coefficients must agree as well. The original donor identity gives
\[
                a^2(e-2)-2(a-1)h=0,\qquad m=2(a-1)/a^2,\quad e=2+mh .
\]
The true input to the driver at clean8 is zero, not its advanced \(W\)-read. Solving the \(F_+\) equation and using the true driver gives the original ninth \(W\)-excess divided by \((a-2)d\):
\[
                   \delta_9=-5\,\mathcal V(a)(a-2)/(12a[a^2-6a+10]).
\]
These are marker-independent original-row identities, all checked symbolically.

At clean10, the two added donors share the clock \(a\), but the actual \(W_9\) includes the nonzero extra advance just computed. For rows \(F_+,F_*=\tfrac32F_++W,F_0\), the normalized determinant, after \(e=2+mh\), is
\[
 \frac{5b^2(a-b)^2(b-2)\,[a^3h+4a^3-4a^2h-4a^2+4h]}
                {96a^2(a^2-6a+10)T(a)}\,Q(a,b),
\]
where
\[
 Q(a,b)=(3a^3-21a^2+58a-60)b^2
       -2(7a^3-42a^2+95a-80)b+4a(3a^2-13a+15).
\]
The prefactor is nonzero: the four-term expression in brackets is \(-h(a-2)\mathcal V(a)/a\). Thus \(Q(a,b)=0\). The symbolic replay derives the determinant using the five actual earlier columns and these two true extra columns, not independently assigned read values.

Let \(P(Y)=D_5(Y)/(Y-\eta)\), so on each early clean site
\[
 W_{\rm mark}(X)=-\tfrac23\,X P(tX)/P(2t),\qquad P(2t)\ne0 .
\]
The actual \(W_8=W_0(a,0)=-a^3T(a)/12\) gives
\[
 K(t,a)=\frac{8P(ta)-a^2T(a)P(2t)}{a-2}=0.
\]
At clean10 the true \(F_+\) coefficient of the normalized new tap sum is \(d(b)=a-1-\tfrac54\ell(b-2)\). The \(W\)-driver specifies that sum without dividing by \(d(b)\), so the original \(F_+\) equation and the marker give
\[
 R(t,a,b)=8E(a,b)P(tb)-T(a)b^2[2(a-1)T(b)-5(b-2)^3]P(2t)=0,\quad
 E(a,b)=2(a-1)T(a)-5(a-2)^2(b-2).
\]
This remains necessary if the coefficient \(d(b)\) vanishes. It does not introduce a spurious division at a rank-loss point.

## 2. Exact finite projection, including the exceptional labels

The polynomial \(R\) has the exact factor \(b-2\); use its quotient \(R'\) since \(b\ne2\). Put
\[
 F(t,a)=\frac{\operatorname{Res}_b(Q,R')}{a(3a^2-13a+15)(a^2-6a+10)} .
\]
This first quotient is exact. At \(a=0\) and at either root of \(3a^2-13a+15\), \(b=0\) is a common root. At a root of \(a^2-6a+10\), \(b=a\) is a common root: \(Q(a,a)=a(a-2)(3a-11)(a^2-6a+10)\) and \(R(t,a,a)=E(a,a)(a-2)K(t,a)\) with \(E(a,a)=a(a^2-6a+10)\). These factors of the divisor are distinct. The divisor is nonzero at an actual real \(a\ne0\), since both quadratics have negative discriminant. The first quotient has degrees at most eight in \(t\) and thirteen in \(a\).

The second resultant \(G(t)=\operatorname{Res}_a(K,F)\) has degree at most 68, rather than the naive bound 76. To see this, write \(\epsilon=1/t\) and normalize \(K\) by \(t^{-4}\). Its leading \(a\)-polynomial at \(\epsilon=0\) is \(-5280a^2(a-4)\). Both formal roots approaching zero have valuation two in \(\epsilon\): the normalized clean equation equates \(a^2T(a)t^{-4}P(2t)\) with \(8t^{-4}P(ta)\). If \(0<\operatorname{ord}(a)<2\), the former has strictly smaller valuation, while if \(\operatorname{ord}(a)>2\), the nonzero constant of \(P\) gives order exactly four on the latter. At either root, \(Q\) has one simple \(b=O(a)\) branch and one branch near \(8/3\), because \(Q(0,b)=-20b(3b-8)\). In \(t^{-4}R\) on the former branch, \(E\) has order at least two, \(t^{-4}P(tb)\) order at least four, and \(b^2[2(a-1)T(b)-5(b-2)^3]\) order at least six. Thus \(t^{-8}\operatorname{Res}_b(Q,R')\) vanishes to order at least six there. Removing the safe factor \(a\) lowers this by two, so each of the two roots contributes at least four powers of \(\epsilon\) to the second resultant. Its degree bound drops by at least eight.

Also \(t^2\mid G\) exactly. At \(t=0\) the clean polynomial \(K\) has a simple root \(a=1\); \(Q(1,b)=-20(b^2-2b-1)\) has two simple roots different from 2. At both of them \(R(0,1,b)=40P(0)(b-2)[b^2(b-2)^2-1]=0\). Along the formal \(K\)-branch near \((0,1)\), the two \(Q\)-branches therefore contribute at least two powers of \(t\), and neither safe division changes those orders.

There are two additional exact factors of \(G/t^2\): \(K(t,2)\) and \(K(t,11/3)\). At \(a=2\), \(Q\) has root \(b=2\) and \(R'(t,2,2)=8K(t,2)\). At \(a=11/3\) and \(b=a\), \(Q=0\) and \(R' = E(a,a)K(t,a)\). The two quartic factors are individually squarefree and coprime and do not meet zero, as certified at the good place. Thus the final projection has degree at most \(68-2-4-4=58\). A genuine candidate in one of the two exceptional quartics is handled **before** using the ordinary projection.

At prime 1697 the five fixed roots \(\eta\) split simply. In all forty exceptional \(t\)-residues the actual \(a\)-equations have full cubic leader in \(K\) and common residue gcd exactly \(a-2\) or \(a-11/3\) as appropriate. The exact shared factor at the corresponding \(a\) can be divided on both sides (in the actual characteristic-zero fiber), leaving a constant residue gcd; hence no different \(a\) is possible. The former clock is forbidden. In the latter case the \(b\)-equations likewise have full quadratic leader in \(Q\) and exactly the common residue factor \(b-a\). That exact common factor is known from \(K(t,a)=0\); its removal excludes any fresh \(b\). Thus the artifact branches are fully covered, not simply deflated as if forbidden by assumption.

For each \(\eta\) the remaining projection has degree exactly 58 at the good place, with nonzero leader and simple residues. In each of these 290 \(t\)-residues the actual \(a\)-equations have unit cubic leader and common linear gcd, with all later fixed denominators units. Thus any ordinary \(t,a\) is algebraic and integral there. No residue reconstruction of \(b\) is needed in the ordinary branch.

## 3. The original raw marker leaves only \(h=a^2\), which is forbidden

Let \(\theta=\eta/t,\ \mu=-3t^2P(2t)/2\). Write the actual cubic marker \(\mathcal M=L+(X-1)(X-2)(u+vX)\), where \(L\) is affine with \(L(1)=F_{\rm mark}(t)\), \(L(2)=-F_{\rm mark}(2t)/4\) and \(F_{\rm mark}(Y)=YD_5(Y)\). For the two original harmonic sites, put \(W_h=X^2(X-1)(3X-7)/3\). Their markers give
\[
  X(X-2)(u+vX)\equiv H_2(X)\pmod{q(X)},\qquad
  H_2=-\frac{F_{\rm mark}(tX)-\mu(X-\theta)W_h(X)-f(X)L(X)}
                {X(X-1)(X-2)} .
\]
All three removed factors are polynomial: at 0 all terms vanish, at 1 the actual raw marker fixes \(L(1)\), and at 2 the harmonic \(W_h(2)=-4/3\) is exactly the clean5 calibration. Since \(q(2)\ne0\), the division by \(X-2\) is legitimate in the actual congruence. The resulting \(H_2\) has degree at most three.

As \(X(X-2)\equiv h(mX-1)\pmod q\) and \(\operatorname{Norm}_q(mX-1)=1-2m=(a-2)^2/a^2\ne0\), \(h(u+av)\) is affine in \(h\). Explicitly, if \(A+B X\) is the remainder of \(H_2\), it is
\[
             \frac{(em-1)A+hmB-a(B+mA)}{1-2m};
\]
the replay verifies its affine degree exactly for independent coefficients of \(H_2\).

The two actual sites at \(a\) have the same scalar marker value. Subtract their marker equations and use the earned ninth \(W\)-excess from §1. Since \(\mathcal V(a)\ne0\), the resulting necessary equation, multiplied by \(h\), is
\[
    h\mathcal M(a)
      +\mu(a-\theta)\left[h(14-3a^2-3a)/12
                     -\frac{5h\,d(a-2)^2}{12a(a^2-6a+10)}\right]=0 .
\]
It is linear in \(h\), since \(hd=-4(a-1)q(a)/(1-2m)\). Its formal root \(h=a^2\) is exact: then \(q=(X-a)^2\), \(d=0\), and the harmonic congruence evaluated at \(a\) says \(\mathcal M(a)\) is the harmonic marker with \(W_h(a)\). The clean8 marker gives \(F_{\rm mark}(ta)=\mu(a-\theta)W_0(a,0)\), and \(W_h(a)-W_0(a,0)=f(a)(14-3a^2-3a)/12\), giving the displayed linear equation. This use of the virtual double root only proves a polynomial identity; no actual duplicate root is assumed. Its leader is a unit in all 290 ordinary residue pairs. So the required actual \(h\) must equal \(a^2\), which would make both harmonic raw labels equal to \(a\), contrary to their distinctness. This excludes the clean-first shared-clock branch.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
