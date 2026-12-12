# An origin eighth is impossible in the shared-affine clean-seventh core

**Theorem.** In the real width-nineteen aligned full-spread two-escape multiclock six-quiet core with \(Bv=0,\lambda=\mu=0\), suppose the terminal nonzero affine marker shares an interior fixed abscissa \(\eta\), and the original seventh stage is clean. Then the original raw eighth stage cannot have numerical abscissa zero. The new argument excludes a fifth raw stage at 9 paired with clean10; together with the previous clean9 and unequal raw9/clean10 exclusions it covers every chronology with an origin eighth. In particular it does **not** exclude a nonzero full-rank coincident eighth/ninth pair. The unrestricted real ERK12 interval remains **19–20**. This is exact arithmetic on original rows, not native Lean.

## 1. The original paired ninth and tenth rows

Use the normalized inputs in the [unequal ninth/tenth proof](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-origin-eight-raw-nine-unequal-ten-exit/README.md#1-why-the-unequal-clean-tenth-has-the-same-finite-inlet-as-a-clean-ninth). Write \(t=c_3\ne0\), \(S=X_6=X_7\), and \(y=X_9=X_{10}\). The physical raw clocks \(1,2,S,0,y\) are five distinct numerical abscissae. In particular \(y\ne1\) in **characteristic zero**, not just in the residue calculations; also \(y\ne0,2,S\) and \(S\ne0,1,2\). Let
\[
\begin{aligned}
 T&=3S^2-15S+20,&
 \Xi&=9S^3-39S^2+50S-12,\\
 B_*&=-3S^2+2Sy+11S-5y-10,&
 H&=12y^3-(15S+45)y^2+(60S+40)y-60S,\\
 \Gamma&=(-9S^3+21S^2+8S-20)y+(6S^2-18S+8)y^2+18S^3-66S^2+60S .
\end{aligned}
\]
The five paid columns on stages 3–7 are invertible. The three original sixth-grade equations have a raw-head cubic times \(V\) and a clean-fitted affine term times the actual \(W\). The replay computes the first raw-head cubic afresh by Lagrange interpolation at the four real raw sites \(1,2,S,0\); the normalized origin coefficient does not depend on \(V_8\). The true driver \((X-1)V\) gives zero rebate for origin8. The first original sixth-grade row at raw9 is therefore exactly a nonzero multiple of
\[
                       y\Gamma-\Xi V_9=0 .
\]
Here the multiplier is \(y(y-S)(y-2)/(12T)\), which is nonzero because \(T>0\) and the physical labels are distinct. In particular this identity has **not** divided by \(\Xi\).

The true paired clean10 has only origin8 and raw9 as additional donors. In its first sixth-grade equation the former's column vanishes, and the latter's coefficient is \(-S y(y-1)(y-2)(y-S)B_*/T\), independently of \(V_9\). Its base residual is \(y^2(y-S)(y-2)\Gamma/(12T)\). Consequently its unscaled tap \(\tau\) to raw9 satisfies \(12S(y-1)B_*\tau=y\Gamma\). The raw9 driver rebate is \(-5y(y-1)(y-2)(y-S)\), also independently of \(V_9\). The original scalar advances are thus \(W_9=W_0(y,V_9)\) and \(W_{10}=W_0(y,0)-5\tau y(y-1)(y-2)(y-S)\), where \(W_0(y,0)=y^2H/12\).

Write \(P(Y)=D_5(Y)/(Y-\eta)\) and \(P_2=P(2t)\). This is a quartic with nonzero constant term, distinct roots, and leading coefficient 132. Its scale \(P_2\) is nonzero by the actual clean5 marker \((X_5,W_5)=(2,-4/3)\), different from the later shared host. The original clean marker gives \(W_{10}=-(2/3)y P(ty)/P_2\). Without any \(\Xi\) division, if \(B_*\ne0\) this and the first paired row give
\[
 R(t,S,y)=8SB_*P(ty)+yP_2\bigl[SB_*H-5(y-2)(y-S)\Gamma\bigr]=0.
\]
The clean7 marker similarly gives \(8P(tS)-S^2TP_2=0\).

### The \(\Xi=0\) branch does not use the inverted row

The undivided raw9 equation gives \(\Gamma=0\). Modulo \(\Xi\) the exact remainder of \(\Gamma\) is
\[
       2(y-1)\left[(3S^2-9S+4)y-(6S^2-20S+12)\right].
\]
This uses the physical guard \(y\ne1\). The cubic \(\Xi\) has unit leader and simple reduction at 1697. Its three residue roots all make \(3S^2-9S+4\) a unit, so \(y=(6S^2-20S+12)/(3S^2-9S+4)\) is algebraic and integral. All three roots also make \(S,y,T,B_*\) and the used label differences units. Thus \(\tau=0\) here, and the same equation \(R=0\) is valid with \(\Gamma=0\), with no recovered value of \(V_9\). At each of the three roots and each of the five fixed hosts, the clean7 equation has a unit quartic leader in \(t\) and constant gcd with \(R\). The actual scale would be integral and reduce to a common root. These fifteen exceptional cases are excluded independently of all \(\Xi\)-inverted computations below.

### The ordinary paired markers give a linear equation in \(y\)

If \(\Xi\ne0\), then \(V_9=y\Gamma/\Xi\ne0\). The first paired clean row forces \(B_*\ne0\) and gives \(\tau/V_9=\Xi/[12S(y-1)B_*]\). Use the notation \(\theta=\eta/t,\ \nu=-3t^2P_2/2\) for the marker. Since \(W_0(z,V)\) is affine in \(V\), let \(W_{0,V}(z)\) denote its coefficient. The true raw marker interpolant \(\mathcal M(z)\) satisfies that the cubic \(\mathcal M(z)+\nu(z-\theta)W_{0,V}(z)\) vanishes at \(0,2,S\): at the latter two labels both original raw and clean inputs are present, and at the origin the rebate is zero and the clean base value is zero. At the raw label 1, the true values are \(V=1,W=0\), with \(W_{0,V}(1)=(15S-7)/12\). The cubic therefore equals \(c_0z(z-2)(z-S)\), where
\[
           c_0 = \frac{t(t-\eta)[8P(t)-(15S-7)P_2]}{8(S-1)}.
\]
Subtract the original paired markers and use the actual driver rebate and nonzero \(y(y-2)(y-S)V_9\). The resulting equation is
\[
 \ell(t,S,y) =
  S(t-\eta)[8P(t)-(15S-7)P_2]B_*
       -5(S-1)\Xi P_2(ty-\eta)=0 .
\]
The symbolic replay derives the first original rows directly, and the residue replay additionally verifies both original first rows and the undivided raw9 marker on every remaining candidate. Neither replay infers the value of the arbitrary original nonzero \(V_8\).

## 2. Complete projection and exact removal of the \(y=1\) factor

Use polynomial quotients
\[
  K=\frac{8P(tS)-S^2TP_2}{S-2},
  \qquad
  R_1=\frac{R/(y-2)-SB_*(S,S)K}{y-S}.
\]
Indeed \(H(S,2)=-4\), \(H(S,S)=-ST\), and direct evaluation proves both divisions. Physical labels differ from both divided values. Set
\[
 E=\operatorname{Res}_y(\ell,R_1),\qquad J=\operatorname{Res}_S(K,E),\qquad
 L=[S^3]K,\qquad K_1=K(t,1)/t .
\]
Their degree accounting and exact projection factors are as follows. Roots and local orders in the proof may be calculated in an algebraic closure, regardless of whether a physical tableau is real.

| Quantity or factor | Characteristic-zero bound or guaranteed multiplicity | Verified residue coverage |
|---|---|---|
| \(E\) | \(t\)-degree \(\le19\), \(S\)-degree \(\le17\) | Both attained at each of the five hosts |
| \(J\) | \(t\)-degree \(\le121\), including two order-two contacts at \(t=\infty\) | Full degree 121 and unit leader |
| \(t\) | \(t^7\mid J\) | Physical \(t\ne0\) |
| \(L\) of degree four | \(L^3\mid J\) at simple poles | Twenty roots; quadratic \(K\) retains unit leader with constant gcd |
| \(P_2\) of degree four | \(P_2^3\mid J\) | Physical scale \(P_2\ne0\); sixty exact contact guards |
| \(K_1\) of degree three | \(K_1^3\mid J\) | Fifteen roots; actual finite \(S=1\) only |
| Exact old \(y=1\) factor \(J_0\) | Degree \(\le19\), \(J_0\mid J\) | Ninety-five roots; actual finite \(y=1\) only |
| Remaining projection | Degree \(\le62\) | 310 ordinary lifted triples, no label or denominator collision |

Here are the characteristic-zero details behind the degrees and multiplicities.

1. The degrees of \(\ell\) in \((t,S,y)\) are at most \((5,4,1)\), and those of \(R_1\) at most \((4,5,3)\). The first resultant is the cube of the slope of \(\ell\) times \(R_1\) evaluated at the linear root, as a rational polynomial identity. This yields the table's bound for \(E\), and the naive degree \(125\) for \(J\). Write \(\epsilon=1/t\), and let \(p_i\) be the coefficient of \(Y^i\) in \(P\). The leading normalized \(K\) is \(-40p_4 S^2(S-4)\). For its two roots tending to zero, substitute \(S=\epsilon^2 s\) in its numerator: after normalizing by \(t^4\) and dividing by \(\epsilon^4\), the limit is \(8p_0-320p_4s^2\), with two simple nonzero roots. At both small branches the linear slope after normalizing by \(t^5\) is nonzero. Its root has \(y=\eta/t+O(\epsilon^2)\), because the first term in \(t^{-4}\ell\) is \(O(\epsilon)\), while the coefficient of \(ty-\eta\) tends to a nonzero limit. Along these branches the two terms in \(t^{-4}R\) have orders at least six and three, respectively. On \(K=0\), division by \((y-2)(y-S)\) loses just one power. Thus \(t^{-4}R_1\) vanishes to order at least two at each small branch. The third \(K\)-root is bounded and polynomial degree alone controls it. The normalized second resultant loses at least four orders, giving \(121\).
2. At a simple root of \(L\) the coefficient of \(S^2\) in \(K\) is nonzero, checked at all good residues, and one root of \(K\) escapes with a simple pole. The literal degree-four coefficient in \(S\) of \(\ell\) is \(45tP_2(1-y)\). Here \(tP_2\) is a unit, so the associated \(y\)-root tends to 1. The degree-four terms of \(SB_*H\) and \(-5(y-2)(y-S)\Gamma\) cancel identically for bounded \(y\); hence \(R=O(S^3)\). Along \(K=0\) we have \(R_1=O(S^2)\) (the divisor \(y-S\) has a simple pole in \(S\), and \(y-2\) is bounded away from zero). Consequently the first resultant \(E\) grows at most as \(S^{12+2}\) there. The factor \(L^{17}\) in the outer resultant leaves three powers of \(L\); the other \(K\)-roots remain bounded.
3. At \(P_2=0\), the three roots of \(K\) are the three other quartic roots divided by \(t\), excluding \(S=2\). They are simple. The checked units are \(t,t-\eta,P(t),S,2S-5\) and the two differences between the root of \(B_*(S,y)\) and \(2,S\); the quartic's four roots and these exact expressions have sixty guarded residues. At each of these branches \(\ell\) becomes a nonzero multiple of \(B_*\); \(R\) vanishes at its linear root. Thus each of the three \(K\)-branches contributes at least one power of \(P_2\).
4. At a root of \(K_1\), \(S=1\) is a simple root of \(K\) (the replay checks its derivative), and both coefficients of \(\ell\) vanish there. The resultant is homogeneous of degree three in those coefficients. Thus the corresponding branch contributes at least a cube of \(K_1\).
5. At \(t=0\), \(K=-p_0(S-1)(3S^2-6S-4)\) has three simple roots. On the two roots of the quadratic, the linear \(\ell\)-slope is nonzero, its \(y\)-root tends to \(2-S\), and \(R_1(0,S,2-S)=0\) modulo that quadratic. These contribute at least one order each. At \(S=1\), write \(S=1+s_1t+s_2t^2+O(t^3)\), with \(s_1=-8p_1/(7p_0)\), \(s_2=-8(3p_0p_2-2p_1^2)/(7p_0^2)\). The linear slope in \(\ell\) has order one, with leading factor \(192\eta p_1(y-1)t/7\), and its root satisfies \(y=1-11p_1 t/(21p_0)+O(t^2)\). The constant and first derivative of \(R_1\) along this pair vanish (the symbolic replay checks both identities). The first resultant contributes at least five orders from this branch, giving at least seven total.
6. The remaining collision factor is exact over characteristic zero. Put \(J_1=R(t,S,1)\); then \(\ell(t,S,1)=(t-\eta)J_1\) and \(J_1(t,1)=5K(t,1)\). The polynomial \(\operatorname{Res}_S(K,J_1)\) has degree at most 24 because both inputs have \(t\)-degree at most four and \(S\)-degree at most three. At \(t=0\) its branch at \(S=1\) contributes at least two orders: in item 5 the first coefficient of \(\ell\) along that branch is zero at \(y=1\), and \(t-\eta\) is nonzero at zero. The simple \(S=1\) branch at each root of \(K_1\) contributes another factor \(K_1\). Thus
\[
                J_0=\operatorname{Res}_S(K,J_1)/(t^2K_1)
\]
has degree at most 19. The reduction gives a full-degree square-free polynomial coprime to \(t,L,P_2,K_1\). Hence its characteristic-zero roots are simple and avoid all old divisors. At each such root, \(K,J_1\) have a finite common \(S\) since \(K\) has nonvanishing leader. This \(S\) cannot equal 1, since \(K(t,1)=tK_1\). The same \(S\) makes \(R_1(t,S,1)=\ell(t,S,1)=0\), so \(J_0\mid J\). At these roots every actual common \(S\) of \(K,E\) is this very same \(S\): the replay exhibits the same monic linear gcd for \(K,E\) and \(K,J_1\). Unit leading coefficients and that residue gcd bound the characteristic-zero gcd degree by one, and a common finite root was just proved to exist. The coefficient of \(y\) in \(\ell\) is a unit at the recovered \(S\), so the actual \(y\) equals 1. This contradicts the original distinct raw clocks. Thus the ninety-five reductions at \(y=1\) are **not** residue-only exclusions; they lift to exact structural coincidences. The physical guard \(y\ne1\) was given before this projection.

The five fixed hosts split simply at 1697. The reduction verifies all characteristic-zero factors in the table have their required degrees, are pairwise coprime apart from the listed multiplicities, and are individually square-free before powers are taken. At \(L=0\), the actual \(K\) retains a unit quadratic leading coefficient, so any actual \(S\) is integral and would contradict the checked constant gcd. At \(K_1=0\), \(S=1\) is an actual finite common root of \(K,E\); the unit leading cubic and degree-one residue gcd imply no other actual \(S\). This contradicts \(S\ne1\). Neither argument removes a residue-only clock equality. Deflating the exact factors gives \(\deg[J/(t^7L^3P_2^3K_1^3J_0)]\le62\), with unit leading coefficient and simple roots at every fixed host. Consequently an ordinary scale \(t\) is algebraic and integral at the chosen place.

At every one of the 310 remaining residue roots \(K\) has unit cubic leader and common monic linear gcd with \(E\). This makes an actual \(S\) integral and specifies its reduction. The solitary linear root of \(\ell\), with unit slope, then gives the reduction of the integral \(y\). Each denominator used in the reconstruction (including \(t,S,S-1,S-2,T,\Xi,P_2,B_*,y-1\)), the required differences of physical labels, and the recovered \(V_9\) are verified nonzero there. The first residue field takes the irreducible factor for the reduction of \(t\), and all following linear gcds are computed in that field. Arbitrary original taps and \(V_8\) are never assumed integral. All label restrictions in the ordinary scan pass as units; no residue-only clock collision is silently discarded.

## 3. The paired clean tenth still cannot be followed by the original clean eleventh

The first twelve rows have six distinct clean clocks. The four known ones here are \(0,2,S,y\), with physical clean10 at \(y\). Apply the [exact early-hull Cauchy remainder](../erk12-nineteen-aligned-five-seven-two-escape-six-dirty-marker-census/README.md#6-exact-early-hull-remainder-condition-for-the-shared-marker) to their reflected monic quartic times an unknown monic quadratic. Its two linear coefficient equations have a unit minor in every ordinary field, recovering the monic quadratic for the two actual remaining clean clocks. They are thus integral.

At clean11 the three additional donors are the normalized origin8, the actual raw9 with values \(V_9,W_9\), and the actual paired clean10 with \(W_{10}=W_0(y,0)-5\tau y(y-1)(y-2)(y-S)\). Although the last two have the same clock, their raw and advance reads differ and both physical columns are retained. The three grade-six rows and the original driver equation are four equations for these three additional taps; the first tap absorbs only the actual nonzero \(V_8\). The replay independently builds all nine original rows on the eight donors and eliminates just the five old paid columns, obtaining exact polynomial equality with the displayed reduced compatibility construction. The augmented determinant and the recovered clean-clock quadratic have constant gcd in all 310 fields. Any actual clean11 would reduce to a common root, which is impossible.

This excludes the coincident raw9/clean10. The [unequal case](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-origin-eight-raw-nine-unequal-ten-exit/README.md) excluded all other raw9 rows after an origin8; if 9 is clean the [previous origin exit](../erk12-nineteen-aligned-five-seven-two-escape-core-zero-cubic-image-shared-marker-clean-seven-origin-eight-clean-nine-exit/README.md) applies. Those three alternatives exhaust the stated origin8 inventory only.

    sha256sum -c SHA256SUMS
    sha256sum -c JOIN_INPUTS.sha256
    set -o pipefail
    python -B replay.py | diff -u replay.expected.txt -
