# One-parameter chronology in the eight-weight literal-origin chart

**Scope.** Consider the [normalized seven-pair width-twenty real DIRK14 chart](../dirk14-width-twenty-low-fifteen-nineteen-seven-pair-mask-prefix/README.md) with \(e_6=12,e_7=15,e_{11}=19,e_{12}=20\), eight physical ordinary weights, and the literal first class weighted. This is the rank-five mask case with no first-class exclusion. The eight weighted clocks are [distinct](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-distinct-clock/README.md); the actual first raw is weighted, at zero (if its later peer alone were weighted, the sixth head would vanish on both, contradicting the paid pair difference). No literal terminal clock, positivity of ordinary weights, or inside-interval premise is imposed.

For all these tableaux, at least four distinct nonzero weighted classes have made their physical debuts by the second nonorigin physically weighted row. Except on a finite one-parameter exceptional locus, all seven nonzero weighted classes have done so. This is a chronology reduction, not an exclusion of every eight-weight tableau in the chart.

## 1. Actual quadrature, coefficient signs and the two outside regimes

Let \(L_n\) be shifted Legendre, \(L_n(1)=1\), and put
\[
              J_n(x)\coloneqq\frac{L_{n+1}(x)+L_n(x)}{2x}.
\]
The numerator vanishes at zero, so this is a degree-\(n\) polynomial with positive leading coefficient. \(J_n\) is orthogonal to degrees below \(n\) for \(x\,dx\) on \([0,1]\). The full eight-node hull contains \(x\); degree-thirteen ordinary quadrature makes its quotient by \(x\) orthogonal to \(\mathcal P_5\) for \(x\,dx\). Thus its seven nonzero roots are those of
\[
               W_\theta=J_7+\theta J_6,\qquad H_\theta=xW_\theta
\tag{1}
\]
for some real \(\theta\); the scaling in (1) has leading coefficient independent of \(\theta\). Conversely, with distinct nonzero roots, interpolating weights at zero and these roots give degree-thirteen exact ordinary quadrature: divide a degree-thirteen test by \(H_\theta\) and apply its \(\mathcal P_5\) orthogonality to the quotient. This converse is a statement about quadrature alone, not a construction of a DIRK tableau.

The \(x\,dx\) Christoffel–Darboux kernel through degree six is a positive constant times
\[
   \frac{J_7(x)J_6(r)-J_6(x)J_7(r)}{x-r}.
\]
This follows equally by telescoping the orthogonal-polynomial three-term recurrence. Its diagonal is strictly positive at every real \(r\), so \(J_7/J_6\) is strictly increasing between its poles. The poles are the six simple proper roots of \(J_6\). Each branch has end limits \(-\infty,+\infty\) (at infinity use the positive leading ratio, and at poles use the positive Wronskian). Hence the seven roots of \(W_\theta\) are simple, one in each interlacing interval, varying continuously with \(\theta\). The endpoint ratios are \(J_7(0)/J_6(0)=-8/7\) and \(J_7(1)/J_6(1)=1\). Therefore:
* the smallest nonzero weighted clock is negative precisely for \(\theta>8/7\), with \(\theta=8/7\) forbidden because it repeats zero;
* the largest is greater than one precisely for \(\theta<-1\). At \(\theta=-1\) it equals one; the remaining six are the interior Lobatto clocks.

For the seven nonzero clocks the values \(rB_r\) are strictly positive: take the square of their degree-six cardinal against \(x\,dx\), using the degree-thirteen exact ordinary rule. In particular a negative clock has a negative ordinary weight, not a positive one. The literal ordinary weight is the integral of the full cardinal \(W_\theta(x)/W_\theta(0)\), giving
\[
                       B_0=\frac{8\theta-7}{56(7\theta-8)} .
\tag{2}
\]
The exact small-degree calculation uses \(\int_0^1 J_6=1/7,\ \int_0^1 J_7=-1/8,\ J_6(0)=7,\ J_7(0)=-8\), also checked in the replay. The literal nonzero weight excludes \(\theta=7/8\).

## 2. The actual weighted-class tap comparison

For a nonzero weighted clock \(r\), let \(Z_r\) be its actual weighted row and \(B_r\) its weight. For a weighted class \(\tau\) define \(\ell_\tau\) as the degree-seven cardinal of the full eight-node grid, and \(\widehat{A}_{r\tau}\) as the sum of the taps of row \(Z_r\) into the actual class at \(\tau\). We use no assertion that this weighted-class matrix is triangular.

Every actual \(F_8\) vector vanishes at the literal first raw, and its weighted values annihilate scalar tests through degree five. Thus its seven nonzero weighted values form a multiple of \(v_r=\mu_r/B_r\), where \(\mu_r\) is the reciprocal derivative of the monic seven-node hull. Every unweighted class indicator lies in the true \(K\subset F_7\), so its \(A\)-advance gives a tap-sum column proportional to \(v\) on those rows. Applying the true grade-eight scalar primitive law to each degree-seven \(\ell_\tau\), and separating those actual unweighted tap sums, gives
\[
                        \widehat A_{r\tau}=J\ell_\tau(r)+v_r\gamma_\tau,
        \qquad Jp(r)=\int_0^r p(x)\,dx .
\tag{3}
\]
This uses genuine original rows and later/earlier members of each pair as physically placed.

There is a simple form for the normalized differences. At a root \(r\) of \(W_\theta\), the same \(x\,dx\) kernel, integrated in its first variable, yields
\[
            I_r=\int_0^1\frac{xW_\theta(x)}{x-r}\,dx
              =\frac{\kappa}{J_6(r)}
\]
with a fixed nonzero \(\kappa>0\). Indeed the integrated kernel is \(1\), and at the root its numerator is \(J_6(r)W_\theta(x)\). The ordinary full-cardinal weight is \(B_r=I_r/[r W_\theta'(r)]\). Hence \(v_r\) is a common positive multiple of \(rJ_6(r)\); for the \(i\)-th sorted nonzero clock its sign is \(\operatorname{sgn}(r)(-1)^{7-i}\). No \(J_6(r)\) or \(v_r\) vanishes on these roles.

Define the following polynomial of the two variables, including at \(r=0\) by its polynomial extension:
\[
 F_\theta(r,\tau)\coloneqq
 \frac{1}{r}\int_0^r\frac{H_\theta(x)-H_\theta(\tau)}{x-\tau}\,dx .
\tag{4}
\]
The divided difference is a polynomial and its primitive has a factor \(r\); \(F_\theta\) has total degree at most seven in \((r,\tau)\) and coefficients affine in \(\theta\). For distinct nonzero weighted clocks \(r,s,\tau\), the normalized values \(J\ell_\tau(r)/v_r\) and \(J\ell_\tau(s)/v_s\) agree if and only if
\[
      D_\theta(r,s,\tau)
      \coloneqq F_\theta(r,\tau)J_6(s)-F_\theta(s,\tau)J_6(r)=0 .
\tag{5}
\]
All cleared factors are nonzero here, including the fixed cardinal derivative at \(\tau\).

If class \(\tau\) has not debuted by the second nonorigin weighted row, both actual weighted rows read zero taps into it by triangularity, irrespective of \(\tau\)'s numerical location. Thus (3) forces (5) for the two nonorigin weighted rows. The normalized equality need not be impossible.

## 3. A nonzero symmetric comparison polynomial

Divide (5) by \(r-s\) as a polynomial (only distinct roles will be evaluated). The quotient is symmetric in \(r,s\). Form \(\Pi(\theta)\) as its product over the 105 roles, an unordered pair of nonzero clocks and a distinct missing candidate third clock. This is symmetric in the seven roots. The elementary symmetric coefficients of the fixed-leading hull \(W_\theta\) are affine in \(\theta\), so \(\Pi\) is a polynomial in \(\theta\) over the rationals.

**Nonzero specialization.** At \(\theta=7/8\), \(W_\theta=(15/8)L_7\); the seven nonzero roots are the Gaussian nodes even though the formal full quadrature has \(B_0=0\) and is not an eight-weight tableau. The other weights there are exactly Gaussian by uniqueness. On this grid the full cardinal \(\ell_\tau\) is \(x/\tau\) times the Gaussian seven-node cardinal; their difference is \(L_7/[\tau L_7'(\tau)]\). The primitive \(J L_7\) has values in the fixed \(v\)-line: test its Gaussian weighted sum by degrees at most five (total degree at most thirteen), then integrate by interchanging the two scalar integrals and use orthogonality of \(L_7\) against degrees at most six. Thus using the full cardinal adds just a common multiple in the normalized comparison. The [fixed Gaussian comparison](../dirk14-width-twenty-low-fifteen-nineteen-max-escape-zero-pool-normalization/README.md#4-no-weighted-exterior-rows-a-fixed-causal-gauss-comparison) proves \(\Pi(7/8)\ne0\). Independently both modes below compute all 105 factors in (4)–(5) at the simple split place \(643\) and certify their nonzero product. The fixed-leading Gaussian hull is monic after a unit scaling at \(643\); its integral roots reduce distinctly at any prime above this split place. The fixed rational denominators in (4) and interpolation are units, and a vanishing characteristic-zero factor would give a vanishing reduced factor. This step does not rely on the degree bound.

Consequently outside the finite real zero set of \(\Pi\), all seven nonzero weighted classes physically debut by the second nonorigin weighted row. In particular at most two nonorigin exterior singletons can be ordinarily weighted there. This does not justify discarding parameters in the zero set.

## 4. An upper bound on the exceptional degree

As \(\lvert\theta\rvert\) grows, six roots stay bounded, separated, and approach the six distinct \(J_6\) roots by the interlacing branches. The remaining root grows linearly in \(\theta\) by the sum of the roots and fixed leading coefficient of \(W_\theta\). At every bounded root \(r\), \(J_6(r)=-J_7(r)/\theta=O(1/\theta)\). There are three kinds of factors in \(\Pi\).

- In the 60 roles with all three roots bounded, (4) is \(O(\theta)\); the divided comparison is \(O(1)\) because of the \(J_6\) factors and separation of the bounded pair.
- In the 15 roles with only \(\tau\) unbounded, for bounded \(r\) the integrand \(H_\theta(x)/(x-\tau)\) on its bounded interval is \(O(1)\). Thus \(F_\theta(r,\tau)=O(1)\), and the divided comparison is \(O(1/\theta)\).
- In the 30 roles with an unbounded comparison root, (4) at that root is \(O(\theta^7)\): its degree-seven leading coefficient is independent of \(\theta\), and lower coefficients are \(O(\theta)\) for bounded \(\tau\). At the bounded comparison root (4) is \(O(\theta)\), while \(J_6\) at the unbounded root is \(O(\theta^6)\). Dividing by the linear-size difference gives \(O(\theta^6)\).

Therefore the nonzero polynomial satisfies \(\deg\Pi\le 0\cdot60-15+6\cdot30=165\). No sign or fixed interval assumption is used in this upper bound.

## 5. A universal signed chronology fallback

Let \(S\) be the nonzero weighted classes that have physically debuted by the second nonorigin weighted row, with \(n=|S|\). Let \(r<s\) be the numerical clocks of the two ordinary weighted rows in question, in either physical order. Missing-class equalities make the functional
\[
                 \mathcal D[p]=Jp(r)/v_r-Jp(s)/v_s
\tag{6}
\]
zero on every degree-at-most-seven polynomial vanishing at zero and at the clocks \(S\): expand it in the full eight-node cardinals and keep only the missing classes. If \(n=7\) there is nothing to prove; otherwise put \(V=x\prod_{c\in S}(x-c)\) and test the whole \(V\mathcal P_{6-n}\).

Here is the sign count with no sign assumption. After division into intervals, (6) is integration with piecewise constant signed density:
* for \(0<r<s\), its coefficients are \(1/v_r-1/v_s\) on \((0,r)\) and \(-1/v_s\) on \((r,s)\);
* for \(r<0<s\), they are \(-1/v_r\) on \((r,0)\) and \(-1/v_s\) on \((0,s)\).

These exhaust the nonzero-role possibilities, since at most one node is negative. A possible node above one just enlarges the indicated intervals. At the split, \(V\) has a simple zero. If both density pieces are nonzero, multiplication by \(V\) therefore adds one sign change at the split precisely when their signs agree. If the first density piece is zero there is no split sign change. The other possible sign changes come only from the \(n-2\) additional clocks in the active intervals. Thus the nonzero integrable density for \(\mathcal D[Vw]\) has at most \(n-1\) sign changes.

A nonzero signed density with at most \(d\) sign changes cannot annihilate \(\mathcal P_d\): multiply by a polynomial with one simple root at each sign change, and choose its overall sign to make the integral strictly positive. Hence the density here has at least \(7-n\) sign changes, so \(n\ge4\). In particular \(n=4\) requires both additional clocks in the active intervals and two nonzero density pieces of the same sign. For two positive clocks with same sign \(v_r,v_s\), that requires \(|v_r|>|v_s|\); for a straddling pair the two \(v\)-signs must agree (the positive clock must have even sorted index). If the split sign cancels or an additional clock is outside the active support, use the smaller sign count instead. This is an unconditional fallback, including at exceptional parameter values.

## 6. Exact exceptional examples

Both finite modes bracket all seven roots at the displayed rational parameters with disjoint rational intervals, and compute the signs of (5) by interval arithmetic. With the roles given as sorted root indices \((r,s,\tau)\), they give:

| Interval in \(\theta\) | Role | Endpoint signs | Clock regime throughout |
| --- | --- | --- | --- |
| \((-4,-7/2)\) | \((4,6,3)\) | \(+,-\) | One clock greater than one |
| \((2,4)\) | \((4,6,3)\) | \(+,-\) | One negative clock |
| \((-1/2,-2/5)\) | \((5,7,1)\) | \(+,-\) | All seven nonzero clocks interior |

The roots remain simple and continuously sorted, and none of these intervals meets either excluded parameter \(7/8,8/7\). The positive rescaled weights and (2) ensure all eight ordinary weights are nonzero throughout each bracket. In the first and third brackets all eight ordinary weights are positive; in the second, the unique negative clock has a negative ordinary weight, the other seven ordinary weights are positive. Thus each bracket contains an actual admissible real *quadrature* parameter with vanishing comparison, even though no RK tableau is asserted there. A fixed comparison sign or universal nonzero assertion would therefore be incorrect.

The standard replay evaluates (4) by its divided-difference coefficient sums; direct mode uses interval synthetic division followed by primitive Horner evaluation. Both make the Gaussian modular comparison separately from the degree-bound argument. This is a structural restriction and exact finite verification, not an unrestricted stage lower bound.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
