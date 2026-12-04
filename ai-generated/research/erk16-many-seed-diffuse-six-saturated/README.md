# The saturated six-contrast diffuse case is impossible

**Theorem.** In the original real width-25 order-sixteen [diffuse many-label chart](../erk16-many-seed-diffuse-fifth-fit/README.md) with \(f_8=9\), zero first seed, \(L_6\) of rank seven, at least fifteen numerical quadratic-seed labels, and an extra row meeting at least two physical offseed clocks and reaching \(J\), suppose there are six distinct numerical true contrasts and \(m+h=18\). Here \(m\) counts original physical quadratic-seed rows and \(h\) the original nonorigin, nonterminal blind zero-seed \(yb\)-zero rows. Then the chart is impossible. The consequence after the earlier five-contrast exclusion is \(m=n=15,\ h=2\) in every diffuse survivor. Six contrasts with \(m+h=17\) are not excluded by this saturated theorem.

## 1. The original origin and the fixed beta weight

There are at least six actual physical nonunit live zero-seed sites in \(J\) and at least six true contrast sites among them. The disjoint count \(m+h+|J|+1\le25\) gives equality, \(|J|=6\); every such site is a true contrast, their six physical labels are distinct, and the seeds, blind sites, \(J\) and the literal terminal account for all the physical stages. The literal origin is either a seed or one of the six contrasts, since it is neither a blind site counted by \(h\) nor the terminal. In the seed-origin case \(Q_0(1)=0\), by evaluating an actual fifth pure lift of the base on the original origin. In the contrast-origin case the unique physical \(J\)-site at numerical \(y=1\) is the literal first stage, and \(Q_0(1)\ne0\).

Use the [actual normalized cubic and right stops](../erk16-many-seed-diffuse-five-cubic-contrasts/README.md). Let \(a\) be the reflected clock of the physically latest true contrast and \(b=sa\) the clock of the latest true contrast of a different label. Both are nonzero; \(s\ne0,1,3/4\). In either saturated origin case \(a,b\ne1\): for seed origin no true contrast at 1 can have \(Q_0\ne0\), and for contrast origin the only true contrast at 1 is first in physical order. The previous normalized cubic formula for the monic base is
\[
 Q_0(Y)=\frac{a^3}{105p}
     \left(3pJ_3(Y/a)-(5s-2)(7s-6)J_2(Y/a)\right),\qquad p=4s-3 ,
\]
using the two displayed weight-\(X\) polynomials in that proof. Its denominators are permitted because \(a,p\ne0\), and after expansion its coefficients have no parameter denominator other than \(p\).

Let \(Z_6\) be the actual monic numerical contrast hull. The paid ordinary moments with multiplier \(Z_6Y^j\), \(0\le j\le5\), give orthogonality of \(Z_6Q_0\) for weight \(Y\) to degrees through five. In both origin cases \(Y-1\mid Z_6Q_0\). Hence the degree-eight polynomial
\[
                    T(Y)=Z_6(Y)Q_0(Y)/(Y-1)
\]
is orthogonal to those degrees for the positive weight \(Y(1-Y)\). It is a nonzero linear combination of the monic beta Jacobi polynomials \(B_6,B_7,B_8\). In the seed-origin case \(T\) is divisible by the monic quartic
\[
 H_{\mathrm s}(Y)=(Y-a)(Y-sa)\operatorname{quo}_Y(Q_0,Y-1),
\]
and the actual equation \(Q_0(1)=0\) holds. The quotient operation here is always defined as polynomial division by a monic linear factor; the remainder is zero under the stated equation. In the contrast-origin case \(T\) is divisible by the monic quintic \(H_{\mathrm c}(Y)=(Y-a)(Y-sa)Q_0(Y)\), because the factor \(Y-1\) was paid by the nodal polynomial and \(a,b\ne1\). No assumption of coprimality between \(Q_0\) and other contrast roots occurs.

## 2. Exact right-only checks for the two original cases

For each divisor of degree \(d\), reduce \(B_6,B_7,B_8\) in \(Y\) and multiply its degree-\(n\) coefficient column by \(p^{n+1-d}\), sufficient to clear denominators after successive monic divisions. A possible \(T\) requires the resulting \(d\)-by-three matrix to have a kernel.

* **Seed origin.** The four maximal minors have exact common factor \(p^7\) up to nonzero scalar. After dividing this permitted factor, take the exact resultants in \(a\) of each minor with \(pQ_0(1)\). Their degrees in \(s\) are \(71,69,67,65\); their monic gcd is \((s-3/4)^5\).
* **Contrast origin.** The ten maximal minors have exact common factor \(p^5\) up to nonzero scalar. With indices \(0,\dots,9\) in lexicographic order of their three row indices, take the exact resultants in \(a\) of reduced minor pairs \((0,1),(0,2),(1,2),(7,8),(7,9),(8,9)\). Their degrees in \(s\) are \(344,334,326,260,248,236\); their monic gcd is \((s-3/4)^{16}\).

The replay checks the rational Jacobi moments, all exact divisions and both characteristic-zero gcds. All removed powers of \(p\) are nonzero at a prospective tableau, and the resultant condition is necessary even at degree-dropping specializations. Thus both alternatives contradict \(s\ne3/4\). Together with the independently paid five-contrast exclusion, every diffuse survivor has \(v=6\) or \(7\). A remaining \(v=6\) must have \(m+h\le17\), while \(v=7\) gives the same bound directly from the physical count. As \(m\ge n\ge15,\ h\ge2\), this forces \(m=n=15,\ h=2\). The non-saturated six-contrast origin alternatives are not covered by the claim.
