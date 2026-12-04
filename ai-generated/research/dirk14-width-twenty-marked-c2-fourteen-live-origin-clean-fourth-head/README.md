# A sole clean origin requires a live fourth proper dirty head

**Scope.** In the real marked width-20 order-14 \(C(2)\) chart \(c_s=1,\ b_s\ne0,\ e_6=13,\ e_7=15,\ e_{11}=19\), suppose there are fourteen singleton dirty labels, four literal ghost axes \(K\), and exactly one nonterminal weighted clean row, the literal origin. Then the fourth proper dirty row has nonzero sixth head. A later extra dirty row with numerical clock zero is allowed by this statement. It does not exclude the full clean-origin chart.

The [fifth-rank dispatch](../dirk14-width-twenty-marked-c2-live-fifth-rank-dispatch/README.md) gives \(F_5\subset K\) of rank three and the true pure bands \(F_6=K+\mathbf w\mathcal P_1(\mathbf c)\), \(F_7=K+\mathbf w\mathcal P_2(\mathbf c)\). The actual clean-origin card has scalar part proportional to \(D=L_7'/56\), so on every dirty row \(w_i R(c_i)=D(c_i)\) with nonzero affine \(R\). The last column in the normalized representative is zero.

## 1. A fourth zero head would be at a fixed proper root of \(D\)

In this singleton chart \(R\) and \(D\) are coprime. Otherwise the polynomial \(D/R\) would agree with \(\mathbf w\) on all dirty clocks except possibly one. The genuine \(\mathbf q\)-pairing forces agreement there also if the singleton is present. The pure input \(C\mathbf w\in F_6\), with its literal \(K\) coordinates adjusted, would have scalar values \(xD(x)/R(x)\) on all nonterminal rows, including zero at the true clean origin. The positive \((1-x)\)-weighted square test of degree \(6+1+6=13\) contradicts its genuine purity. Thus \(R\) has no zero at any dirty clock, and at a dirty numerical origin the head is nonzero.

Using the genuine grade-six refund on \(xV_3\mathcal P_2\), with \(V_3\) the hull of the first three distinct proper dirty clocks, gives three independent proper primitive values by four distinct double roots in degree at most seven. Thus the first three proper dirty heads are nonzero. It also rules out any additional dirty numerical origin before the fourth proper row: through that extra origin, as well as through the first three proper rows, the same inputs and \(A\)-images vanish. A zero primitive at that dirty origin would reduce the true quadratic band to dimension two, contradicting rank three.

Suppose now the fourth proper dirty head is zero. Then its clock \(r\) is one of the six proper fixed roots of \(D\). At that row \(F_7\) vanishes, so there are no ghost taps, the scalar primitive is exact through degree six, and \(A\mathbf w,A(C\mathbf w)\) both vanish. Its preceding proper inputs are precisely the first three dirty donors and the literal clean origin. Let \(\eta\) be its own diagonal divided by \(r\). The same three-donor quadrature argument as in the [early proper-clean calculation](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-silent-early-clean-exclusion/README.md#2-an-exact-cubic-for-both-chronologies) gives the monic normalized donor hull \(U\) as the monic form of
\[
                   5(84\eta-7)t^3+5(12-156\eta)t^2+5(84\eta-6)t+4-60\eta .
\]
Again \(\eta=1/12\) is excluded by that moment system and \(\eta=1/15\) by \(U(0)\ne0\).

Let \(N(t)\) be the degree-two barycentric numerator of the donor masses after multiplying by their normalized clocks. Writing \(U=t^3+u_2t^2+u_1t+u_0\) and \(\mu_j=1/(j+2)-\eta\), its coefficients are \(\mu_0,\,\mu_1+u_2\mu_0,\,\mu_2+u_2\mu_1+u_1\mu_0\) in decreasing order, by the first three expansion coefficients of \(N/U\). The two real \(A\mathbf w,A(C\mathbf w)\) reads at this zero head give that \(N(t_i)w_i/t_i\) is a common nonzero constant at the three donors. Nonzero follows from the own-row scalar exactness in degrees one and two, which cannot hold on just the origin and the receiving row. Hence after common head scaling the actual denominator in the normalized variable is
\[
                       R_*(t)=\operatorname{rem}_U\big(N(t)D(rt)/t\big),
\]
where \(t\) is invertible modulo \(U\). This remainder must be affine. The coefficient of \(t^2\), reduced modulo \(D(r)\), has numerator
\[
\begin{aligned}
  &\eta(-51480r^5+142560r^4-148500r^3+72000r^2-16200r+1328)\\
  &\qquad+3432r^5-9504r^4+9900r^3-4800r^2+1080r-89 ,
\end{aligned}
\]
and denominator \(112(15\eta-1)\). Its linear and constant coefficients are units at every split root over 1237 and 1361. Thus the zero-head fourth would have a fixed nonzero scaled diagonal \(\eta\) at each \(r\), with the stated guards.

## 2. Its next proper dirty row gives incompatible primitives

The genuine one-cut grade-five primitive and quadratic commutator laws apply as in the [rank-three chronology transfer](../dirk14-width-twenty-marked-c2-live-rank-three-chronology-transfer/README.md). On the two-dimensional family \(xV_3\mathcal P_1\), first-three zeros kill the quadratic commutator on all dirty coordinates. The nonzero fourth diagonal forces its input to be zero at \(r\) on the cut. Therefore \(p=x(x-r)V_3\) passes.

This input first becomes nonzero at the fifth proper dirty, which is at a different clock by singletonhood. It forces that fifth diagonal zero by the same commutator. Any additional dirty numeric zero interposed between the fourth and fifth has zero input to \(p,xp\), so their principal \(A\)-images vanish there too. Consequently through the fifth proper row the first primitive is affine times the head and the second quadratic times the head.

In the scaled variable put
\begin{equation}
 H_j(t)\coloneqq\int_0^t u^{j+1}(u-1)U(u)\,du,\qquad
 L_j(t)\coloneqq\operatorname{rem}_{U}\big(N H_j/t\big),\quad j=0,1.
\end{equation}
The first three proper donor values determine those affine and quadratic multipliers; the formula above follows from \(w_i=t_i/N(t_i)\) after the same scaling. Thus the fifth normalized clock must satisfy both equations
\[
         \frac{R_* H_0-D(rt)L_0}{(t-1)U}=0,\qquad
         \frac{R_* H_1-D(rt)L_1}{(t-1)U}=0 .
\]
These divisions are exact: the multiplicative head identities give zero at the three donor clocks, and both scalar primitives and \(D(rt)\) vanish at \(t=1\) by the actual Uvarov moments and \(D(r)=0\). The fifth clock cannot be one of those four roots. The two quotients have degrees at most three and four; no division by the fifth head is used.

At each of the six roots of \(D\) at both 1237 and 1361, the specialized \(\eta\) is nonzero, the cubic leading coefficient and constant are units, and these quotient degrees are respectively three and four. Their resultant has nonzero reduction at all twelve fixed places. Thus it cannot vanish in characteristic zero: \(r\) is integral at a place above the prime, the displayed coefficient formula for \(\eta\) has unit denominator there, and every subsidiary denominator is checked. This excludes the proposed moving fifth root and hence the dead fourth head.

## Replay

The two modes check the exact linear determination of \(\eta\) and the final fixed-place quotient coprimality using independent determinant paths. This is a scoped mathematical exclusion, not a standalone Lean theorem or a width-20 impossibility.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
