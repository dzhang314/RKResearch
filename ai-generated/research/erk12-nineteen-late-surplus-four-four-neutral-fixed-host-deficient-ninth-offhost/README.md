# Deficient ninth prefix: exclude the scalar-only alias and the offhost repeat

**Theorem.** Retain the positive fixed neutral four/four host chart of real width-19 ERK12, and the rank-deficient first positive Q-score a at original physical9 from the [ninth-prefix theorem](../erk12-nineteen-late-surplus-four-four-neutral-fixed-host-ninth-prefix/README.md). Use \(s=c_3,\ x=c_6,\ \tau=2s,\ t=s/a,\ u=x/a\). In its nonzero grade-four prefix alias \(\lambda M-\mu R\), necessarily
\[
                              \mu\ne0,\qquad \tau=\kappa .
\]
Thus the entire deficient ninth prefix with \(\tau\ne\kappa\) is impossible, and only the host-repeat cubic case remains. No unrestricted stage-count change is claimed.

## 1. Exclude the scalar-only alias

If \(\mu=0\), the scalar hull \(M(X)=X(X-s)(X-2s)(X-x)\) vanishes on every nondirty predecessor of a. (The only correction at physical2 is harmless.) Its two genuine grade-four and grade-five marked moments at a must be zero. After scaling \(X=aY\), their numerators with common denominator 60 are
\[
\begin{aligned}
 12-45t+40t^2 +u(-15+60t-60t^2)&=0,\\
 10-36t+30t^2 +u(-12+45t-40t^2)&=0 .
\end{aligned}
\]
Eliminating u by their determinant gives
\[
                 \Gamma(t)=200t^4-360t^3+225t^2-60t+6=0 .
\]
By the fixed-host structure theorem at least one physical host raw precedes a. Therefore its positive fixed clock \(\kappa\) lies in \(\{s,2s,x\}\): the origin is not the host. If \(s=\kappa\) or \(2s=\kappa\), the fixed ratio t is respectively \(\kappa/a\) or \(\kappa/(2a)\). Neither is a zero of \(\Gamma\), by the complete fixed guard in §4. If \(x=\kappa\), then \(u=\kappa/a\), and t is a common root of \(\Gamma\) with the first displayed moment numerator at that fixed u. Its gcd is one for all ordered fixed pairs by §4. This excludes the entire \(\mu=0\) alternative without imposing a nonzero denominator on either moment.

## 2. A genuine grade-five alias gate in the offhost repeat case

Now suppose \(\mu\ne0\) and \(\tau\ne\kappa\). By the preceding theorem the actual nondirty w-read on the first eight physical rows is a cubic scalar polynomial in its numerical clock away from the repeated \(\tau\), and this cubic vanishes at zero. Scale \(Y=X/a\) and the cubic head P and w together by \(a^{-3}\), so that \(p(Y)=P(aY)/a^3\) is monic of degree three and the corresponding cubic numerical model for w is denoted h. Here h is a scalar polynomial, not the global adjoint row of the earlier proofs. The original grade-four input
\[
             (C-\tau I)(w-H(c))+\text{a multiple of }d
\]
(where \(H(X)=a^3h(X/a)\)) vanishes on the whole first-eight prefix, with scalar model \(-(X-\tau)H(X)\). Its C mark is grade five and remains zero. Honesty of the ninth row therefore gives
\[
                \int_0^1 (Y-2t)h(Y)\,dY
               =\int_0^1 Y(Y-2t)h(Y)\,dY=0,\qquad h(0)=0 .
\]

These moment conditions on a cubic are explicit. Their \(2\times3\) matrix on \(Y,Y^2,Y^3\), multiplied by 60, has rows
\[
 (20-60t,\ 15-40t,\ 12-30t),\qquad
 (15-40t,\ 12-30t,\ 10-24t).
\]
Its cross product gives the polynomial
\[
 H_t(Y)=Y\big[(6-40t+60t^2)+(-20+150t-240t^2)Y
                                  +(15-120t+200t^2)Y^2\big].
\]
The cross product never vanishes simultaneously: if its coefficient of Y is zero, \(q(t)=30t^2-20t+3=0\); if also its cubic coefficient vanishes, the identity
\(3(15-120t+200t^2)-20q(t)=40t-15\)
requires \(t=3/8\), not a zero of q. Thus the moment rank is two and
\[
                              h(Y)=\alpha H_t(Y)
\]
for a nonzero \(\alpha\) (the original \(w_3\ne0\)). No numerical rank choice is assumed.

Because \(\tau\ne\kappa\), the repeated \(\tau\) is the single offhost accessory. It has its unique active model and its unique silent raw at 4,5. Both early host raws cannot precede a in the cubic-model case: their equal host clock, different w-values and \(\kappa\ne\tau\) would contradict the single-valued cubic model on that prefix. At least one host raw precedes a, hence exactly one. Counting the eight predecessors as in the fixed-host structure theorem, there are four offhost active models before a, including the one at \(\tau\). The other three distinct clocks have actual \(w=P(c)\), so in normalized coordinates they are the three distinct roots of \(p-h\). This cubic has nonzero constant p(0); its degree must be exactly three because it has these three roots. The pre-a model hull is therefore, up to a nonzero scalar,
\[
                             M_4(Y)=(Y-2t)(p(Y)-h(Y)).
\]
No double label or host raw is treated as an offhost model.

Advance the **actual grade-four prefix-zero input** above by A. This produces a true grade-five profile, still zero on the entire first-eight prefix by strictness. Its scalar model is a nonzero common scaling of \(-J[(Y-2t)h]\). At the four active model raws all true d and accessory u reads are zero (including the unique active raw at \(\tau\)); the true pure room in grade five is \(\langle d,u,w,Cw,C^2w\rangle\). Therefore there is a quadratic K such that on the four numerical model labels
\[
                     J[(Y-2t)h](Y)=p(Y)K(Y).
\]
Equivalently, for some linear-or-constant L the actual scalar polynomial identity is
\[
                 J[(Y-2t)h]=pK+(Y-2t)(p-h)L .                \tag{1}
\]
Here the degree at most five permits precisely that quotient degree; this is interpolation on four known distinct actual model labels, not an extra grade-six forward moment.

Reduce (1) modulo the monic cubic p. Since \((Y-2t)(p-h)\equiv-(Y-2t)h\bmod p\), and the nonzero common scale \(\alpha\) may be cancelled, this gives the exact necessary polynomial condition
\[
 \begin{split}
 S_t&=(Y-2t)H_t(Y),\\
 G(t)&=\det\bigl(\operatorname{rem}_p S_t,\
                  \operatorname{rem}_p (YS_t),\
                  \operatorname{rem}_p (JS_t)\bigr)=0 .
 \end{split}                                                   \tag{2}
\]
Each remainder is represented by its three coefficient entries in order \(1,Y,Y^2\). Formula (2) is independent of the unknown \(\alpha\) and all host w-amplitudes, and uses no division by a putative model value or an uncontrolled leading coefficient. The a priori degree of G in t is at most nine.

## 3. All three true initial-clock cases contradict the alias gate

Because the offhost accessory is \(\tau\), original stages 3 and 6 are either active offhost models or an early host raw. Their clocks are distinct, and at most one can be the host. The three possibilities are exhaustive:

* If \(s=\kappa\), then \(t=\kappa/a\), forbidden by the direct G evaluation §4.
* If \(x=\kappa\), then \(u=\kappa/a\). The exact earlier moment equation (1) of the ninth-prefix theorem gives
\[
 (\kappa/a)\,D(t)-tq(t)=0,\quad
 D=200t^4-240t^3+120t^2-30t+3 .
\]
This is a true nonzero degree-four polynomial, leading coefficient \(200\kappa/a\).
* If both are active offhost models, the genuine first-six ratio gives
\[
 E(t)=D(t)^3p(tq(t)/D(t))
                     -p(t)q(t)^2(2D(t)-q(t))=0 .
\]
As before this is a polynomial of degree exactly twelve with leading coefficient \(200^3p(0)\ne0\); its denominators were cleared only after \(D(t)\ne0\) was proved.

The last two polynomials each have gcd one with the necessary polynomial G, by the complete residue certificate below. Neither any numerical candidate s nor x nor any arbitrary tableau coefficient need be assumed integral in advance.

## 4. Complete fixed exact residue check

At prime 113 the five proper fixed roots of \(D_5\) reduce simply to \(7,21,57,93,107\). The leading coefficient 132 and all integral denominators used here are units. For every ordered distinct proper fixed pair a,\(\kappa\) (20 choices), the remaining three proper nodes form P, and the monic normalized p has these three distinct roots divided by a. All fixed coefficients are integral at every place above 113.

The standard-library checker performs all following tests:
* \(\Gamma(\kappa/a)\) and \(\Gamma(\kappa/(2a))\) nonzero in all twenty cases, respective products \(18,59\bmod113\).
* G evaluated at \(\kappa/a\) nonzero in all twenty cases, product \(101\bmod113\).
* \(\Gamma\) and its companion scalar-only moment numerator at \(u=\kappa/a\) have monic gcd one in every case.
* The exact G polynomials, constructed by the three coefficient remainders and determinant (2), all have degree nine (leader product 90). The degree-twelve E and degree-four companion polynomial have leader products 4 and 7 respectively (units).
* Both latter polynomials have monic gcd one with G in all twenty cases.

For the scalar-only case any vanishing t is algebraic and integral at a place above 113 because \(\Gamma\) has unit leader 200; direct evaluated fixed t is likewise integral. For the two nonfixed t cases of §3, the necessary degree-four or degree-twelve polynomial has its actual characteristic-zero leading coefficient a unit (200 times the fixed nonzero normalized host, or \(200^3p(0)\)). Thus actual t would be algebraic and integral at an extension of that fixed place, and its reduction a common root of the tested polynomials. The exact gcd-one identities prohibit this in any residue extension. Every degree cap was proved before reduction; no coefficient of an arbitrary tableau was assumed integral, and all possible fixed root embeddings are covered by the ordered complete census.

This closes both the scalar-only rank-deficient ninth prefix and the entire rank-deficient ninth prefix with offhost repeat. The remaining deficient case is exactly \(\tau=\kappa,\ \mu\ne0\). The full-rank ninth and later first-score cases remain separate. No native Lean or unrestricted stage floor claim is made.
