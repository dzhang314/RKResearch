# The six genuine donor quadratures have exterior rank at most three

**Theorem.** In the real nineteen-stage neutral aligned full-spread late-surplus chart with a head-one single adjoint escape and the second adjoint on one numerical abscissa, take the extracted ordinary quadratures at *all six nonzero fixed abscissae* (the five interior Lobatto nodes and 1). Pool each row's actual weights by numerical recipient abscissa. On the **nonfixed** recipient abscissae the resulting six rows have rank at most three. On all recipients any subset of \(r\) rows has rank \(r\), so in their collective support at least \(r-3\) distinct recipient abscissae are fixed whenever \(r\ge4\).

Moreover, **any four different donors have at least six distinct recipients in their union**; any three have at least five. If five different donors use a union of just six recipient abscissae, at least three of those abscissae are fixed. These bounds allow signed stage coefficients, apply even when every donor has more than four recipients, and concern pooled transfer, not the individual nonzero entries of \(A\).

## Rank from partial order conditions, without classifying any clocks

Let \(M\) be the number of distinct numerical abscissae and \(T_{t,x}\) the pooled, normalized scalar transfer from the true localized donor at \(t\) to the numerical recipient \(x\). Normalize its nonzero fixed mass so \(\sum_x T_{t,x}P(x)=\int_0^tP(v)\,dv\) for \(\deg P\le5\). The [localized submethod theorem](../erk12-late-surplus-one-adjoint-neutral-order-six-prefix/README.md#recover-an-actual-explicit-method-from-a-clock-fibre) holds at every nonzero fixed clock, including 1, and annihilates every genuine defect of grade at most five. For varying stage features this does not imply a scalar numerical moment; we apply it only after proving constancy on fibres.

For \(2\le j\le5\), map the space \(F_j\) of genuine zero-model stage features to the direct sum, over physical numerical fibres, of the restricted sixth-grade feature spaces modulo the constants on that fibre. The sum of the restricted dimensions is \(19-\dim K=15\), by the [local rank census](../erk12-nineteen-full-spread-neutral-head-census/README.md); the pooled scalar kernel is not being confused with \(K\). Hence the space of defects in \(F_j\) that are constant on every fibre has dimension at least \(\dim F_j-(15-M)\). These actual vectors vanish at every one of the seven fixed abscissae, since a localized fixed evaluation of nonzero mass annihilates them. They inject into the \(M-7\) dimensional space on the exterior abscissae.

For each of those vectors \(w\), all the extracted donor rows annihilate \(C^k w\) for \(0\le k\le5-j\). Precisely because these vectors are fibrewise constant, this is an annihilation by scalar rows \((x^k T_{t,x})_{x\ {m nonfixed}}\), not just by unpooled stage rows. The rank of this entire stack of marked exterior rows is therefore at most
\[
                (M-7)-[\dim F_j-(15-M)]=8-\dim F_j.
\]
If the displayed kernel lower bound is negative the same upper bound still holds from the ambient dimension. With the [true forward ranks](../erk12-nineteen-late-surplus-forward-heads/README.md#1-the-actual-spaces-needed-for-the-transfer) \(\dim F_2,F_3,F_4,F_5=1,2,3,5\), these bounds are seven, six, five and **three**, respectively. The unmarked total rank of any \(r\le6\) donor rows is \(r\): the moments on \(1,x,\ldots,x^{r-1}\) form an invertible Vandermonde times invertible diagonal factors because the donor nodes are nonzero and distinct.

## A small collective support would give an impossible integral polynomial

Let \(S\) be the union of actual numerical supports for selected donors. For three or more selected donors, \(|S|\le4\) is impossible even without the rank result. Its nodal polynomial \(P=\prod_{a\in S}(x-a)\) would be orthogonal to \(1,x\) on every interval between consecutive endpoints of the selected donors, starting at zero, since \(P,xP\) have degree at most five. On each such open interval this forces at least two distinct sign changes of \(P\): with fewer, multiplying by at most one linear factor makes a nonzero function of constant sign. Six interior zeros in disjoint intervals are impossible for degree at most four.

Now take four donor endpoints \(t_1,\ldots,t_4\) and suppose \(|S|=5\). Put \(K(x)=x\prod_{i=1}^4(x-t_i)\). All four integrals of the monic quintic \(P\) vanish, so
\[
                  \int_0^xP(v)\,dv=K(x)(x-y)/6
\]
for one real \(y\). At a fixed node \(a\in S\) this forces \(y=a+K(a)/K'(a)\). At the common good place all seven \(K'(a)\)'s are nonzero, and the seven indicated values are pairwise distinct for each of the fifteen choices of four donors. No choice can have two fixed recipients. By the total and exterior rank bounds, precisely one recipient, call it \(a\), is fixed.

On the four remaining, nonfixed recipients the four donor rows have rank at most three. There is a nonzero vector of scalar values on those four sites annihilated by all four rows. Give it value zero at \(a\), and interpolate all five values with a polynomial \(Q\) of degree at most four. Then \(\int_0^{t_i}Q=0\) for every \(i\), so its nonzero primitive is a nonzero scalar multiple of \(K\). But \(Q(a)=0\) while \(K'(a)\ne0\). This contradiction proves the four-donor union bound.

Finally if five donors use just six recipients, at least two recipients are fixed by the total/exterior rank comparison. If there were precisely two, use a nonzero annihilated vector on the four outside columns and zero on both fixed recipients, now interpolated by \(Q\) of degree at most five. Its primitive is a nonzero multiple of \(x\prod_{i=1}^5(x-t_i)\). At least one of those two fixed recipients is among these six simple roots (only seven fixed labels exist), so the derivative cannot vanish there. This gives the stronger three-fixed-node requirement.

The exact replay checks the 105 derivative values and 315 pair separations at the same split place above \(10{,}000{,}019\); a zero in the characteristic-zero fixed field would reduce to zero. No free tableau coefficient is reduced. The rank and interpolation proofs are written arguments.
