# The sharp odd-order trade-off between coefficient cap and first relative sensitivity

**Theorem.** Fix an odd order \(p=2m+1\ge7\), and put \(q=m-1=(p-3)/2\). For an ordinary \(p\)-stage explicit RK tableau, define
\[
 M\coloneqq\max(1,\max_{i>j}|a_{ij}|,\max_i|b_i|),\qquad
 \delta\coloneqq\max_{|t|\le p}|t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1|.
 \tag{1}
\]
Let \(H_1\) be the first relative tableau-coefficient sensitivity of the scalar stability polynomial, as defined in the [relative derivative theorem](../erk-near-order-relative-derivative-conditioning). In particular \(|b_i a_{ij}|\le H_1\), \(|b_i|\le H_1\) and \(H_1\le W\), where \(W\) is the absolute output path sum.

There is a constant \(K_p>0\) such that every real such tableau obeys
\[
 \boxed{\max(M\delta^{(p-3)/2},\,H_1\delta^{p-4})\ge K_p.}
 \tag{2}
\]
The same inequality with a positive rational smaller constant holds over every ordered field by real-closed-field transfer. This statement uses the **full** residual, not just the spine residual. Some necessary odd-order rank tests are not spines.

The individual sharp scales are \(M\) of exponent \((p-4)/2\) and, for \(7\le p\le19\), \(H_1\) of exponent \(p-5\), where exponent \(\mu\) means growth \(O(\delta^{-\mu})\) as residual tends to zero. Equation (2) says these two individual optima cannot be attained together at odd order. In fact the two sharp minimal exponent pairs in the studied range are exactly
\[
 \boxed{((p-4)/2,p-4),\qquad ((p-3)/2,p-5).}
 \tag{3}
\]
Thus improving one objective all the way costs an additional half exponent in \(M\) or a full exponent in \(H_1\). Even orders and order five do not have this obstruction.

## 1. Reduce to two-special clock geometry

Assume otherwise a real sequence with \(M\delta^q\to0\) and \(H_1\delta^{p-4}\to0\). Then \(\delta\to0\) since both measures are at least one. The previously proved exact ring stage bound excludes \(\delta=0\) for these ordinary tableaux. The spine residual is at most \(\delta\), so the normalized chronology and short-path support arguments of the [absolute-output-path theorem](../erk-near-order-absolute-output-path) apply with this \(\delta\) as an upper error bound.

Take an extended-real limit subsequence of the clocks \(c_i=(A\mathbf1)_i\). The possible chronological limit types are the same as in Section 1 of the [order-seven first-derivative theorem](../erk-near-order-first-derivative-sharp-order7). All-zero, monotone endpoint and boundary special-clock geometries are excluded because their short path with weight \(\Omega(\delta^{-(p-4)})\) has magnitude \(O(H_1)\). Section 2 of that same proof also excludes every single-middle bulk chart at **any** order, under exactly \(H_1\delta^{p-4}\to0\): its one-edge polynomial mask has a strictly negative normalized quadratic ideal moment but all its actual terms vanish. The arguments are independent of the coefficient measure \(M\).

Thus the only possible remaining geometry is
\[
                  0^h\,a\,d\,1^N,\qquad h,N\ge2,\quad h+N=p-2=2m-1 ,
 \tag{4}
\]
with extended-real \(a\ne0,d\ne1\). Every outer head and tail clock is regular, meaning it differs from its limiting zero or one by \(O(\delta)\). At this point the exceptional \(a,d\) may themselves tend to 0 or 1 only in the indicated allowed ways; they need not be regular, bounded or distinct.

The [separated-prefix Newton lemma](../erk-near-order-eight-sharp-half) (Section 1, equation (4) there) is independent of any relation between \(M\) and \(\delta\). Applied to the \(h\) leading zero clocks and their next nonzero clock, it gives \(M\delta^{h-1}\gtrsim1\) whenever \(h\ge3\), since all those head clocks are regular. If \(h\ge m=q+1\ge3\), this contradicts \(M\delta^q\to0\). Hence
\[
                              h\le m-1,\qquad N\ge m .
 \tag{5}
\]

## 2. Classify the remaining clocks using only \(M\delta^q\to0\)

The endpoint-only geometry of (4) is \(0^h1\,0\,1^N\). Isolate any regular tail stage using the polynomial product of all other actual clock factors, of degree \(p-1\). Its ideal limit is a nonzero signed beta integral (all factors tend to 0 or 1). But its sole actual term is bounded by \(O(M\delta^{N-1})\), since at least the other \(N-1\) regular tail clocks provide \(O(\delta)\) factors and all other factors are bounded. This tends to zero by (5), a contradiction. In particular no regularity assumption on the swapped endpoint clocks is needed.

For one or two nonendpoint clocks the excessive-regular-count lemma of the same separated-prefix packet applies using only \(M\delta^q\to0\): if there are \(e\) nonendpoints and \(N\ge q+e+1\) regular tail clocks, multiply their endpoint power \((t-1)^q\) by every actual clock factor outside the cluster. Its degree leaves at least \(e\) more degrees. Its actual moment and its moment against any polynomial of degree at most \(e\) vanish in the limit, while multiplying the normalized limiting nonendpoint polynomial by itself gives a nonzero signed square integral against an endpoint-power density. This excludes \(N\ge m+e\), including infinite exceptional limits.

Together with (5), the remaining cases are precisely:
- \(e=1\): \(h=m-1,\ N=m\). Either \(0^h a0\,1^N\), or \(0^h1d\,1^N\). The full isolated root mask at a regular tail stage must have zero limiting integral since \(N-1=q\), giving respectively \(a=(h+2)/p\) and \(d=(h+1)/p\), by the beta means of the other endpoint factors. In particular these limits are finite.
- \(e=2\): \((h,N)=(m-2,m+1)\) or \((m-1,m)\), discarding the first case at \(p=7\) if it is a boundary geometry (\(h=1\)). Both nonendpoints may be unbounded at this stage.

These are precisely the same four cases, and the same one-nonendpoint critical values, as in the previously proved odd sharp coefficient-cap argument. We will reuse those exclusions after changing a single estimate.

## 3. Effective edge control replaces the product of two coefficient caps

The previous odd two-nonendpoint and swapped-one-nonendpoint exclusion proofs use the effective prefix row
\[
 \boldsymbol\beta_r^T\coloneqq p!\,\mathbf b^T A^{p-r},\qquad r=h+3,
\]
supported through the first tail stage \(r\) with \(w=c_r\). They compare it with
\[
 \boldsymbol\beta'_r{}^T\coloneqq
 \frac{p!}{(N-1)!}\,\mathbf b^T\!\prod_{j=r+1}^p(c_jI-C),
 \qquad C=\operatorname{diag}(A\mathbf1).
 \tag{6}
\]
All these suffix clocks are regular ones. The two rows paired with \(A^{r-1}\mathbf1\) have only the final prefix coordinate nonzero, and both targets tend to one. Thus \((\beta'_r)_r/(\beta_r)_r\to1\), with nonzero factors eventually, exactly as in the prior effective-row proof. Crucially, instead of bounding the row entry and edge separately by coefficient caps, we now obtain
\[
\begin{aligned}
 |(\beta_r)_r a_{r,h}|&\le C_p |b_r a_{r,h}|
                     \prod_{j=r+1}^p|c_j-w|\\
 &\le C'_p H_1\delta^{N-1}.
\end{aligned}
\tag{7}
\]
No same-cluster difference is divided by. With \(F(t)=\prod_{j<h}(t-c_j)\) and \(v=c_h\), regularity gives
\[
                 |L_v|\coloneqq|(\beta_r)_r a_{r,h}F(v)|
                       =O(H_1\delta^{p-4})\longrightarrow0.
 \tag{8}
\]

This is exactly the only estimate in the [odd two-nonendpoint exclusion](../erk-near-order-odd-contiguous-two-nonendpoints) that required \(M^2\delta^{p-4}\to0\) rather than \(M\delta^q\to0\):
- Its Section 1 derives the same shifted mixed identity, with \(L_v\to0\) now supplied by (8). All subsequent normalized ordinary and effective moments use only the tail estimates \(M\delta^{N-1}\to0\); those hold since \(N-1\ge q\). They give its finite-clock compatibility equation exactly as before.
- Its Section 2 eliminates the smaller head by two beta moments and its incompatible resultant, using only \(M\delta^q\to0\).
- Its Section 3 eliminates the other two-nonendpoint case by its critical moment resultant or the tall-vector augmented tail Hankel rank contradiction. Its ordinary and tail moment estimates use only \(M\delta^q\to0\), with no further \(M^2\) bound.

For the [swapped one-nonendpoint exclusions](../erk-near-order-odd-swapped-one-nonendpoint), Section 1 likewise uses \(M^2\delta^{p-4}\to0\) only to obtain \(L_v\to0\) in the undivided slow-zero mixed identity. Substitute (8); the contradiction with its nonzero exact-flow integrated target is unchanged. Section 2 uses only \(M\delta^h=M\delta^q\to0\) throughout its rescaled signed tail Gram argument, and requires no change. Their algebraic formulas and grade budgets hold also at \(h=2,p=7\): the root masks, tall-vector square and mixed moments have the same allowed grades, and all their nonzero beta constants remain nonzero. The separate boundary case \(h=1\) has already been excluded in Section 1 here.

Thus every two-special geometry has been excluded under the two assumed vanishing products. This proves (2) by contradiction: if the infimum of the left-hand side were zero, a sequence satisfying the two limits would exist. The proof applies to every odd \(p\ge7\), not just the studied finite order range.

All quantities in (2) are maxima of absolute values of finitely many polynomials in the tableau coefficients, and the exponents in (2) are integers. Choose a positive rational constant below the real lower bound, transfer its universal semialgebraic inequality to real closed fields, then restrict to ordered subfields of their real closures. No non-Archimedean limit argument is needed.

## 4. Sharp joint cap envelope in the studied range

For \(R,B\ge1\) let \(E_p(R,B)\) be the infimum of (1) over \(p\)-stage ordinary explicit tableaux with \(M\le R,H_1\le B\). We claim, as both caps tend to infinity with arbitrary relative scaling, for odd \(p=7,9,\ldots,19\),
\[
\boxed{
 E_p(R,B)=\Theta_p\!\left(
 \min\left\{
       \max(R^{-2/(p-4)},B^{-1/(p-4)}),\
       \max(R^{-2/(p-3)},B^{-1/(p-5)})
     \right\}\right).
}
 \tag{9}
\]
All implied constants depend only on \(p\), uniformly in the two caps.

For the lower bound, the independently established sharp individual coefficient-cap inequality and first-derivative inequality give
\(\delta\gtrsim R^{-2/(p-4)},B^{-1/(p-5)}\).
Equation (2) also implies
\(\delta\gtrsim\min(R^{-2/(p-3)},B^{-1/(p-4)})\)
because one of its two terms is at least \(K_p\). Taking the maximum of these three lower quantities yields the right-hand side of (9) by the elementary identity
\[
 \max(x,y,\min(X,Y))=\min(\max(x,Y),\max(X,y))
 \quad(x\le X,\ y\le Y).
\]
Here \(x=R^{-2/(p-4)}\), \(X=R^{-2/(p-3)}\), \(y=B^{-1/(p-5)}\), \(Y=B^{-1/(p-4)}\).

For the upper bound there are two different constructions:
1. The [balanced Hermite odd family](../erk-near-order-balanced-hermite-confluent/extensions) has full residual \(\Theta(t^2)\), coefficient growth \(O(t^{-(p-4)})\) and \(W=O(t^{-2(p-4)})\) by the absolute-output-path construction proof. Hence \(H_1\le W=O(t^{-2(p-4)})\). Choose a positive rational \(t\) within a fixed factor of the larger required lower parameter scale for the two caps, giving residual \(O(\max(R^{-2/(p-4)},B^{-1/(p-4)}))\).
2. The [two-singleton cancellation construction](../erk-near-order-first-derivative-sharp) with head length \(m\), tail length \(m-1\), and uniform rational parameter \(t\), has full residual \(\Theta(t)\), coefficient growth \(O(t^{-(m-1)})\) and first sensitivity \(O(t^{-(p-5)})\). Choosing \(t\) analogously gives residual \(O(\max(R^{-2/(p-3)},B^{-1/(p-5)}))\).

These constructions are rational and each is feasible for both caps for sufficiently large \(R,B\) by that parameter selection; no restriction on the ratio of the caps is needed. Taking the smaller upper bound proves (9). Equivalently the two minimal simultaneous growth exponent pairs are exactly (3): the individual bounds and (2) exclude all strictly smaller pairs, and both pairs are attained by these families. No claim about leading constants is made.

For even \(p=6,8,\ldots,20\) no trade-off in exponents is needed. The uniform-split two-singleton cancellation construction has equal endpoint lengths, so it attains both individual optimal scales. The same individual lower bounds give
\[
                    E_p(R,B)=\Theta_p\big(\max(R^{-2/(p-4)},B^{-1/(p-5)})\big).
\]
For \(p=5\), the balanced family already attains its individually sharp exponent \(1/2\) for \(M\) and \(1\) for \(H_1\le W\), giving \(E_5(R,B)=\Theta(\max(R^{-2},B^{-1}))\).

### Exact scale of the specific two-singleton family at every order

For completeness one can verify that the first-derivative upper exponent of the particular uniform-split family is attained, even beyond the finite global lower proof range. Denote its head and tail lengths here by \(h,N\ge2\), so \(p=h+N+2\), and put
\[
 a=\frac{hN(h+1)}{hN(p+1)-1},\qquad d=\frac{h+1}p .
\]
The normalized cubic mask \(K_1=E_{h-1,N}L_3^0\) from Section 3 of the order-seven first-derivative proof has the following exact value at these parameters:
\[
 K_1=\frac{Nh(h+1)^2(N^2h+2Nh-1)\,P}
 {(h+N)(h+N+1)p^3[hN(p+1)-1]^3},
\]
where
\[
 P=N^3h^2(h-1)+N^2h(h-1)(h-2)+Nh(h^2+h+6)+h-1 >0.
\]
All factors have the indicated strict sign for \(h,N\ge2\). This identity is verified symbolically in the replay. Thus the actual cubic mask moment tends to a nonzero constant. Its surviving two edge terms have mask product \(O(t^{p-5})\) in the uniformly separated ordinary family, so \(H_1=\Omega(t^{-(p-5)})\). The earlier upper estimate matches this, proving its exact \(H_1\) rate for every \(p\ge6\). This is a specific-family lower estimate, not a universal H1 lower bound at orders beyond twenty. The odd joint dichotomy then proves exact \(M\) scale in that family as well.

This is an ordinary-tableau conditioning and accuracy-rate trade-off, not a change in exact stage count, a floating-point realized-error ranking, or an impossibility for derivative-access realizations. The all-odd obstruction (2) is unrestricted in order, while the claimed exact envelopes (9) and even counterparts stop at the current finite proof range of the individual first-derivative lower bound. The proof consists of reusing the already audited support and moment exclusions with the exact effective edge estimate (7), rather than repeating those proofs or their verification scripts.

Independent review: the benchmark research lane audited the four proof sections, including the reduced hypotheses of prior exclusions, exact effective-row overlap, minimum order-seven grade and divisor guards, and uniform two-cap parameter selection. All passed, no gap identified. The supplemental exact replay verifies the new symbolic family witness and bookkeeping without duplicating the prior proof replays.
