# Sharp first-order relative coefficient sensitivity at order seven

**Theorem (real coefficients).** For an ordinary seven-stage explicit RK tableau let \(H_1\) be the first-order relative stability-polynomial coefficient sensitivity, and let \(\delta_{\mathrm{sp}}\) be the spine residual. There is a constant \(K>0\) with
\[
                         H_1\delta_{\mathrm{sp}}^2\ge K .
 \tag{1}
\]
The two-singleton construction in the previous first-derivative packet has \(H_1=O(h^{-2})\), \(\delta_{\rm full}=\Theta(h)\), so both the full- and spine-residual envelopes under \(H_1\le B\) are sharply \(\Theta(B^{-1/2})\) at order seven.

The proof below uses real subsequences, not an explicit rational finite-gap constant. For this fixed \(p\), a positive rational smaller constant in (1) also transfers to every ordered field by the usual real-closed-field transfer theorem: all residual and derivative coefficients are polynomials in finitely many tableau entries, and their maxima and absolute values are semialgebraically definable. This transfer is separate from the real proof and has not been formalized in Lean.

## 1. Reduce to the two interesting geometries

Suppose for contradiction that a sequence has \(H_1\delta^2\to0\), where \(\delta=\delta_{\mathrm{sp}}\). Since \(H_1\ge1\), \(\delta\to0\). Take an extended-real subsequence for all clocks. The normalized chronology inequality from the absolute-output-path theorem gives the same clock strings:
- all zeros;
- two special stages between regular outer blocks \(0^h a d1^N\), \(0^h a0\,1^N\), \(0^h1a1^N\), or \(0^h10\,1^N\), with \(h+N=5\);
- one middle clock \(0^h a1^N\), \(h+N=6\), with only the immediately adjacent zero and one possibly slow;
- monotone endpoint-only strings.

Here a regular endpoint deviation is \(O(\delta)\). In the last two geometries, the products of any zero/one deviations at separation at least two are \(O(\delta)\), including the enlarged slow scales \(|c|+\delta\), \(|c-1|+\delta\). Nonendpoint limits may be unbounded.

The selected pair in the absolute-path proof has mask product \(O(\delta^{p-4})=O(\delta^3)\) and weighted magnitude bounded away from zero after subtracting its small side terms. If its length is one, \(|b_i a_{ij}|\le H_1\). If it is a consecutive path touching the first or last physical stage, its weighted product is \(O(H_1)\) by the monic factor argument in the previous first-derivative packet. This excludes all-zero strings, endpoint-only monotone strings, and both middle-geometry boundary cases. It also excludes the two-special cases with \(h=1\) or \(N\le1\). It remains to exclude one-middle strings with \(h,N\ge2\), and two-special strings with \((h,N)=(2,3)\) or \((3,2)\).

For any bivariate polynomial \(Q(X,Y)\) of total degree at most \(p-2\), the spine conditions prescribe the moment
\[
 \mathcal M(Q)\coloneqq\sum_{i>j}b_i a_{ij}Q(c_i,c_j)
 \quad\text{with ideal value}\quad
 \mathcal I(Q)=\int_0^1\int_0^X Q(X,Y)\,dY\,dX .
 \tag{2}
\]
Indeed the monomial \(X^mY^n\) corresponds to \(\mathbf b^TC^m A\mathbf c^n\), of ideal value \(1/[(n+1)(m+n+2)]\). Its error is at most \(\delta\) times its ideal value; a general polynomial has error at most \(\delta\) times coefficient L1 mass. Every polynomial used below has bounded mass after the stated normalization.

## 2. One middle clock: a positive quadratic obstruction

This argument applies to one-middle bulk geometries at any grade, not just seven. Use the same indices as the absolute-path proof: \(j=h-1\), \(i=h+3\), with \(v=c_h\) the slow zero, \(a=c_{h+1}\) the middle clock, and \(w=c_{h+2}\) the slow one. The selected endpoints \(c_j,c_i\) are regular. Write
\[
 \begin{aligned}
 F(Y)&=\prod_{k<j}(Y-c_k),& H(Y)&=\prod_{k\le h}(Y-c_k),\\
 D(X)&=\prod_{k>h+1}(X-c_k),& L(X)&=\prod_{k>i}(X-c_k).
 \end{aligned}
\]
Set \(V(Y)=F(Y)(Y-v)\), \(U(X)=L(X)(X-w)\). As before
\(|U(c_i)V(c_j)|=O(\delta^{p-4})\), since the two slow scales pair across the middle and all other factors are regular differences.

Consider the polynomial
\[
 Q(X,Y)=\frac{U(X)V(Y)B(X,Y)}{(1+|a|)^2},\qquad
 B(X,Y)=(a-c_j)(X-a)-(c_i-a)(Y-c_j).
 \tag{3}
\]
It has degree \(p-2\). Its possible pairs are \(j\to v,\ j\to a,\ j\to i,\ a\to i,\ w\to i\). The linear factor kills \(j\to a\) and \(a\to i\). The desired \(j\to i\) term vanishes in our limit because \(|b_i a_{ij}|\le H_1\), its mask product is \(O(\delta^3)\), and the normalized \(B(c_i,c_j)\) is bounded.

The head-internal term \(j\to v\) equals the isolated moment of
\[
                 D(X)(X-a)F(Y)
\]
times
\[
                  \frac{(c_j-v)(a-c_j)}
                       {(v-c_i)(1+|a|)^2}.
\]
Indeed its support isolates that sole pair, and \(B(v,c_j)=(a-c_j)(v-a)\). The isolated moment is \(O(1+|a|)\), including unbounded \(a\). The ratio thus makes the contribution \(O(|c_j-v|)\to0\). The tail-internal term \(w\to i\) similarly equals the isolated moment of \(L(X)(Y-a)H(Y)\) times
\[
                  -\frac{(c_i-w)(c_i-a)}
                          {(w-c_j)(1+|a|)^2},
\]
using \(B(c_i,w)=-(c_i-a)(w-a)\). It tends to zero. Both moments have degree \(p-2\), and only cross-endpoint differences are divided by.

But the ideal moment of (3) cannot tend to zero. Replace endpoint factors by their limits, retaining \(a\) and its normalization; this changes the coefficient mass by \(o(1)\), uniformly for unbounded \(a\), since \(B/(1+|a|)^2\) has bounded coefficients. Normalize the ideal integral by the nonzero integral of \((X-1)^{N-1}Y^{h-1}\). Its positive counterpart is the probability density proportional to \((1-X)^{N-1}Y^{h-1}\) on the triangle. The means are \(E[X]=(h+1)/p,\ E[Y]=h/p\). The remaining normalized expectation is
\[
 \frac{-a^2+(2h+1)a/p-h/p}{(1+|a|)^2}.
\]
The numerator has negative discriminant \((1-4hN)/p^2\); it is strictly negative for every real \(a\), and the ratio tends to \(-1\) at infinity. Taking the subsequence gives a nonzero limit. Contradiction.

## 3. Two special clocks: three exact bivariate masks

Now \(h+N=5,\ h,N\ge2\); all outer endpoint clocks are regular. The two special actual clocks are \(a=c_{h+1},d=c_{h+2}\). They need not be distinct or bounded, and may ultimately be endpoints.

First choose the last head clock \(u=c_h\) and first tail clock \(x=c_{h+3}\). Put \(V(Y)=\prod_{k<h}(Y-c_k)\), \(U(X)=\prod_{k>h+3}(X-c_k)\). The possible pairs are precisely the six lower-triangular pairs among input clocks \(u,a,d\) and output clocks \(a,d,x\). The quadratic
\[
 \begin{aligned}
 L_2(X,Y)={}&(a-u)(d-u)(X-a)(X-d)\\
 &-(Y-u)(d-u)(x-a)(X-d)\\
 &+(Y-u)(Y-a)(x-a)(x-d)
 \end{aligned}
 \tag{4}
\]
vanishes at all five pairs except \((x,u)\). No division by a clock difference is used. Multiply by \(UV\) and normalize by \((1+|a|)^2(1+|d|)^2\). This degree-\(p-2\) moment consists of only that pair, with mask product \(O(\delta^{h+N-2})=O(\delta^3)\) and normalized remaining factor bounded. It tends to zero.

Next omit two head factors: let \(u=c_{h-1},v=c_h,x=c_{h+3}\), \(V(Y)=\prod_{k<h-1}(Y-c_k)\), \(U(X)=\prod_{k>h+3}(X-c_k)\). Set
\[
 \begin{aligned}
 k_0&=(a-u)(a-v)(d-u)(d-v),\\
 m_0&=-(d-u)(d-v)(x-v)(x-a),\\
 d_0&=(x-v)(x-a)(x-d)(a+d-u-v).
 \end{aligned}
\]
The cubic mask
\[
 \begin{aligned}
 L_3(X,Y)={}&k_0(X-v)(X-a)(X-d)\\
 &+(Y-u)(Y-v)m_0(X-d)\\
 &+(Y-u)(Y-v)(Y-a)d_0
 \end{aligned}
 \tag{5}
\]
kills all side pairs of this support: \((v,u),(a,u),(a,v),(d,u),(d,v),(d,a),(x,a),(x,d)\). The remaining two pairs \((x,u),(x,v)\) each have outer mask product \(O(\delta^{h+N-3})=O(\delta^2)\). Normalize by \((1+|a|)^3(1+|d|)^3\). The total coefficient mass is bounded (all coefficients in (5) have individual degrees at most three in \(a,d\)), and the actual moment tends to zero by \(H_1\delta^2\to0\). The side identities are exact, even if \(a=d\) or one clock equals an endpoint.

Finally reflect the same cubic argument to omit two tail factors instead. For the pair moment functional, the transformation \((X,Y)\mapsto(1-Y,1-X)\) preserves the triangular integral. With the stage indices reversed, the outer block sizes are \(N,h\) and special clocks \(1-d,1-a\). The absolute pair weights remain bounded by \(H_1\). Thus the reflected cubic actual moment also tends to zero. The normalizing factors using (1+|1-a|), (1+|1-d|) differ from the original ones by bounded positive ratios, so both normalizations imply the same vanishing limit. This uses only pair moments, not existence of a reflected ordinary tableau.

### 3.1. Limit ideal equations, including unbounded clocks

In the limit \(u,v\to0,\ x\to1\), the masks (4),(5) become
\[
 \begin{aligned}
 L_2^0(X,Y)={}&ad(X-a)(X-d)-d(1-a)Y(X-d)\\
             &+(1-a)(1-d)Y(Y-a),\\
 L_3^0(X,Y)={}&a^2d^2X(X-a)(X-d)-d^2(1-a)Y^2(X-d)\\
             &+(1-a)(1-d)(a+d)Y^2(Y-a).
 \end{aligned}
 \tag{6}
\]
All normalized coefficient differences tend to zero, including for unbounded \(a,d\): each coefficient is polynomial in the endpoint clocks and in \(a,d\), of bounded individual degree divided by the respective powers of \(1+|a|,1+|d|\).

For positive integers \(r,s\), write \(E_{r,s}\) for the normalized positive integral with density \(Y^{r-1}(1-X)^{s-1}\) on the triangle. Then
\[
 E_{r,s}[X^mY^n]
   =\frac r{r+n}\frac{(r+1)_{m+n}}{(r+s+1)_{m+n}},
 \tag{7}
\]
where \((q)_k=q(q+1)\cdots(q+k-1)\). The three required unnormalized ideal polynomials are
\[
 K_0=E_{h,N}L_2^0,\qquad
 K_1=E_{h-1,N}L_3^0,\qquad
 K_2=(E_{N-1,h}L_3^0)\big|_{a\mapsto1-d,\ d\mapsto1-a}.
 \tag{8}
\]
Their normalized limits must all be zero by the preceding masks.

If both clocks have finite limits, the three polynomials vanish at those limits. For each \((h,N)=(2,3),(3,2)\), exact rational polynomial combinations of (8) give
\[
 (a-1)(7a-h-1)=0,\qquad (a-1)d=0,\qquad d(7d-h-1)=0.
 \tag{9}
\]
The accompanying exact replay constructs their degree-at-most-ten rational Bézout representations by finite linear systems and verifies the resulting polynomial equalities. No numerical root exclusions are used. Thus the only finite possibilities are
\[
       (a,d)=((h+1)/7,0),\quad(1,0),\quad(1,(h+1)/7).
 \tag{10}
\]
In particular neither two distinct nor two coincident nonendpoint limits remain.

If one special clock tends to infinity and the other has a finite limit, the leading coefficients of the polynomials in (8), in the infinite variable at degrees \(2,3,3\), must vanish at the finite limit. The same replay gives explicit univariate Bézout combinations of those three leading coefficients equal to a nonzero rational constant, for either variable and both size pairs. This is impossible. If both tend to infinity, the leading \(a^2d^2\) coefficient of \(K_0\) is one, so its normalized value tends to one, also impossible. This exhausts unbounded clocks without assuming distinctness or bounded weights.

## 4. Eliminate the finite endpoint exceptions

The first case in (10) is \(0^h a0\,1^N\), with \(a=(h+1)/7\). If \(h=2,N=3\), use an ordinary scalar moment polynomial
\[
       \prod_{k\le h+2}(t-c_k)\,(t-1)^{N-1}
\]
of degree \(p-1\). It kills all stages before the regular tail. Each tail evaluation is \(O(\delta^2)\), so its weighted moment tends to zero using \(|b_i|\le H_1\). Its ideal limit is the integral of \(t^{h+1}(t-a)(t-1)^{N-1}\). The weighted mean of \(t\) is \((h+2)/7\ne a\), so this integral is nonzero.

If \(h=3,N=2\), isolate the adjacent pair from the last regular head stage \(j=h\) to the middle stage \(i=h+1\), using the full prefix and suffix masks. The head mask gives two regular differences, hence \(O(\delta^2)\); the output mask is bounded. Its moment tends to zero by \(|b_i a_{ij}|\le H_1\). Its ideal limit, the integral with factors \(Y^{h-1}X(X-1)^N\), has a fixed nonzero sign. Contradiction.

The case \(0^h1a1^N\) is the reflected one: the ordinary clock moment functional transfers under \(t\mapsto1-t\), the pair moments under the triangle reflection above, and the regular blocks switch. Its middle clock becomes \((N+1)/7\), exactly the same critical case. The two arguments just given exclude it.

For the remaining \(0^h10\,1^N\) string, all clock limits are endpoints. One of the outer regular blocks has size three. Isolate any stage \(j\) of that block by the scalar polynomial \(\prod_{k\ne j}(t-c_k)\). Its evaluation at \(j\) has at least two regular differences \(O(\delta)\), and all other factors bounded. Its weighted moment tends to zero by \(H_1\delta^2\to0\); its ideal limit is a nonzero signed beta integral of endpoint powers. Contradiction.

All clock strings are now exhausted, proving (1). The rational odd-order two-singleton construction from the previous packet uses \(a=24/47,d=4/7\) and ordinary endpoint separation \(h\), with \(H_1=O(h^{-2})\) and \(\delta_{\rm full}=\Theta(h)\). This gives the matching upper rate.

## Verification

The exact replay checks every polynomial support identity (including coinciding arguments), all limiting mask formulas, the one-middle discriminant, the six finite rational polynomial-combination identities in (9), and the four infinity Bézout identities. All arithmetic is exact. The all-sequence real argument above is separate from the finite identity replay. This result is not a new ordinary stage minimum, a Lean proof, or a claim of actual floating-point error lower bounds.

Independent review: the benchmark research lane independently audited all four sections, recomputed the exact rational ideal bases and infinity coprimality, and checked the repeated/unbounded masks, reflection and critical endpoint cases. No gap identified.
