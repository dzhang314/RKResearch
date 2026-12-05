# Principal residuals of the confluent Hermite integrators

The exact confluent Hermite methods are derivative-access maps on a finite commutative algebra, not ordinary \(p\)-stage explicit RK methods. The limiting order-\(p\) constructions in the [balanced Hermite packet](../erk-near-order-balanced-hermite-confluent) admit a particularly short description of their principal order-\((p+1)\) residuals. All such residuals are determined by **two scalar values at odd orders and five at even orders**.

This yields new rational choices of the interior clocks. For every \(p=5,\ldots,20\), the resulting centered variant has principal factorial-relative residual magnitudes no larger, tree by tree, than the same-order Taylor integrator. At many trees the residual is exactly zero. There is also an all-order existence theorem of this coordinatewise bound. This concerns principal coefficients only, not universal signed error or ordinary stage minima.

## 1. Reduce along the unique large root child

Let \(p=2r+1\) or \(2r+2\) and \(n=p+1\). The algebra is the product of local polynomial algebras at clocks zero and one, each of multiplicity \(r\), with one ordinary scalar factor at clock \(a\) in the odd case, or two at clocks \(a,d\) in that order in the even case. Multiplication is commutative, and the matrix \(A\) is strictly lower triangular in the ordered monomial/point-coordinate basis. Write powers of \(\mathbf c=A\mathbf1\) for powers in this algebra.

Both variants satisfy \(B(p),C(r),D(r)\), and the even construction additionally satisfies the \(D(r+1)\) identity evaluated on \(\mathbf c^r\). All order conditions through \(p\) therefore hold by the published simplifying-assumption proof. The principal relative residual and a convenient normalized weight vector are

\[
 R_t\coloneqq t!\,\mathbf b^T\!\boldsymbol\Phi_t(A)-1,\qquad
 \mathbf v_t\coloneqq\frac{t!}{|t|}\boldsymbol\Phi_t(A).
 \tag{1}
\]

Every root child of order at most \(r\) has \(A\mathbf v_u=\mathbf c^{|u|}/|u|\). Thus \(\mathbf v_t=\mathbf c^{|t|-1}\) if all root children have order at most \(r\); in particular this holds for \(|t|\le r+1\). These are direct consequences of \(C(r)\).

Suppose a grade-\(n\) tree \(t\) has one root child \(u\) of order \(m>r\), all other children have order at most \(r\), and \(q=n-m-1\) is their total order. Then

\[
 \mathbf v_t=m\mathbf c^q A\mathbf v_u.
\]

If \(q+1\le r\), apply \(D(q+1)\) to the output. The weight of the lower-grade child is exact, \(\mathbf b^T\mathbf v_u=1/m\). Let \(t'\) be the tree obtained by adjoining \(q+1\) leaves to the root of \(u\); it has the same grade \(n\) and \(\mathbf v_{t'}=\mathbf c^{q+1}\mathbf v_u\). We obtain

\[
 \boxed{R_t=-\frac{m}{n-m}R_{t'}.}\tag{2}
\]

This transfer strictly reduces the largest root-child order. Repeating it gives a product of factors associated to the orders of a unique descending path of large children, followed by one of a few terminal configurations. Each possible order on that path appears at most once.

## 2. Odd orders: two terminal coefficients

Take \(p=2r+1\), \(n=2r+2\). Two children of order exceeding \(r\) cannot fit. Reduction (2) applies to any large child of order \(m\ge r+2\). Its only terminal cases are

\[
\begin{aligned}
 E_0&\coloneqq n\mathbf b^T\mathbf c^p-1
       &&\text{(all children small)},\\
 E_c&\coloneqq n(r+1)\mathbf b^T\mathbf c^r A\mathbf c^r-1
       &&\text{(one child of order \(r+1\))}.
\end{aligned}\tag{3}
\]

For the grade-\(n\) chain, all the reduction factors occur, with signed product
\((-1)^r\binom{2r+1}{r}\). Strict lower triangularity makes the chain weight zero, hence its residual is \(-1\). This determines \(E_c\) without computing any tableau entries.

The quadrature row integrates the interpolating polynomial of degree at most \(p-1\). The monic annihilator of the clock is \(t^r(t-a)(t-1)^r\); its integral therefore gives the missing degree-\(p\) moment. The symmetric beta density \(t^r(1-t)^r\) has mean \(1/2\). Together these observations give

\[
 E_c=\frac{(-1)^{r+1}}{\binom{2r+1}{r}},\qquad
 E_0=(1-2a)E_c. \tag{4}
\]

Every reduction multiplier has magnitude greater than one, and their product cannot exceed \(\binom{2r+1}{r}\). Thus every principal residual satisfies \(|R_t|\le1\) for \(0\le a\le1\) whenever the construction exists.

In particular choose \(a=1/2\), rather than the previous \(a=1/4\). This clock is distinct from zero, one, and \((r+1)/p\), so the published linear construction applies. **All trees reducing to the all-small terminal now have zero residual**, while every other principal residual is unchanged. The chain still has residual \(-1\). This is a coordinatewise improvement over both the prior odd Hermite profile and the order-\(p\) Taylor profile.

## 3. Even orders: five terminal coefficients

Take \(p=2r+2\), \(n=2r+3\), \(r\ge2\). A unique large child of order \(m\ge r+3\) permits (2). There are five possible terminal configurations:

\[
\begin{aligned}
 E_0&\coloneqq n\mathbf b^T\mathbf c^p-1,\\
 E_{10}&\coloneqq n(r+1)\mathbf b^T\mathbf c^{r+1} A\mathbf c^r-1,\\
 E_{20}&\coloneqq n(r+2)\mathbf b^T\mathbf c^r A\mathbf c^{r+1}-1,\\
 E_c&\coloneqq n(r+1)(r+2)\mathbf b^T\mathbf c^r A^2\mathbf c^r-1,\\
 E_{11}&\coloneqq n(r+1)^2\mathbf b^T(A\mathbf c^r)^2-1.
\end{aligned}\tag{5}
\]

In order, these are: all-small children; one child of order \(r+1\); one child of order \(r+2\) whose own children are all small; one child of order \(r+2\) which is a unary extension of a tree of order \(r+1\); and two children of order \(r+1\). The last case contains every vertex, so no reduced tree can reach it after a nontrivial transfer.

As before the chain gives \(E_c=(-1)^{r+1}/\binom{2r+2}{r}\), and all other transfer products have magnitude at most \(\binom{2r+2}{r}\). We next derive three of the remaining values explicitly:

\[
 \boxed{
 \frac{E_0}{E_c}=1-\frac{n(a+d-2ad)}{r+2},\qquad
 \frac{E_{10}}{E_c}=1-\frac{nd}{r+2},\qquad
 \frac{E_{20}}{E_c}=1-\frac{na}{r+1}. }\tag{6}
\]

### 3.1. Quadrature and the first stage-order defect

The full clock annihilator is \(t^r(t-a)(t-d)(t-1)^r\). Set
\(B_0\coloneqq r!^2/(2r+1)!\). The symmetric beta density has first and second moments \(1/2,(r+2)/(2n)\), and \(B_0\binom{p}{r}=2/(r+2)\). Substitution into the missing quadrature moment gives the first formula in (6).

Define the stage-order defect

\[
 \mathbf q\coloneqq A\mathbf c^r-\frac{\mathbf c^{r+1}}{r+1}. \tag{7}
\]

It vanishes on the origin block, since \(\mathbf c^r=0\) there and \(A\) is strictly lower. The assumptions \(D(1),\ldots,D(r)\) and the additional scalar \(D(r+1)\) condition, together with \(B(p)\), give
\(\mathbf b^T\mathbf q\mathbf c^j=0\) for \(0\le j\le r\).

The remaining product algebra is represented by polynomials modulo

\[
 P_N(t)\coloneqq(t-a)(t-d)(t-1)^r. \tag{8}
\]

On this algebra let \(L\) take the coefficient of \(t^{r+1}\) of the unique representative of degree at most \(r+1\). The preceding orthogonalities mean that \(\mathbf b^T\mathbf q f(\mathbf c)=\lambda L(f)\), where \(\lambda=\mathbf b^T\mathbf q\mathbf c^{r+1}\).

At the first singleton, \(q_a=-a^{r+1}/(r+1)\), because \(A\mathbf c^r\) there receives only the origin block. Its quadrature weight is the integral of its full cardinal polynomial

\[
 b_a=\frac{\int_0^1 t^r(t-d)(t-1)^r\,dt}
             {a^r(a-d)(a-1)^r}.
\]

Apply the functional equality to the nonhead cardinal polynomial \((t-d)(t-1)^r/((a-d)(a-1)^r)\). It follows that

\[
 \lambda=\frac{(-1)^{r+1}a(1/2-d) B_0}{r+1}. \tag{9}
\]

Since \(E_{10}=E_0+n(r+1)\lambda\), this gives the second formula in (6).

### 3.2. The next stage-order defect

Set

\[
 \mathbf w\coloneqq A\mathbf c^{r+1}-\frac{\mathbf c^{r+2}}{r+2}. \tag{10}
\]

It also vanishes on the origin block. The \(D(1),\ldots,D(r)\) conditions give \(\mathbf b^T\mathbf w\mathbf c^j=0\) for \(j<r\). Thus \(\mathbf b^T\mathbf w\mathbf c^r=\mathbf b^T\mathbf w(\mathbf c-\mathbf1)^r\), where the last local block is killed. Only the two singleton entries matter. Strict lower triangularity gives

\[
 w_a=-\frac{a^{r+2}}{r+2},\qquad
 w_d=a q_d+\frac{a d^{r+1}}{r+1}-\frac{d^{r+2}}{r+2}.
\]

The second equation uses that only the first singleton can give a nonzero input to the second singleton under either power \(\mathbf c^r,\mathbf c^{r+1}\).

From the nonhead cardinal polynomial of \(d\), equation (9) gives \(b_d q_d(d-1)^r=\lambda/(d-a)\). Writing
\(I_a=(-1)^r B_0(1/2-d)\), \(I_d=(-1)^r B_0(1/2-a)\), the full cardinal integrals give \(b_a(a-1)^r=I_a/[a^r(a-d)]\), \(b_d(d-1)^r=I_d/[d^r(d-a)]\). Therefore

\[
 \mathbf b^T\mathbf c^r\mathbf w=
 \frac{(-1)^r B_0}{d-a}
 \left[
 -\frac{a^2(1/2-d)}{(r+1)(r+2)}
 +(1/2-a)\left(\frac{ad}{r+1}-\frac{d^2}{r+2}\right)
 \right].\tag{11}
\]

Substitute into \(E_{20}=E_0+n(r+2)\mathbf b^T\mathbf c^r\mathbf w\); simplification gives the last formula of (6).

### 3.3. The double-large-child square

The remaining terminal is

\[
 E_{11}=2E_{10}-E_0+n(r+1)^2\mathbf b^T\mathbf q^2. \tag{12}
\]

Its one scalar square is obtainable without solving for \(A\). Assume the singleton quadrature weights and highest-degree final-block weight are nonzero. Let \(b_j^{\rm tail}\) denote the quadrature weight of the \(j\)-th local monomial, \(0\le j<r\), and define

\[
 B(Y)\coloneqq\sum_{j=0}^{r-1}b_{r-1-j}^{\rm tail}Y^j,\qquad
 F(Y)\coloneqq\frac{1}{(1+Y-a)(1+Y-d)}\pmod{Y^r}.
\]

The nonhead leading-coefficient functional \(L\) is the sum of the simple-node cardinal coefficients at \(a,d\) and the contribution from the pole of multiplicity \(r\) at one. Equivalently, this is the coefficient of \(t^{-1}\) in \(f(t)/P_N(t)\), evaluated by its partial fractions. Thus on the final factor it equals \([Y^{r-1}]F(Y)f(1+Y)\). On that factor the quadrature pairing \(\mathbf b^T\mathbf q f\) is \([Y^{r-1}]B(Y)q_{\rm tail}(Y)f(1+Y)\). The equality with \(\lambda L\) yields \(q_{\rm tail}(Y)=\lambda F(Y)/B(Y)\) modulo \(Y^r\); all divisors have nonzero constant term.

Combining the two scalar factors and the final local factor gives

\[
 \boxed{\mathbf b^T\mathbf q^2=\lambda^2
 \left(\frac{1}{b_aP_N'(a)^2}+
       \frac{1}{b_dP_N'(d)^2}+
       [Y^{r-1}]\frac{F(Y)^2}{B(Y)}\right).} \tag{13}
\]

This is a finite rational recurrence in \(r,a,d\) and the Hermite quadrature weights. The replay checks it independently against the square computed from the actual tableau.

## 4. Centered interior clocks and the all-order existence result

The original even construction used \((a,d)=(-1,2)\). Formula (6) then yields
\(E_0/E_c=-(9r+13)/(r+2)\), \(E_{10}/E_c=-(3r+4)/(r+2)\), \(E_{20}/E_c=(3r+4)/(r+1)\). This explains why the original even profile can have a larger maximum factorial-relative residual than Taylor's, even while its conventional coefficient norms are much smaller.

Instead choose

\[
             a\coloneqq\frac{r+1}{2r+3},\qquad
             d\coloneqq\frac{r+2}{2r+3}. \tag{14}
\]

These are distinct rational clocks in \((0,1)\) on opposite sides of \(1/2\). Both singleton weights are nonzero by their cardinal integrals. The top final-block weight is proportional to \(\int t^r(t-a)(t-d)(t-1)^{r-1}\,dt\), which is nonzero: its normalized beta expectation is
\(ad-r/[2(2r+1)]>0\), with numerator \(2r^2+5r+4\) over a positive denominator. These are precisely the nonzero-weight and distinct-node guards of the published separated-singleton linear solve. More generally that proof works for any guarded \(a,d\): the rows for the final block form a polynomial basis in the moment index, and adjoining the singleton at \(d\) adds independent \(d^{k-1}\) values since \(d\ne1\). Thus no numerical construction search is required.

For (14), \(E_{10}=E_{20}=0\) and \(E_0/E_c=(r+1)/[(2r+3)(r+2)]\). The chain and reducing factors remain as before. It remains only to bound the double-child coefficient, which has **no transfer multiplier**. The exact rational replay of (13) gives the following magnitudes, for \(p=6,8,\ldots,20\):

| \(p\) | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(\lvert E_{11}\rvert\) | .006612 | .043344 | .071802 | .093490 | .111608 | .126884 | .139684 | .150374 |

Each is strictly less than one (the complete rational values are retained). Together with (2) and (6), this proves the claimed coordinatewise comparison to Taylor throughout the target orders. The particular centered formula (14) is not asserted to satisfy this square bound at every order beyond the checked range.

There is a separate general existence proof for every even \(p\ge6\), if an explicit common clock formula is not required. Fix \(d=3/4\) and take positive \(a\) tending to zero, remaining distinct from \(d,0,1\). The quadrature weight at \(d\) and the final-block weights have finite limits with nonzero singleton-\(d\) and highest final weight. For the latter, the limiting integral is proportional to \(\int t^{r+1}(t-d)(t-1)^{r-1}\,dt\), nonzero because the weighted mean is \((r+2)/(2r+2)<3/4\) for \(r\ge2\). The singleton-\(a\) weight is \(O(a^{-r})\), but \(q_a=-a^{r+1}/(r+1)\); its contribution to \(\mathbf b^T\mathbf q^2\) is \(O(a^{r+2})\). Since \(\lambda=O(a)\), the other two contributions in (13) are \(O(a^2)\). So the square tends to zero.

Now \(E_{11}\) tends to \(E_c(1-nd/(r+2))\), of magnitude less than one. The three ratios in (6) have magnitudes at most one for sufficiently small positive \(a\): \(E_{20}/E_c\) tends to one from below, and the other two limits are strictly inside \((-1,1)\). All guards hold on a sufficiently small interval. Choosing any rational \(a\) in this interval proves the all-even-order existence of a lifted principal profile with \(|R_t|\le1\) on every tree. This does not bound conditioning as the singleton approaches the origin, and no near-order coefficient-cap rate for this auxiliary choice is claimed.

## 5. Exact coefficient-norm comparison without enumerating huge grades

The Taylor integrator is the order-\(p\) truncation of the exact flow's B-series. At grade \(p+1\), all its \(R_t\) equal \(-1\). Accordingly any coordinatewise monotone absolute norm of the factorial-relative residuals, or of the conventional coefficients \(R_t/(t!\sigma(t))\), cannot be larger for the centered profiles than for Taylor. This assertion does not extend to signed contractions with arbitrary elementary differentials.

The exact code counts the large grade efficiently. Put \(w_t=1/(t!\sigma(t))\). For multisets of small trees \(u\), the total forest order is recorded by a variable \(z\). Its count generating function is the product of \(\sum_{j\ge0}z^{j|u|}\); the sums of forest weights and squared weights instead use the factors \(\sum_{j\ge0}(w_u^j/j!)^s z^{j|u|}\), \(s=1,2\). The maximum forest weight is computed by max-product convolution. Only small trees of order at most \(r\) need to be listed.

At any subtree order \(k\le n\), retain a histogram by the residual of the subtree padded to grade \(n\) with new root leaves. The histogram stores its count, sum of weights, sum of squared weights, and maximum weight. Small-child forests provide the all-small terminal. The same data combine with the single large-child histogram using (2), or the constant terminal classes (3),(5). The double-large terminal is the unordered pair of grade-\((r+1)\) children; the repeated-child case divides the weight by \(2!\). Each root divides all accumulated weights by \(k\). This is just the rooted-tree factorial and symmetry recursion. All histogram arithmetic is rational, except the final printed square roots for ratios.

At \(p=20\) the resulting principal tree count is 35,221,832, obtained without listing that grade. Both variants are verified through every principal grade \(6,\ldots,21\), with the full histogram independently checked against direct elementary-weight enumeration for \(5\le p\le12\). All order conditions and simplifying pairings in these checks are exact. For the higher orders the theorem plus the independent simplifying-assumption check supplies the proof, not a brute-force enumeration.

A few representative centered-profile results are:

| Order | Principal trees | Exact zeros | Relative \(L^2\) / Taylor | Conventional \(L^2\) / Taylor |
|---:|---:|---:|---:|---:|
| 5 | 20 | 10 | .361939 | .119737 |
| 6 | 48 | 22 | .225212 | .029237 |
| 7 | 115 | 63 | .234922 | .036812 |
| 8 | 286 | 137 | .141013 | .009180 |
| 9 | 719 | 404 | .156254 | .009794 |
| 12 | 12486 | 5600 | .058444 | .006553 |
| 20 | 35221832 | 13393279 | .016211 | .005100 |

At all these orders the factorial-relative maximum is exactly one, forced by the chain. Some even-order conventional norms can be *larger than those of the old Hermite profile* (while still much smaller than Taylor's), because the two-large-child square changes. This is a genuine comparison tradeoff, not a universal improvement over the old method.

The few-terminal structure also permits evaluation of the **signed** principal error on a specified ODE without enumerating trees, by a separate causal jet recurrence. That avoids using any fitted or arbitrarily weighted accuracy metric.

## Verification and scope

Run `profile.py` with Python, gmpy2 and SymPy, with the pinned mathematical packets in the sibling directories. The exact profile formulas, both parameter choices, weighted histograms through order 20, and complete low-order elementary-weight checks pass; the compact aggregate and console receipt reproduce deterministically. The full terminal algebra, including the two-largest-child square and all-order small-\(a\) existence, passed independent mathematical review. The reasoning concerns exact principal B-series coefficients in lifted commutative algebras; it is not a Lean certificate, an ordinary explicit-stage bound, or a guarantee about arbitrary signed local/global numerical errors.

