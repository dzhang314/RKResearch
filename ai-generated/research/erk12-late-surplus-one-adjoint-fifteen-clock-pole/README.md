# Fifteen distinct clocks force a finite real pole at the sole three-target donor

**Theorem.** Assume the real aligned nineteen-stage ordinary order-twelve late-surplus full-spread chart, one adjoint escape of length one, a single-clock second adjoint and neutrality. Suppose there are fifteen distinct numerical clocks, the maximum possible. If an interior compensated donor has only three distinct recipient clocks of nonzero pooled transfer, **it cannot be the midpoint, nor either of the first two compensated interior labels in reverse chronology**. The five nonfixed non-Gauss labels are exactly the support of the forward quadratic defect. Every surviving minimal donor belongs to one of four specified real fields/embeddings with at most two head parameters per node. This is a restricted exclusion and a finite description of one scalar parameter, not a complete tableau census or a stronger unrestricted stage bound.

## The forward defect on a maximal clock set

The genuine invariant adjoint space has dimension four and consists of zero-sum rows on their respective numerical fibres. At fifteen clocks the fibrewise-zero-sum space has exactly that dimension. Consequently all actual Butcher weight vectors through grade six are constant on every fibre: the localized adjoint directions annihilate them. Every genuine grade-six pure is zero on the seven fixed Lobatto clocks, because the nonzero compensated mass on each such fibre annihilates it. We can hence identify \(F_6\) with a subspace of the functions on the eight nonfixed clocks, **only for these graded evaluations**, without replacing the physical tableau.

First, even with no minimal-donor hypothesis, the forward quadratic defect \(\mathbf d\coloneqq A\mathbf c-\mathbf c^{\odot2}/2\) must be nonzero on at least five numerical clocks. Its second entry is nonzero. If it were supported on just one label, it would be constant there and the label would be \(c_2\). Scale by \(c_2\) and apply the repeated-clock argument in the [two-donor exclusion](../erk12-late-surplus-one-adjoint-two-gauss-exclusion/README.md#a-repeated-forward-clock-must-change-its-cubic-defect) from (1) to (8): it uses only \(\mathbf d=-\mathbf1_{x=1}/2\), the genuine forward ranks \(f_3=2,f_4=3\), noninvariance of \(F_3\), zero cubic defect \(A\mathbf d\) at \(x=1\), and at least three other nonzero clocks. Here \(A\mathbf d\) is zero on the whole \(c_2\)-fibre because it is constant there and zero at stage two. That argument forces two physical values of the cubic defect to differ on a single clock, impossible here. With two dirty clocks, \(F_3\) contains \(\mathbf d,C\mathbf d\) and is their entire clock-invariant span; with three, \(F_4=\mathbf d\,\mathcal P_2(C)\) is likewise invariant. Both are impossible: the forward ranks and outgoing gain exclude invariant \(F_3\); the [invariant intermediate lemma](../erk12-eighteen-two-ghost-f6seven-k2-complete/README.md#1-the-small-clock-spread-would-contain-an-invariant-forward-intermediate) at \(n=4\) would force \(f_4-f_3\ge2\) for invariant \(F_4\), whereas it is one. With four dirty clocks the four-dimensional span \(\mathbf d\,\mathcal P_3(C)\subset F_5\) is already invariant. The five-dimensional \(F_5\) could then gain at most one dimension under a single mark, contrary to \(F_6=F_5+CF_5\) of dimension seven. This proves the lower bound of five.

Now let \(t\) be the physical **forward** clock of a three-target donor; \(t\) is an interior root of \(D(X)=132X^5-330X^4+300X^3-120X^2+20X-1\). By localized extraction its original row integrates degree-five polynomials on \([0,t]\); its three targets in forward coordinates are the Gauss points
\[
 (g_1,g_2,g_3)\coloneqq\tfrac t2(1-\sqrt{3/5},1,1+\sqrt{3/5}),
 \qquad (w_1,w_2,w_3)\coloneqq(5,8,5).                           \tag{1}
\]
The three weights are proportional to the indicated positive integers. They carry **no** implication about the signs of individual tableau weights. The three Gauss labels are distinct from all seven fixed nodes and the reflected half label by the [prefix theorem](../erk12-late-surplus-one-adjoint-neutral-order-six-prefix/README.md). The extracted ordinary order-six method kills every true \(F_3\) vector marked zero, one or two times. Since its targets' profiles are constant on every physical fibre, the three moment equations and Vandermonde interpolation make every \(F_3\) value zero at all three Gauss points. In particular the preceding support lower bound is attained exactly: the five remaining nonfixed labels are all dirty, the three Gauss labels are all clean.

Write \(C=\operatorname{diag}(\mathbf c)\). The five physical indicator functions of those five dirty fibres span \(\mathbf d\,\mathcal P_4(C)\) by interpolation, so belong to \(F_6\). Choose \(\mathbf h\in F_5\) complementary to \(\mathbf d\,\mathcal P_3(C)\) inside \(F_5\). The full spread now reads
\[
 F_6=\mathbf d\,\mathcal P_4(C)+\operatorname{span}(\mathbf h,C\mathbf h).     \tag{2}
\]
On the three Gauss labels the last two restrictions have rank two, by \(\dim F_6=7\). The genuine grade-five vector \(\mathbf h\) has zero weighted sum on that triple by extracted ordinary order six. Every component must be nonzero: the true fixed marker \(F(\mathbf c)-\mathbf e_{19}\in F_6\), with \(F(X)\coloneqq XD(X)\), restricts to a nonzero value at **each** Gauss label. Equation (2) now shows that the maximal invariant subspace of \(F_6\) has precisely the five dirty indicator directions. Indeed on three distinct nonzero \(h\)-coordinates the two-dimensional affine-polynomial span contains no singleton direction. In particular the primal head length is two.

## A quadratic for the pole, and the midpoint exclusion

On the Gauss triple, write the fixed marker as \(F(g_i)=(a+b g_i)h_i\) using (2). If \(b=0\), the mean-zero condition on \(\mathbf h\) would force \(\sum w_i F(g_i)=0\). This never happens at a root of \(D\), as the leading-coefficient gcd below verifies. Thus the real quantity \(r\coloneqq-a/b\) is well-defined. None of \(g_i-r\) is zero. It follows that
\[
 E_t(r)\coloneqq\sum_{i=1}^3 w_iF(g_i)\prod_{j\ne i}(r-g_j)=0.     \tag{3}
\]
Changing the nonzero scale of the grade-five vector does not affect this pole. Formula (3) has rational polynomial coefficients in \(t\) by symmetry of the two outer Gauss points. With input reduced modulo \(D(t)\), its leading coefficient and discriminant are
\[
 \begin{aligned}
 [r^2]E_t&=-\tfrac3{400}(6450t^4-12540t^3+8240t^2-2042t+145),\\
 \operatorname{disc}(E_t)&=\tfrac3{6814720000}
 (4174619706t^4-6170654580t^3+2974832900t^2-524467530t+26847805).
 \end{aligned}                                                       \tag{4}
\]
The leading coefficient is coprime to \(D\); hence there is no omitted point at infinity. At \(t=1/2\) the polynomial is a nonzero multiple of \(314r^2-121r+15\), with negative discriminant. The midpoint cannot be a minimal donor. The other four interior roots lie in \((84,85)/1000,(265,266)/1000,(734,735)/1000,(915,916)/1000\), one in each. Exact Sturm counts show (4) positive on all four intervals. This leaves two distinct candidate real poles over each of the four possible minimal-donor clock values, not a realization on either branch.

## The earliest two compensated interior donors are not minimal

When fifteen clocks are present, the fibre at any label has exactly one nonpivot stage in addition to its localized adjoint pivot stages. Take the third distinct compensated interior label in reverse chronological order. Its first compensated read is its only nonpivot stage. The only possible other stage on that label is the second-adjoint pivot: the three third-adjoint pivot labels are the first two compensated interiors and the nonfixed half clock. At the second-adjoint pivot no earlier scored nonzero interior donor was available. Thus the pooled contributions from the first and second interior donors to this third *fixed* label are exactly the contributions at its compensated stage, without any cancellation from its possible peer. Both contributions are nonzero by (8) in the [actual compensated-taps theorem](../erk12-late-surplus-one-adjoint-compensated-taps/README.md). A three-target interior donor only sends to its own three nonfixed Gauss labels, so neither of the first two can be that donor.

The arithmetic is implemented in `check.py`. From this directory run `python3 ../../tools/verify-inputs-v1.py .` (shared verifier frozen at `0a2ba11be6c558fc3bb2c641fe80586041818df7`), then `python3 check.py | diff -u check.expected.txt -`. This is exact arithmetic and a written proof; no new Lean certification or unrestricted stage-bound change is asserted.
