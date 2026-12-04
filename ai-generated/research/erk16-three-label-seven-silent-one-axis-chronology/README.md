# The seven-silent three-label chart has one literal quadratic axis and a short chronology

> **Scope correction:** The grade-three cyclic generator used below must be assumed or proved separately. The historical form of this argument does not handle the tilted grade-three line. See the [erratum](../erk16-seven-silent-grade-three-generator-erratum/README.md).

**Theorem.** Consider an original real strictly explicit 25-stage order-sixteen tableau with \(f_8=9\), zero first reverse seed, \(\dim L_6=7\), and three numerical labels on its physical quadratic reverse seed. Suppose \(\mathbf b\odot\mathbf q=0\) for \(\mathbf q=2A\mathbf c-\mathbf c^{\odot2}\), and exactly seven original nonorigin sites are silent. Then the maximal clock-invariant part \(V\) of \(F_5\) has dimension one and is the literal axis of the unique physical \(\mathbf q\)-site. A cyclic generator can be chosen in the actual \(F_3\). In the causal reduction below its head values are a degree-four polynomial of their clocks, and the first nonzero clean read has exactly five or six distinct preceding heads. This restricts but does not exclude the seven-silent case.

## 1. The original invariant coordinate space meets \(F_8\) in \(W_8\)

By [silent-axis saturation](../erk16-low-seed-silent-axis-saturation/README.md), \(W_{10}\) is the direct span of the seven genuine silent axes and the three genuine seed-fibre indicators. It is in particular a coordinate subalgebra, with ten disjoint physical blocks, each at one clock. The [five-head exclusion](../erk16-low-label-forward-three-invariant-hermite/README.md#4-apply-this-to-the-small-physical-quadratic-defect) already gives a unique physical quadratic-defect site. Its axis lies in \(V\subseteq F_5\) and is in \(F_2\). The true marked spaces \(W_m\) have rank \(m\) from \(m=5\) through \(m=10\).

The rank-nine \(F_8\) is not contained in \(W_{10}\). Indeed if it were invariant, the outgoing rank at grade eight would force \(f_9\ge13>11\). If it were contained but not invariant, \(F_8+CF_8\) would equal the ten-dimensional \(W_{10}\), hence \(W_{10}\subseteq F_9\); its invariant outgoing gain would then force \(f_{10}\ge15>13\). These are actual ranks and primitive budgets, as in the saturation proof. It follows that
\[
                              F_8\cap W_{10}=W_8.
\tag{1}
\]

## 2. Exclude forward invariant rank two without moving the generator up a grade

Suppose \(\dim V=2\). If \(F_3\subseteq V\) then \(F_3=V\) and it is excluded by the [five-head theorem](../erk16-low-label-forward-three-invariant-hermite/README.md). Otherwise, two actual marks into \(F_5\) show that the class of \(F_3\) modulo \(V\) is in the constant-generator line. Choose the generator \(\mathbf w\) to be an actual member of \(F_3\) with nonzero class on that line. Do not add arbitrary elements of \(V\) to this generator, since they need not be in \(F_3\).

For any \(\mathbf v\in V\), its product with \(\mathbf w\) belongs to \(W_{10}\) because that is a coordinate algebra, and to \(F_8\) by the pure product budget \(5+3=8\). By (1) it belongs to \(W_8=V+\mathbf w\mathbb R[X]_{\le5}(\mathbf c)\). Its actual support uses at most the two numerical clocks of \(V\). The cyclic quotient \(W_{10}/V\) spans eight distinct clock components, all nonzero for its cyclic generator, so the polynomial of degree at most five giving the product class has at least six zeros. It is zero. Thus multiplication by the actual \(\mathbf w\) preserves \(V\).

Here is a causal reduction suited to the ten physical blocks of \(W_{10}\). At every block keep its earliest physical representative, and replace all other reads within it by their difference from the representative. This introduces difference reads that vanish on \(W_{10}\) and on the constant. Outside all blocks retain all individual reads. On the remaining list of block representatives at each clock \(x\), take a basis of the covectors annihilating \(V\)'s restriction to that clock, with distinct rightmost physical pivots. There is at most one such covector at each clock: the quotient of \(W_{10}\) by \(V\) is cyclic for \(C\) and has one-dimensional components at its active clocks. Put all chosen reads in physical order, giving \(\Phi\) with kernel \(V\). Every read uses only its own or earlier coordinates. Embedding reduced coordinates at their own pivots and inverting the lower-triangular \(\Phi\)-matrix on those pivots gives a causal section \(S\) with \(\Phi S=I\). Consequently \(T=\Phi A S\) is strictly causal, and \(\Phi C=\operatorname{diag}(\mathbf x)\Phi\).

Write \(\boldsymbol\lambda=\Phi\mathbf1,\ \mathbf g=\Phi\mathbf w\). Any head \(g_i\ne0\) is the one atomic representative read for its own clock \(x_i\). The indicator of all actual \(W_{10}\) blocks at this clock cannot lie in \(V\): its product with \(\mathbf w\) would then belong to \(V\) despite having a nonzero component on this read. Hence the constant on its block space is not in \(V\), and the head read has \(\lambda_i\ne0\). On that block space write the actual restriction of \(\mathbf w\) as \(p_i\mathbf1+\mathbf v_i\) with \(\mathbf v_i\in V_{x_i}\). This is a fibre identity, not a change of generator. Since multiplication by \(\mathbf w\) preserves \(V\),
\[
       \mathbf v_i^{\odot2}=(\mathbf w-p_i\mathbf1)\odot\mathbf v_i
                       \quad\text{on the block space}
\]
belongs to \(V_{x_i}\). Thus the head read of \(\mathbf w^{\odot2}\) is \(p_i^2\lambda_i\), while \(g_i=p_i\lambda_i\). As the actual \(\mathbf w\in F_3\), its square lies in \(F_6=V+\mathbf w\mathbb R[X]_{\le3}(\mathbf c)\). On heads this gives
\[
                               g_i=\lambda_i P(x_i)
                              \qquad(\deg P\le3)
\tag{2}
\]
for one nonzero polynomial.

There are at least two distinct nonzero clean clocks with \(\lambda_i\ne0\): original ordinary scalar quadrature requires at least eight distinct numerical clocks with an individually live site, while the three seed-fibre clocks are the only numerical clocks supporting the weighted image of \(W_{10}\). At every other live site the individual read was kept, and has \(g_i=0,\lambda_i=1\). Section corrections land in \(\Phi F_6\) because \(AV\subseteq F_6\). On clean rows these corrections and all original \(F_7\) discrepancies vanish. Actual membership \(\mathbf w\in F_3\) also gives \(T(\mathbf g\odot\mathbf x^s)=0\) on clean rows for \(0\le s\le3\). Therefore (2) gives exactly the [four clean scalar identities and two clean stops](../erk16-low-label-forward-grade3-two-invariant-exclusion/README.md#2-an-exact-scalar-identity-on-the-clean-rows); the weighted factor \(\lambda_i\) is already allowed there. Its two stopped primitive factorizations contradict distinct nonzero clean clocks. This excludes rank two, without assuming \(V\) itself is a coordinate algebra in this subcase.

## 3. At rank one the actual head is quartic

Now \(V\) is exactly the axis of the sole quadratic-defect site \(p\), because that physical axis lies in \(V\). As \(f_3\ge2\), two marks into \(F_5=V+\mathbf w\mathbb R[X]_{\le3}(\mathbf c)\) give a generator \(\mathbf w\in F_3\) on the initial line modulo \(V\). Quotient by the literal axis at \(p\) and use the same atomic differences as above. At every remaining clock there is precisely one head block if the quotient at that clock is nonzero: \(W_{10}/V\) is cyclic and now has dimension nine. All head reads are consequently individual earliest block representatives, with \(\lambda_i=1\). Causality and the other quotient properties remain valid.

The true square is in \(F_6=V+\mathbf w\mathbb R[X]_{\le4}(\mathbf c)\). At every head there is consequently a common polynomial \(P\) of degree at most four with \(g_i=P(x_i)\). The same clean scalar argument as above would exclude degrees at most three. Thus \(\deg P=4\).

Pick the first nonzero clean read (meaning \(g_i=0\) and \(\lambda_i x_i\ne0\)). There are at least five distinct earlier heads: \(T(\mathbf g\odot\mathbf x^\ell)=0\) at the clean read for \(0\le\ell\le3\) by genuine advances through \(F_7\). With fewer than five, Vandermonde would make all head coefficients zero there, contrary to its first nonzero scalar primitive. An earlier clean read has all higher scalar inputs zero, as before.

## 4. Seven earlier heads would force the quartic degree to drop

Suppose at least seven distinct heads precede that clean read. Use the first \(n\) heads for \(n=6,7\), denoting their distinct clocks by \(x_1,\dots,x_n\), and put \(\Lambda_n(X)=\prod_{i=1}^n(X-x_i)\), \(k_i=x_i^2/g_i\). As in the [top Newton argument](../erk16-low-label-forward-three-invariant-hermite/README.md#2-what-two-consecutive-hermite-tests-force), the top output coefficient after scaling head entries is \(t_n\) times the top input coefficient on the first \(n-1\) heads. For \(n=6\), all marked inputs of degrees through three already lie in the actual \(F_5\), so their output lies in the quartic trace of \(F_6\). For \(n=7\), the extra degree-four marked input is in \(F_6\) and its output lies in the degree-five trace of \(F_7\). Thus the required lower-degree terms really do not contribute to the top output coefficient. The section correction comes from \(AV\subseteq F_3\) because \(V\) is the actual quadratic-defect line. The scalar discrepancy polynomial for \(X^m\), on the head quotient, has degree at most \(\max(1,m-1)\) for \(1\le m\le6\), by the true primitive and clock identities. Therefore the same equation (4) of the cited Newton argument holds for all \(\deg H\le n-2\) here.

In these tests \(t_n\ne0\). If it were zero, the value-only functional on \(\deg H\le n-2\) would make all \(k_i\) equal, since the unique one-dimensional relation among the \(n\) value coefficients is proportional to \(1/\Lambda_n'(x_i)\). A zero clock would then force all \(k_i=0\); without it a common nonzero \(k\) would make \(P(x_i)=x_i^2/k\) on at least six distinct sites. Both contradict the genuine quartic. The same partial-fraction proof now uses numerators \(B_n\) of degree at most \(n-1\), since the allowed \(H\)'s have one fewer dimension. All displayed value and derivative ratios in (5) of that argument are unchanged.

The first five values now give
\[
 B_7=\frac{t_7}{t_6}(X-x_7)B_6+L(X)\Lambda_5(X)
                               \qquad(\deg L\le1).
\tag{3}
\]
The degree bound is six, and the difference vanishes at those five sites. In the derivative comparison at any nonzero one of the first five clocks, the derivative of \(L\) is multiplied by \(\Lambda_5(x_i)=0\). Thus equation (7) of the earlier argument simply replaces its \(\alpha_6\) by \(L(x_i)\). Evaluation at \(x_6\) gives the corresponding sixth value. More explicitly, for all those nonzero clocks,
\[
              L(x_i)P(x_i)=x_i^2\Theta(x_i),\qquad
 \Theta(X)=(X-x_6)-t_7(1+1/t_6)(X-x_7).
\tag{4}
\]
If any of the first five clocks is zero, both numerators in (3) have a double zero there, so \(L(0)=0\); if \(x_6=0\), the simple-to-double comparison yields \(L(0)=0\) as well. In either case (4) is also true at that clock. Hence \(L P-X^2\Theta\), of degree at most five, vanishes at all six distinct clocks \(x_1,\ldots,x_6\). It vanishes identically. But \(\Theta\ne0\) because \(x_6\ne x_7\), and then \(L\ne0\); the identity contradicts \(\deg P=4\), since its right side has degree at most three. Thus at most six distinct heads precede the first nonzero clean read, finishing the stated chronological reduction.

This is a written original-chart reduction, not a native Lean result or a proof that seven silent stages are impossible.
