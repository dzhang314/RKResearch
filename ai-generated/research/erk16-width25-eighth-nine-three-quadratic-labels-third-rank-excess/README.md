# Three quadratic-seed clocks force the unique reverse rank excess at index three

**Theorem.** Let a real strictly explicit 25-stage tableau have rooted order sixteen, eighth pure rank nine, zero first reverse seed and \(\dim L_6=7\). If its original quadratic seed is nonzero on exactly three distinct numerical clocks, then
\[
                         \dim L_2=2,\qquad \dim L_3=4.                         \tag{1}
\]
More precisely, at least one of \(N Y\mathbf d\) and \(4N Y^3\mathbf b-Y^4\mathbf b\) is outside \(\operatorname{span}\{\mathbf d,Y\mathbf d,Y^2\mathbf d\}\). There are no assumptions on the values of the three clocks, on multiplicities, or on signs of weights. This eliminates the whole third-rank-three case, not all 25-stage tableaux.

Use \(\mathbf y\coloneqq\mathbf1-A\mathbf1,\ Y\coloneqq\operatorname{diag}(\mathbf y),\ N\coloneqq A^{\mathsf T}\), with physical indices increasing in the original explicit tableau. Put
\[
 \mathbf w\coloneqq Y\mathbf b,\quad
 \mathbf d\coloneqq2N\mathbf w-Y\mathbf w,\quad
 U\coloneqq\operatorname{span}\{\mathbf d,Y\mathbf d,Y^2\mathbf d\}.           \tag{2}
\]
Let \(S\) consist of the three distinct \(y_i\) for which \(d_i\ne0\). Members of \(U\) are precisely the rows obtained by multiplying the entries of \(\mathbf d\) by a scalar depending only on their label, with zero entries outside the support of \(\mathbf d\).

First, \(L_2=\operatorname{span}\{\mathbf d,Y\mathbf d\}\). Here is a short proof from the public sources. The [three-label cyclic theorem](../erk16-width25-eighth-nine-rank-seven-low-seeds-cyclic/README.md) gives \(L_4=U+\operatorname{span}\{\mathbf h,Y\mathbf h\}\); the class of \(\mathbf h\) modulo the clock-invariant \(U\) has nonzero components at at least seven distinct clocks. A row in \(L_2\) and its first two clock multiples lie in \(L_4\). Modulo \(U\), its affine polynomial coefficient on \(\mathbf h\), and both its clock multiples, must therefore agree with affine polynomials at those seven clocks. This forces its coefficient to vanish. Thus \(L_2\subseteq U\); equality with \(U\) would give \(\dim L_3\ge3+\lfloor(2+2)/2\rfloor=5\) by the same paid outgoing inequality, exceeding the [cap four](../erk16-width25-eighth-nine-backward-census/README.md). Two independent powers already lie in \(L_2\). In particular \(N\mathbf d,\,3N Y\mathbf w-Y^2\mathbf w\) belong to \(U\) by the [paid genuine primitive flag](../erk-native-paid-primitive-and-physical-reverse-port/RKPaidReversePrimitiveFlag.lean).

**How the contradiction will arise.** Suppose both additional rows in the theorem also belong to \(U\), as they must if \(\dim L_3=3\) since \(U\subseteq L_3\). The first two moments of the three signed incoming seed contributions are then fixed by the label and the local value of \(d_i\). They leave just one scalar freedom per physical site. The next three primitive equations will show by strict backward induction that the ordinary row \(\mathbf w\) can consequently use at most one clock in addition to \(S\).

**1. Subtract the physical value at the last site of each seed label.** For \(\alpha\in S\), let \(\mathbf d_\alpha\) keep only the entries of \(\mathbf d\) with that label, and write
\[
 j_\alpha\coloneqq\max\{i:y_i=\alpha,\ d_i\ne0\},\qquad
 k_\alpha\coloneqq w_{j_\alpha}/d_{j_\alpha},\qquad
 \boldsymbol\delta\coloneqq\mathbf w-\sum_{\alpha\in S} k_\alpha\mathbf d_\alpha,
 \quad g_{\alpha i}\coloneqq(N\mathbf d_\alpha)_i.                            \tag{3}
\]
The labels in decreasing physical order of \(j_\alpha\) will be called \(a,z,u\). Since \(N\mathbf d,N(Y\mathbf d)\in U\), the two numbers \(\sum_\alpha g_{\alpha i}\), \(\sum_\alpha\alpha g_{\alpha i}\) are \(d_i\) times fixed functions of \(y_i\). In particular they vanish at an offseed site.

We first verify that \(\delta_i=0\) for all \(i\ge j_u\). In this suffix only the seed labels \(a,z\) can contribute to the **incoming** sums at any row: a contribution reads a strictly larger physical index. Thus \(g_{ui}=0\), and the other two \(g_{\alpha i}\) are uniquely determined by their two moments. At a seed site their ratios to \(d_i\) depend only on the current label; at an offseed site both are zero. Proceed in decreasing index order. A first occurrence of a seed label is its defining site \(j_\alpha\), so \(\delta_i=0\) there by definition. At a repeat with nonzero current clock \(y_i=x\), the induction gives \((N\mathbf w)_i=k_a g_{ai}+k_z g_{zi}\). Its ratio to \(d_i\) is the same as at \(j_x\), where all earlier contributions in the reverse chronology also had zero \(\boldsymbol\delta\). Hence \(2N\mathbf w=Y\mathbf w+\mathbf d\) gives \(w_i=k_x d_i\). At an offseed site of nonzero clock, the zero incoming sum gives \(w_i=0\). At clock zero, \(w_i=0\) by definition, and \(k_0=0\) if zero is a seed label. This proves the suffix assertion and in particular that every incoming read of \(\boldsymbol\delta\) vanishes at all three defining sites.

**2. There is only one undetermined incoming scalar.** Choose a nonzero real triple \((v_\alpha)_{\alpha\in S}\) satisfying \(\sum v_\alpha=\sum\alpha v_\alpha=0\); these two independent equations have a one-dimensional kernel. Compare \(g_{\alpha i}\) at a seed site of label \(x\) with \(d_i g_{\alpha j_x}/d_{j_x}\), and at any offseed site with zero. The difference of these triples has both moments zero. Write it as \(\xi_i(v_\alpha)_{\alpha\in S}\). Put
\[
                        M_m\coloneqq\sum_{\alpha\in S} k_\alpha\alpha^m v_\alpha,
                                   \qquad m=0,1,2.                             \tag{4}
\]
Our hypotheses give the three exact primitive equations
\[
                 (m+2)N(Y^m\mathbf w)=Y^{m+1}\mathbf w+p_m(Y)\mathbf d,
                                   \qquad m=0,1,2,                              \tag{5}
\]
where \(p_0=1\) and the other two are polynomials on the three-point set \(S\). For a seed site \(i\), subtract from (5) the equation at \(j_x\) times \(d_i/d_{j_x}\); for an offseed site subtract zero. In the incoming terms expand \(\mathbf w\) by (3). At \(j_x\) none of the earlier-in-reverse entries of \(\boldsymbol\delta\) contributes, by step 1. The seed multipliers and reference terms cancel, giving at **every physical site**
\[
       \frac{y_i^{m+1}}{m+2}\,\delta_i
                  =\xi_i M_m + [N(Y^m\boldsymbol\delta)]_i,\qquad m=0,1,2.     \tag{6}
\]

**3. One new clock precludes a second.** If \(\boldsymbol\delta\ne0\), let \(r\) be the clock at its last nonzero physical site; \(r\ne0\) since \(\boldsymbol\delta\) vanishes at every zero clock. By strictness (6) there forces \((M_0,M_1,M_2)\) to be a nonzero multiple of \((r/2,r^2/3,r^3/4)\). Induct in decreasing physical index. If all previously encountered nonzero \(\delta\)-entries have clock \(r\), then their three incoming terms in (6) are \((N\boldsymbol\delta)_i(1,r,r^2)\). At a current nonzero entry of clock \(x\), the three row vectors below must therefore be dependent. But
\[
 \det\begin{pmatrix}
 r/2&r^2/3&r^3/4\\
 1&r&r^2\\
 x/2&x^2/3&x^3/4
 \end{pmatrix}=\frac{r^2x(x-r)^2}{24}.                                       \tag{7}
\]
Since \(x\ne0\), this forces \(x=r\), completing the induction.

Thus all nonzero \(\mathbf w\)-entries are on \(S\) and at most one further clock, whether or not \(\boldsymbol\delta=0\). Every nonzero ordinary weight is then on these clocks or zero, at most five distinct values in total. The square of the monic polynomial vanishing on those values has degree at most ten and strictly positive integral on \([0,1]\). Its quadrature sum is zero, contrary to the scalar order-sixteen conditions. This proves the claimed nonmembership. Since \(\dim U=3\), \(U\subseteq L_3\), and \(\dim L_3\le4\), (1) follows. The [backward count](../erk16-width25-eighth-nine-backward-census/README.md) then makes index three the unique place where \(\dim L_j-j\) rises from zero to one through index six.

The bundled Python replay verifies the polynomial determinant in (7) with exact rational coefficients. This is a written structural theorem, not an end-to-end Lean theorem.
