# All-live visible quadratic defects force a visible fourth fit

Let a real strictly explicit 25-stage Runge–Kutta tableau satisfy the rooted order conditions through order sixteen. Assume eighth pure rank nine, zero first reverse seed, \(\dim L_6=7\), and three numerical labels on the nonzero quadratic reverse seed \(\mathbf d\). Suppose every \(b_i\ne0\) and the forward quadratic defect \(\mathbf q\coloneqq2A\mathbf c-\mathbf c^{\odot2}\), \(\mathbf c\coloneqq A\mathbf1\), has \(\mathbf b\odot\mathbf q\ne0\). Then
\[
                                  \mathbf b\odot F_4=L_3 .
\]
This covers six or seven physical seed sites. In particular it supplies the complementary all-live case to the visible-fourth seven-site exclusion.

## Earn the actual forward hypotheses

Put \(C\coloneqq\operatorname{diag}(\mathbf c),\ Y\coloneqq I-C\), and \(U\coloneqq\operatorname{span}(\mathbf d,Y\mathbf d,Y^2\mathbf d)\). By the [exact full-space ranks](../erk16-width25-eighth-nine-three-quadratic-labels-full-trace/README.md), \(\mathbf b\odot\mathbf q=\gamma\mathbf d\) for \(\gamma\ne0\), and \(\mathbf b\odot F_4\subseteq L_3\). Multiplying the true pure columns \(\mathbf q,C\mathbf q,C^2\mathbf q\in F_4\) by \(\mathbf b\) shows that \(U\subseteq \mathbf b\odot F_4\). Since \(L_3/U\) has dimension one by the [third-rank theorem](../erk16-width25-eighth-nine-three-quadratic-labels-third-rank-excess/README.md), the only alternative is \(\mathbf b\odot F_4=U\). Coordinatewise division by all the nonzero \(b_i\) would give
\[
 F_4=V\coloneqq\operatorname{span}(\mathbf q,C\mathbf q,C^2\mathbf q).
\]
The column \(\mathbf q\) then has exactly the physical seed support and exactly three distinct **forward** clock labels. The space \(V\) is the space of its separate fibre multiples, by interpolation on those three labels. The true unary advances \(A\mathbf q,A(C\mathbf q)\) belong to \(V\) (their grades are three and four). The genuine scalar defects \(3A(C\mathbf c)-C^2\mathbf c\) and \(4A(C^2\mathbf c)-C^3\mathbf c\) also belong to \(V\) at grades three and four. Thus for some polynomials \(P_m\) there are the original relations
\[
        (m+2)A(C^m\mathbf c)=C^{m+1}\mathbf c+P_m(C)\mathbf q ,
                                      \qquad 0\le m\le2.                       \tag{1}
\]
For \(m=0\) this is the definition of \(\mathbf q\). The input \(\mathbf c\) vanishes at every clock zero. No assertion about an adjoint tableau has been made.

## Re-calibrate in increasing physical order

For each of the three forward seed labels \(\alpha\), let \(\mathbf q_\alpha\) keep just the part of \(\mathbf q\) on that fibre, and let \(i_\alpha\) be its **first** nonzero physical site. Define
\[
 k_\alpha\coloneqq c_{i_\alpha}/q_{i_\alpha},\qquad
 \boldsymbol\delta\coloneqq\mathbf c-\sum_\alpha k_\alpha\mathbf q_\alpha,\qquad
 g_{\alpha i}\coloneqq (A\mathbf q_\alpha)_i.                                  \tag{2}
\]
In particular \(\delta_i=0\) whenever \(c_i=0\), and \(\delta_{i_\alpha}=0\). The zeroth and first clock moments \(\sum g_{\alpha i}\), \(\sum\alpha g_{\alpha i}\) are \(q_i\) times fixed functions of the label at the current site, since \(A\mathbf q,A(C\mathbf q)\in V\).

Up to and including the last first-occurrence index \(i_*=\max i_\alpha\), incoming seed contributions can come only from the two earlier-starting labels, by strictness. Their two independent numerical moments therefore determine the individual contributions. At a seed site of label \(x\) these incoming values are \(q_i\) times fixed coefficients for that label, and offseed they are zero. Induct in increasing physical order through \(i_*\). At each first occurrence \(\boldsymbol\delta\) is zero by calibration; at a repeat of nonzero clock compare the now known incoming coefficients with the reference at \(i_x\), where all earlier \(\boldsymbol\delta\) also vanishes, and use (1) with \(m=0\). The ratio of \((A\mathbf c)_i\) to \(q_i\) is the same as at \(i_x\), so \(c_i=k_x q_i\). At an offseed nonzero clock the incoming sum is zero by the same two-moment determination, again forcing \(\delta_i=0\) by (1). At clock zero it already holds. Thus \(\boldsymbol\delta=0\) through \(i_*\), so no reference site has an incoming \(\boldsymbol\delta\)-read.

At an arbitrary seed site \(i\) of label \(x\), subtract the triple \((q_i/q_{i_x})g_{\alpha i_x}\) from its incoming values; offseed subtract zero. The difference has zero zeroth and first clock moments. Fix any nonzero vector \((v_\alpha)_\alpha\) in the one-dimensional kernel of those two moments, so this difference is \(\xi_i(v_\alpha)_\alpha\) for some scalar \(\xi_i\). Put \(M_m\coloneqq\sum_\alpha k_\alpha\alpha^m v_\alpha\). In (1) subtract the same references; the seed parts cancel, and all reference \(\boldsymbol\delta\)-reads are zero by the previous induction. Thus
\[
             \frac{c_i^{m+1}}{m+2}\delta_i
                           =\xi_i M_m+[A(C^m\boldsymbol\delta)]_i,
                                      \qquad m=0,1,2                          \tag{3}
\]
on the actual original stages.

If \(\boldsymbol\delta\ne0\), at its first nonzero physical site the clock \(r\ne0\), and (3) with no incoming \(\boldsymbol\delta\) makes \((M_0,M_1,M_2)\) a nonzero multiple of \((r/2,r^2/3,r^3/4)\). If at a later stage all earlier nonzero \(\boldsymbol\delta\) is on clock \(r\), the three incoming terms are one scalar times \((1,r,r^2)\). At a nonzero current \(\delta_i\) of clock \(x\), the determinant from (3) is
\[
 \det\begin{pmatrix}
     r/2&r^2/3&r^3/4\\1&r&r^2\\x/2&x^2/3&x^3/4
     \end{pmatrix} = \frac{r^2x(x-r)^2}{24}=0.
\]
This is the same exact coefficient identity checked in the third-rank packet, but its causal inputs here are the forward \(A,C,\mathbf c,\mathbf q\). Since \(r,x\ne0\), it gives \(x=r\) and closes the induction. Now (2) shows that every actual forward clock is one of the three seed labels, the possible additional label \(r\), or zero. The square of their vanishing polynomial has degree at most ten, strictly positive integral, and zero numerical moment, contradicting ordinary scalar order sixteen. Thus the invisible fourth fit is impossible.

This written theorem does not apply when any ordinary output weight is zero, and does not claim an unconditional increase in stage count.
