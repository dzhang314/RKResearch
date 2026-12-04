# A low-degree scalar primitive excludes the close two-calibration case

Let a real strictly explicit 25-stage tableau satisfy the rooted order conditions through order sixteen. Assume \(f_8=9\), zero first reverse seed, \(\dim L_6=7\), and exactly three numerical clocks on the support of its quadratic seed. Write
\[
 \begin{gathered}
 Y\coloneqq\operatorname{diag}(\mathbf1-A\mathbf1),\quad N\coloneqq A^{\mathsf T},
 \quad \mathbf w\coloneqq Y\mathbf b,\quad \mathbf d\coloneqq2N\mathbf w-Y\mathbf w,\\
 U\coloneqq\operatorname{span}(\mathbf d,Y\mathbf d,Y^2\mathbf d).
 \end{gathered}                                                               \tag{1}
\]
Assume the **fourth scalar primitive** \(4N(Y^2\mathbf w)-Y^3\mathbf w\) belongs to \(U\). In particular, this is the transport case where the fourth primitive does not itself contribute to the new line in \(L_3/U\). No premise about the first head's location is required.

Let the seed label set be \(S=\{\alpha:y_i=\alpha,\ d_i\ne0\}\). For each \(\alpha\in S\), let \(\mathbf d_\alpha\) be the column supported on that physical seed fibre, and \(j_\alpha\) the last such physical index. Calibrate
\[
    k_\alpha\coloneqq w_{j_\alpha}/d_{j_\alpha},\qquad
    \boldsymbol\delta\coloneqq\mathbf w-\sum_{\alpha\in S} k_\alpha\mathbf d_\alpha.
                                                                                \tag{2}
\]
Only the values of the output at the **last seed sites** enter these three constants. In particular \(k_0=0\) if zero is a seed clock; it is not assumed that this has no other physical sites.

**Theorem.** For every nonzero polynomial \(P\) of degree at most two such that \(k_\alpha P(\alpha)\) is constant on \(S\), write
\[
             P(X)=\sum_{m=0}^2 p_m X^m,\qquad
             Q(X)\coloneqq \sum_{m=0}^2\frac{p_m}{m+2}X^m.                    \tag{3}
\]
Then \(Q\) has a nonzero real root which is **not** a root of \(P\). In particular at least two \(k_\alpha\) are nonzero. If exactly two are nonzero, say at \(\alpha,\beta\), their ratio cannot satisfy
\[
                                   \frac12\le\frac{\beta}{\alpha}\le2.         \tag{4}
\]
This includes both endpoints, despite the double real roots there.

## The original primitive residual is controlled by its physical references

The [affine identities](../erk16-width25-eighth-nine-three-quadratic-labels-physical-affine/README.md) give \(N\mathbf d\in U\) and \(3N(Y\mathbf w)-Y^2\mathbf w\in U\). The corresponding first equation \(2N\mathbf w-Y\mathbf w=\mathbf d\) is the definition, and the fourth scalar residual is in \(U\) by hypothesis. Combining these three actual equalities with coefficients \(p_m/(m+2)\) shows
\[
                              N(P(Y)\mathbf w)-YQ(Y)\mathbf w\in U .
\]
If \(k_\alpha P(\alpha)=k\) on the seed labels then \(P(Y)\mathbf w=P(Y)\boldsymbol\delta+k\mathbf d\). As \(N\mathbf d\in U\) and \(U\) is \(Y\)-invariant, we obtain on the **actual original stages**
\[
                              N(P(Y)\boldsymbol\delta)-YQ(Y)\boldsymbol\delta\in U .
                                                                                \tag{5}
\]

Each \(\mathbf d_\alpha\) lies in \(U\subseteq L_3\) and has zero total mass. It therefore has zero moments of every scalar clock polynomial. Thus
\(\sum_i y_i^j\delta_i=1/(j+2)\) for \(0\le j\le14\) by the scalar rooted conditions. Moreover \(\delta_i=0\) at every zero clock and \(\delta_{j_\alpha}=0\) at each reference.

Suppose every nonzero root of \(Q\) is a root of \(P\). Starting from the last physical row, prove that \(\delta_i\ne0\) only at nonzero \(Q\)-roots. Assume this assertion is already true at all sites strictly after \(i\). By the supposition \(P(Y)\boldsymbol\delta\) is zero on those sites, so strictness makes \(N(P(Y)\boldsymbol\delta)_i=0\). The row in (5) is supported on the seed sites; if \(i\) is not one, its \(i\) entry is zero. If \(i\) belongs to the seed fibre of \(\alpha\), use its reference \(j_\alpha\ge i\). At that reference \(\delta_{j_\alpha}=0\), and all incoming \(P(Y)\boldsymbol\delta\)-entries vanish since they lie strictly after \(j_\alpha\) and hence after \(i\). Thus the row in (5) is zero at \(j_\alpha\). As its restriction to this fibre is a single multiple of \(\mathbf d_\alpha\) and \(d_{j_\alpha}\ne0\), it is zero at \(i\) also. Consequently \(y_i Q(y_i)\delta_i=0\), proving the induction, including repeated physical clocks.

The moment functional of \(\boldsymbol\delta\) is integration against \(X\,dX\) on \([0,1]\) through degree fourteen. It cannot be supported on the at most two nonzero real roots of \(Q\): the square of their monic vanishing polynomial has degree at most four and strictly positive integral against \(X\,dX\), but would have zero numerical moment. This proves the first assertion. No assumption about the signs of the individual weights entered.

## Apply the primitive test to one and two calibrated labels

The last seed clock is nonzero and its \(k_\alpha=-1/\alpha\) by strict backwards order, so at least one calibration is nonzero. If it is the only one, at label \(\alpha\ne0\), take \(P(X)=(X-\alpha)^2\). In (3) the discriminant of \(Q=X^2/4-2\alpha X/3+\alpha^2/2\) is \(-\alpha^2/18<0\), contrary to the theorem.

For exactly two nonzero values at \(\alpha,\beta\) take \(P(X)=(X-\alpha)(X-\beta)\); both labels are nonzero. The discriminant of \(Q=X^2/4-(\alpha+\beta)X/3+\alpha\beta/2\) is \((2\alpha-\beta)(\alpha-2\beta)/18\). It is negative at an interior ratio in (4), and at an endpoint its unique real root is respectively \(\alpha\) or \(\beta\), a root of \(P\). Both cases are forbidden. In the remaining all-three-nonzero arm a quadratic to test is the interpolation polynomial with \(P(\alpha)=1/k_\alpha\); the theorem gives a necessary condition, not a closure of that arm.

This is a written real exclusion of the stated calibrated configurations; it does not exclude two separated labels, three active calibrations, or a nonzero fourth-primitive component on the transport line.
