# All four cubic-active clean clocks precede the inactive clocks on the Gaussian branch

**Theorem.** Retain the hypotheses of the [fourteen-clock solitary theorem](../erk12-late-surplus-one-adjoint-solitary-fixed-rank/README.md) and suppose that the doubled second clean clock \(e=2s\) belongs to the minimal donor's Gauss triple. In chronological order the first four distinct nonzero clean clocks are precisely the four labels with a nonzero cubic-defect entry: \(s,2s,x,y\). Both the first positive fixed stage and the first stage at either other Gaussian node occur *after all four*. At the first nonzero clean clock outside these four, there is nonzero grouped incoming transfer from \(y\). This is a restriction on actual stage chronology, not an exclusion of every such tableau.

Write \(f=c_2\), normalize numerical clocks by \(s\) and let \(Z=C/s,\ L=A/s\). Normalize the cubic defect and the fifth-grade vector by
\[
 \mathbf v\coloneqq (A\mathbf d)/(fs^2),\qquad
 \mathbf H\coloneqq LZ\mathbf v.
\]
The earlier theorem shows \(L\mathbf v=(I-Z)\mathbf v\). The first normalized clean values at \(1,2\) are \(-1/4,1\), and the only two values ever taken by \(\mathbf v\) on the exceptional fibre 2 are \(1,0\). At the first zero-value stage on 2 the actual grouped polynomial quadrature is Simpson's rule, and \(H_i=1/3\).

## The first new clock and the quartic discrepancy

Before a third normalized nonzero clean clock occurs, the clean predecessor labels are \(0,1,2\). The cubic polynomial with those roots vanishes on every clean predecessor. At a dirty predecessor its value is a single fixed constant, since every dirty stage has clock \(f\). Apply the original scalar moment identities (2) and (6) of the [repeated-clock proof](../erk12-late-surplus-one-adjoint-two-gauss-exclusion/README.md). In its units \(c_2=1\), substituting \(e=2s\) makes the coefficient of the cubic defect equal \(-s(z-2s)\), while the primitive of \(X(X-s)(X-2s)\) is \(z^2(z-2s)^2/4\). After converting to the present units, the first stage of the third nonzero clean label \(X\) has
\[
                         v_X=X^2(X-2)/4.                               \tag{1}
\]
It is nonzero. All clean stages at this label share this value because 2 is the only fibre with more than one local feature dimension.

Put \(B(Z)=Z^2(Z-2)^2/4\). On the clean origin, the first clean label 1, both classes at 2, and the third label \(X\), one has \((Z-2)v=B(Z)\). Consider an inactive clean row \(i\) at normalized clock \(z\): thus \(d_i=v_i=0\). Its scalar polynomial moments through degree three are exact, since \(F_4=\langle\mathbf d,\mathbf v,Z\mathbf v\rangle\). Its total incoming coefficient on the dirty part is zero, because \(A\mathbf d=0\) on this row and the dirty value of \(\mathbf d\) is a nonzero constant. Thus any polynomial-weighted contributions from dirty sites cancel.

The scalar quartic discrepancy on **every** such row is
\[
        (L(Z^4\mathbf1))_i-z^5/5=(4/5)H_i.                            \tag{2}
\]
Indeed this discrepancy belongs to \(F_5=\mathbb R\mathbf d+\mathbf v\mathcal P_2(Z)+\mathbb R\mathbf H\). Only the last summand is nonzero on the zero-cubic Simpson row; there the discrepancy is \(2(4+16)/6-32/5=4/15\), while \(H_i=1/3\), fixing the same multiplier for all rows. If all preceding clean stages obey \((Z-2)v=B(Z)\), then
\[
 \begin{split}
  H_i&=(L(Z-2I)\mathbf v)_i=(LB(Z)\mathbf1)_i\\
     &=\int_0^z B(a)\,da+H_i/5,\\
  H_i&=z^3(3z^2-15z+20)/48.                                           \tag{3}
 \end{split}
\]
The first identity uses \(L\mathbf v=0\) on this row. In the second line only the quartic term of \(B\) can have an error, and (2) gives that error. On a nonzero fixed row \(H_i=0\), whereas the integral of \(B\) over \([0,z]\) is nonzero.

## The other Gaussian sites do not have the predicted fifth-grade value

At a Gaussian node \(g\ne e\), the scalar fibre is constant. Its normalized clock is \(z=2g/e\). The [effective Gaussian pole](../erk12-late-surplus-one-adjoint-solitary-fixed-rank/README.md) \(r\) gives its actual value
\[
                H_g=\frac{F(g)(e-r)}{3F(e)(g-r)},
\]
where \(F\) is the fixed polynomial marker. The midpoint donor was excluded and the pole must solve the earlier quadratic. The replay takes all four remaining algebraic donor nodes, all three choices of \(e\), and both other Gauss sites \(g\). In every one of the 24 cases the quadratic and the linear polynomial obtained by inserting (3) in the displayed identity have gcd one at the compatible place over \(10,000,019\). The quadratic retains degree two, all denominators in \(z\) are units there, and the linear coefficient need not be divided out. Thus no characteristic-zero pole gives the predicted value at any inactive Gaussian site.

Every clean stage outside the four active nonzero labels is fixed or one of these inactive Gaussian sites. The first such stage away from the origin contradicts (3) unless an earlier clean row fails \((Z-2)v=B(Z)\). All occurrences at \(0,1,2,X\) satisfy it, including the second cubic-value class on 2. Therefore the fourth active label \(Y\) must already have appeared, and its constant cubic value must fail the equality. Before this first inactive stage, this is the only possible source of failure. Subtract the second line of (3) from the actual stage sum: the residual is
\[
 (4/5)H_i-\int_0^z B(a)\,da
    =[(Y-2)v_Y-B(Y)]\sum_{j<i:\,c_j/s=Y}a_{ij}/s .
\]
The left side is nonzero by the fixed or Gaussian argument just given. Both factors on the right, including the grouped original coefficient, are therefore nonzero. Repeated physical stages, invisible cancelling scalar pools, and the early clean stages sharing clock 2 were retained throughout.

Run the shared input verifier and `python3 check.py | diff -u check.expected.txt -` using SymPy and python-flint. No unrestricted stage-count or Lean claim is made.
