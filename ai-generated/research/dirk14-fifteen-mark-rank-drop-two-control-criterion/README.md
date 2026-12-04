# Two independent controls of the size-eight rank on the fifteen-mark forward family

The [saturated fifteen-mark exclusion](../dirk14-fifteen-mark-lobatto-four-measured-collision-exclusion/README.md) needs the actual size-eight space to have dimension sixteen. Here is a criterion for avoiding that premise on the primitive construction, together with proof that its two obstructions vary independently at the [actual order-thirteen example](../dirk14-fifteen-marks-four-measured-real-order-thirteen/README.md). **This does not prove that the two obstructions can be made zero simultaneously.**

Retain the hypotheses of that construction: fifteen distinct marked clocks on the quintic-over-linear curve \(f=P/Q\), four off-curve measured clocks \(0,s,m,1\), the initial six-row Lobatto block and the realized forward actions through size seven, including the canonical primitive on the three missing inputs of size seven. Assume \(Q\) is genuinely linear, none of the nine virtual quadrature weights is zero, and the stated early ranks hold. Write \(B\) for the monic polynomial of the six marked clocks among the first nine physical rows. Denote by \(h\) the hidden singleton. The known part of the size-eight space is
\[
  V^0=P_7(\mathbf c)+\mathbf f\odot P_4(\mathbf c)+\mathbb Rh .
\]
It has dimension fourteen: a relation restricts on the fifteen marked sites to \(Qp+Pq=0\) as a polynomial, hence \(p=PL,q=-QL\) with \(\deg L\le2\); vanishing at four off-curve measured sites forces \(L=0\). The three extensions of the early kernel supply the rest of \(V_8\), as in the construction; no products of two marks enter by size eight.

Each such input can be written \(E=p(\mathbf c)+q(C)\mathbf f+a h\), with \(\deg p\le6\), \(p(0)=p(s)=0\), and its first nine entries zero. At the virtual roots of \(P\), \(p\) takes the values prescribed by the corresponding quadratic parameter of the earlier construction. Its canonical extension \(W=AE\) has marked values \(BU/Q^2\) for a quartic \(U\), and virtual and measured target values \(Jp-\chi Jp(s)\), where \(Jp(x)=\int_0^xp\) and \(\chi(x)=xH(s)/(sH(x))\) on the virtual quadrature nodes. Here \(T=x(x-s)(x-m)(x-1)P\) is monic and \(H(z)=\int_0^1[T(x)-T(z)]/(x-z)\,dx\).

## Which primitives already lie in the fourteen known dimensions?

Let \(r\) be the root of \(Q\). Membership in \(V^0\) requires a scalar polynomial \(v\) of degree at most seven and a marked polynomial \(w\) of degree at most four. On all fifteen rough sites one needs \(BU=Q^2v+QPw\). The degrees are at most ten, so this is a polynomial identity, and \(U(r)=0\) since \(B(r)\ne0\). Conversely, after this first condition the only remaining requirement is that \(v\) interpolate the target \(Jp-\chi Jp(s)\) at the nine roots of \(T\): at the four measured clocks this is demanded physically, and at each \(P\)-root it is exactly the divisibility condition for \(w=(BU/Q-Qv)/P\). Its degree is then at most four. The hidden coordinate can be assigned freely by \(h\).

The degree-eight cardinal coefficient of \(Jp\) vanishes. That of \(\chi\) does **not** vanish, even if some nodes lie outside \([0,1]\) or some weights are negative. Let \(w_i=H(x_i)/T'(x_i)\) be the nine virtual weights. Apart from the nonzero factor \(H(s)/s\), the coefficient is
\[
  S=\sum_i\frac{x_i}{w_iT'(x_i)^2}.
\]
Delete the node zero; then \(S\) is the bottom-right entry of the inverse of the eight-by-eight moment matrix of the remaining nodes with weights \(x_iw_i\). Indeed the last coefficient of each eight-node cardinal polynomial is \(1/(T/x)'(x_i)=x_i/T'(x_i)\). The full determinant is nonzero by Vandermonde and the individual weights. Its top-left seven-by-seven minor is the positive Gram determinant of \(1,\ldots,x^6\) for \(x\,dx\): all required scalar moments through degree thirteen are exact. The cofactor formula proves the claim. Thus the second membership condition is \(Jp(s)=0\).

Equivalently, both conditions can be calculated on the six physical inlet clocks alone. Define on the three-dimensional kernel the pair of functionals
\[
 L(E)=Jp(s),\qquad M(E)=\sum_{B(x_i)=0}\frac{(Jp)(x_i)}{f_iB'(x_i)}.
\]
When \(L(E)=0\), the cardinal formula for \(U(r)\) at the five \(P\)-roots, using \(Q(x)=q_1(x-r)\), makes \(U(r)\) a nonzero constant times \(\sum_{P(\zeta)=0}Q(\zeta)(Jp)(\zeta)/[B(\zeta)P'(\zeta)]\). By summing residues of \(QJp/(BP)\), of degree small enough to have no residue at infinity, this equals \(-M(E)\). Consequently
\[
       \dim V_8=14+\operatorname{rank}(L,M).
\]
This is a first-nine-row criterion on the indicated canonical primitive family, not a rank formula on arbitrary DIRK matrices.

## The two minors really can vary independently

Use the input basis \(q_j=(x-s)x^j\) for \(j=0,1,2\). Then \(p_j=x(x-s)v_j\), where the quartic \(v_j\) takes values \(-f_i x_i^{j-1}\) at the other five early marked clocks (excluding the marked \(s\)). Form the two residuals \(M_jL_0-M_0L_j\), \(j=1,2\); \(L_0\ne0\) at the seed and near it. The forward equations in the six unknowns \((s,m,c_7/s,c_8/s,c_9,c_{10})\) are: the third inlet mark after interpolation at the first two; the original eighth-stage determinant; and the two tenth-stage primitive proportionalities. These four equations vanish at the certified seed. The derivative minor in \((m,c_8/s,c_9,c_{10})\) is in \((1.03211,1.03213)10^{-11}\); the implicit function theorem leaves precisely \((s,c_7/s)\) as the two local parameters for these four equations.

For transparency, the code differentiates the monic orthogonality solve for \(P\), the inlet solve for \(Q\), and the canonical primitive directly. The last is computed without differentiating polynomial roots: modulo \(P\), the unique cubic-or-quartic representative \(U\) of degree at most four solves
\[
     BHU\equiv Q^2\bigl(HJp-xH(s)Jp(s)/s\bigr)\pmod P.
\]
At a fresh tenth stage the two rank-one conditions are \(U_j(c_{10})E_0(c_{10})-U_0(c_{10})E_j(c_{10})=0\), after canceling the common nonzero marked factor. Taking the Schur complement of the forward derivative gives the Jacobian of the two rank residuals on their exact solution family:
\[
  \begin{pmatrix}20.5850&4.4924\\6.7039&1.0832\end{pmatrix}
  \quad\hbox{(rounded)},\qquad -7.81938<\det<-7.81936 .
\]
Thus both deficiencies are independently adjustable in a neighborhood; the rank-15 target itself is **not** asserted to be in that neighborhood. This is not an order-fourteen result. Run `python -B replay.py` with python-flint and the adjacent pinned research prerequisites. No Lean verification is claimed.
