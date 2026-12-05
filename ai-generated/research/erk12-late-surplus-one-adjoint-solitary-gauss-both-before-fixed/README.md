# Both other Gaussian stages precede every nonzero fixed clock

**Theorem.** In the [fourteen-clock solitary Gaussian-exception chart](../erk12-late-surplus-one-adjoint-solitary-gauss-first-inactive/README.md), the first six distinct nonzero clean abscissae are all six nonfixed clean abscissae. The first four are cubic-active, the fifth and sixth are the other two Gauss sites of the minimal donor, and **no nonzero fixed stage can intervene**. Indeed the first nine physical stages must have the exact status/order below, while the last ten must be occupied by the six nonzero fixed compensated scores and the four different adjoint pivots. This does not itself exclude the whole chart.

Use the previous units, with exceptional Gaussian \(e=2s\), normalized tableau \(L=A/s\), and normalized distinct clean labels \(1,2,x,y\) in the first four positions. The first inactive nonzero clean label is known to be another Gaussian site. Denote its normalized clock by \(b\) and its known fifth-defect value by \(H_b\). Both the label and the value matter: \(H_b\) depends on the root of the previously established quadratic pole equation. Suppose a normalized positive fixed clock \(z\) appears before the third Gaussian site. Take its **first** occurrence; its possible nonzero clean predecessors are \(1,2,x,y,b\). Earlier repeats are unrestricted.

Retain \(Q(X)=X(X-1)(X-2),\ B(X)=X^2(X-2)^2/4\), and the polynomial
\[
       R(X)\coloneqq B(X)+(kX-\ell)Q(X),\qquad \ell=kx,\quad k\ne0 .
\]
It matches \((Z-2I)\mathbf v\) on all four active clean labels and the origin. The cubic vector \(\mathbf v\) vanishes at inactive sites; its scalar transfer from the dirty fibre cancels on each inactive row. The preceding proof gives the scalar quartic discrepancy \(4H_b/5\) at the stage \(b\). The leading coefficient of \(R\) is \(1/4+k\). Thus the first inactive row, which has no previous \(b\), forces
\[
     I_b(R)+(1/4+k)(4H_b/5)=H_b,\qquad
     I_j(P)\coloneqq\int_0^jP(X)\,dX.                                \tag{1}
\]

At the fixed row \(z\), let \(q\) be the grouped incoming coefficient in \(L\) at \(b\). The row is individually truthful through grade six. Since \(R\) and \(XR\) agree with scalar-model-zero inputs except at the new site \(b\),
\[
           I_z(R)=qR(b),\qquad I_z(XR)=qbR(b).                       \tag{2}
\]
Consequently \(I_z((X-b)R)=0\). This and (1) are linear equations in \(k,\ell\), with coefficients prescribed solely by \(b,z,H_b\). In every assignment their determinant is nonzero. We recover \(x=\ell/k\) and \(q=I_z(R)/R(b)\), with \(kR(b)\ne0\) checked on every pole. The moment of the fifth-degree polynomial vanishing on the five earlier active/origin nodes now gives
\[
 I_z\big(Q(X)(X-x)(X-y)\big)=qQ(b)(b-x)(b-y).                       \tag{3}
\]
Its coefficient on \(y\) is nonzero in all cases. Thus \(y\), its cubic defect \(v_y=R(y)/(y-2)\), and the prior fifth-grade values \(H_x,H_y\) are recovered using the original rows by the formulas in the [fixed-first proof](../erk12-late-surplus-one-adjoint-solitary-gauss-first-inactive/README.md). No undetermined dirty clock or tableau coefficient is fitted.

The six clean predecessor nodes \(0,1,2,x,y,b\) are distinct. Polynomial moments up to degree five determine their grouped coefficients uniquely. The recovered coefficient on \(b\) agrees with \(q\) in every case; (3) is the moment enforcing that agreement. The values of the fifth-grade vector \(\mathbf H+4\mathbf v/3\) are already known at all six, including both indistinguishable values of this combination on the exceptional fibre. It has zero scalar model, and its extension must vanish on the truthful fixed row. Its grouped scalar sum does **not** vanish for any of the \(4\cdot3\cdot2\cdot6=144\) assignments of the nonmidpoint donor, exceptional Gaussian, first other Gaussian, and candidate nonzero fixed clock.

For the characteristic-zero conclusion, the true pole satisfies a quadratic over the fixed splitting field whose leading coefficient is a unit at the place over \(10,000,019\). Its two roots remain distinct there. The verifier uses **every irreducible factor** of the reduction, not just degree-one roots. All denominators in (1)–(3), every needed node difference, the original moment systems and the final nonzero coordinate are units on every such factor. Thus none of the actual characteristic-zero candidates is lost, even when its pole is not in the base number field. In degree-weighted counting all 288 candidates are covered.

Finally count actual physical indices. Before a positive fixed stage there must now be an initial clean zero, the dirty stage-two clock, six distinct nonzero clean clocks, and a second clean stage at the exceptional clock before the third nonzero clean clock. This costs at least nine physical positions. The last compensated occurrence at each of the six nonzero fixed labels is therefore at forward stage ten or later, i.e. within the first ten **reverse** positions. The [original adjoint chronology](../erk12-late-surplus-one-adjoint-neutral-order-six-prefix/README.md) places its four distinct zero-compensated pivots (the first second-adjoint pivot and the three localized third-adjoint pivots) before the score at the second distinct nonzero reflected interior. Thus all ten prescribed stages are inside those ten reverse positions, disjointly and with equality. No additional early forward repeats are possible. The original forward prefix is consequently
\[
       0,\ f,\ s,\ (2s)_{\!v=1},\ (2s)_{\!v=0},\ sx,\ sy,\ sb,\ sc,
\]
where \(f=c_2\) is dirty, and \(sb,sc\) are the other two Gaussian nodes in either order. This does not assert an order for the last ten stages beyond the already established pivots and scores.

Run the shared verifier and `python3 check.py | diff -u check.expected.txt -` with SymPy and python-flint. This is an original-tableau chronological exclusion with exact arithmetic, not a Lean theorem or a change in the 19–20 stage interval.
