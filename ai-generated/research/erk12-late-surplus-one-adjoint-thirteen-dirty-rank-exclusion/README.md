# All sixth-grade features are constant on the purely dirty thirteen-clock fibre

**Theorem.** In the [remaining thirteen-clock minimal-donor chart](../erk12-late-surplus-one-adjoint-thirteen-solitary-mixed-exclusion/README.md), the local feature dimension on the purely dirty stage-two abscissa \(f\) is one. Both dimensions in excess of the thirteen numerical labels must occur among clean stages. This does not rule out all thirteen-clock tableaux.

Suppose the dirty fibre has dimension at least two. The first two distinct nonzero clean clocks are \(s,e=2s\), and \(e\) has a repeated clean cubic value different from its first one. There are just two dimensions in excess of the number of numerical labels. Thus \(f,e\) each have dimension two and all other fibres have dimension one. Since \(f\) is purely dirty, it is neither fixed nor Gaussian. The fixed-rank argument excludes a fixed \(e\): a two-dimensional clean fixed fibre would already require a truthful row with only two nonzero clean predecessor labels. Thus every nonzero fixed row is individually truthful. Throughout, use the normalized \(L,Z,\mathbf v,\mathbf H=LZ\mathbf v,\boldsymbol\chi=\mathbf H+4\mathbf v/3\), with the notation \(P,B,K,J,D_0\) from the [single-Gaussian proof](../erk12-late-surplus-one-adjoint-solitary-single-gauss-prefix/README.md).

## Five nonfixed clean labels force a known clean prefix

There are twelve clean numerical labels: seven fixed and five nonfixed. The cubic vanishes on dirty and fixed stages and is active on at least four distinct abscissae. If \(e\) were Gaussian, the three marked cubic transfers at the Gaussian nodes would vanish separately by Vandermonde. The two other Gaussian nodes would be pointwise inactive, leaving at most three potentially active clean abscissae. Thus \(e\) is not Gaussian. All four cubic transfers at \(e\) and the three Gaussian nodes are nonzero and satisfy the usual barycentric law. This argument uses no fifth-grade donor moment on the dirty fibre.

The initial clean scalar equations and true quartic identity in the [first-four packet](../erk12-late-surplus-one-adjoint-solitary-offgauss-four-clean/README.md) depend only on \(v=0\) on dirty predecessors and their known scalar incoming sums; they do **not** require \(H=0\) on dirty predecessors. On clean stages only \(e\) is exceptional. Therefore on the first four nonzero clean labels \((z-2)v=B(z)\), with all four cubic-active and hence nonfixed. Of the five nonfixed clean labels, the Gaussian triple and \(e\) leave just one other site. Consequently at least two of the initial four are Gaussian. The signed square comparison in the same packet forces exactly the two extremes, \(e=4t/5,\ s=2t/5\). The normalized clean order begins \(1,2,a,c\) up to swapping \(a,c\), with
\[
                   a,c=(5\mp\sqrt{15})/4,\qquad b=5/4
\]
the remaining midpoint. No positive fixed row can occur before \(b\): its incoming scalar quadrature of \(B\) would equal its vanishing marked moment of \((Z-2I)\mathbf v\), contrary to the nonzero integral of \(B\). Dirty cubic values vanish and the fixed row's total dirty incoming weight is zero. Nor is any other nonfixed clean site available.

On \(1,2,a,c\) the fifth-grade value is \(\chi=K(z)\) (including both cubic classes at 2). The cubic transfer law determines \(v_b=25/256\). On the first \(b\)-row all clean predecessors are aligned, so
\[
             \chi_b=J(b)+D_0(b)v_b=4825/12288,\qquad
             \Delta_b=(b-2)v_b-B(b)=-75/256 .                       \tag{1}
\]
We do **not** set the donor's mean \(\chi\) over its Gaussian nodes to zero: its transfers on different dirty stages need not annihilate their varying \(\chi\)-values.

## A nonzero dirty fifth-grade value must intervene before every positive fixed row

At dirty stages \(v=0\) and \(d=-f^2/2\). Grade six is spanned on defects by \(d,\mathbf v\mathcal P_3(Z),\mathbf H\mathcal P_1(Z)\). Here \(\mathbf H\) is a fifth-grade complement because its values at the first two different cubic reads at 2 have nonzero affine intercept. Therefore local dimension two on \(f\) forces some \(H_i\ne0\) there, since strictness gives \(H_2=0\).

For any dirty target, the sums on clean predecessors of \(z,z^2,z^3\) are zero: subtract the stage-two row with the same \(d\), the same clock and zero \(v\), and use the grade-two through grade-four discrepancies \(d,\mathbf v\mathcal P_1(Z)\). The total dirty incoming coefficient is zero since \(v_i=0\). Similarly the quartic discrepancy belongs to \(\mathbb R\mathbf d+\mathbf v\mathcal P_2(Z)+\mathbb R\mathbf H\), with \(H\)-coefficient \(4/5\) already fixed by the actual two earliest clean cubic classes at 2. Hence the dirty row's clean incoming fourth moment is \(4H_i/5\). When earlier clean nodes are aligned, \(H_i\) is the clean incoming moment of \((z-2)v=B(z)\), using \(L\mathbf v=(I-Z)\mathbf v\); thus \(H_i=H_i/5=0\). No nonzero dirty \(H\)-value can precede \(b\).

If the first positive fixed row had no preceding dirty stage with nonzero \(H\), its clean predecessors would satisfy \((z-2)v=B(z)\) and \(\chi=K(z)\) except at the lone midpoint \(b\). Their values there satisfy (1). Every preceding dirty stage has \(\chi=0\), and its total scalar coefficient in the fixed row is zero. Therefore the [cubic field-degree obstruction](../erk12-late-surplus-one-adjoint-solitary-single-gauss-prefix/README.md) applies with matching label \(b\): the three original moments force the Gaussian/fixed ratio to have degree three in a field of degree dividing eight. This is impossible. Consequently an actual dirty stage with \(H_i\ne0\) occurs after \(b\) but before the first positive fixed stage. Fix the first such stage \(i\).

## The same original vector would have incompatible slopes at the dirty stages

Consider \(Y=LZ(Z-2I)\mathbf v-2\mathbf v/3\), a true sixth-grade vector constant on the clean exceptional fibre. The sixth-grade decomposition therefore gives on the original tableau
\[
                   Y=k\mathbf d+(Z-2I)\mathbf v\,Q(Z)
                                  +\boldsymbol\chi\,D(Z),
                       \qquad \deg Q\le2,\quad\deg D\le1 ,
\]
with componentwise multiplication understood. The values on the five clean clocks \(1,2,a,c,b\) determine \(Q,D\) uniquely: their evaluation matrix in the bases \(1,z,z^2\) and \(1,z\) has determinant \(1903125\sqrt{15}/68719476736\) with \(a<c\). To evaluate the input on those five first occurrences, interpolate on the earlier aligned labels by the quartic
\[
      S(X)=XB(X)-X(X-1)(X-2)(X-a)(X-c)/4 .
\]
This agrees with \(z(z-2)v\) on their clean predecessors; the input vanishes on dirty stages. The four original clean moments give **exactly \(Q=2,\ D=1\)**. This agreement uses (1), not any assumed dirty output. In particular \(Y_i-Y_2=H_i\).

At the dirty stage \(i\), let \(\lambda\) be the incoming total at the midpoint \(b\). From its first four clean moments, the incoming sum of \(B\) is \(H_i/5\). The marked sum is \(H_i\), so \(\lambda\Delta_b=4H_i/5\). All other earlier clean input values still agree with \(S\); the midpoint contributes its difference \(b(b-2)v_b-S(b)\). Therefore the original tableau instead gives
\[
   Y_i-Y_2=\frac45\left([X^4]S+
                 \frac{b(b-2)v_b-S(b)}{\Delta_b}\right)H_i
           =\frac{23}{20}H_i .
\]
Here \(Y_2=0\). This contradicts \(H_i\ne0\). Both possible orders of the two outer Gaussian clocks are covered because their grouped formulas and interpolation are symmetric.

Run the shared verifier and 'python3 check.py | diff -u check.expected.txt -' with SymPy. This is an exact original-tableau exclusion of one local rank allocation, not a global lower bound.
