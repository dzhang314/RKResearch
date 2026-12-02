# The invariant two-clock terminal-pair chart has no nonunit solution

**Scope.** Work over a characteristic-zero field with a strictly explicit, ordinary order-twelve tableau of literal width eighteen. The numerical grades \(E_j\) use rooted trees of size at most \(j+1\), and the pure normalized defect grades are \(F_j\). Assume minimum pure rank \(\dim F_6=6\), the nonzero first residual is not a clock eigenrow, its original second adjoint space \(\operatorname{Ann}(E_9)\) is clock invariant, and the terminal is nonunit after the previously separated same-width unit-alignment alternatives. This proof excludes the remaining exact physical two-pair chart with its later copies at stages 17 and 18. It does not assert another numerical bound, exhaust other width-eighteen charts, or certify the entire branch in Lean.

## 1. Objective: find two parallel retained stages at the same clock

Use one-based physical indices. Let \(B\) be the actual strict first-sixteen prefix, \(S\) the coordinate copy of its two earlier pair representatives into original stages 17 and 18, \(\mathbf{w}^{\mathsf T}=\mathbf{b}^{\mathsf T} S\) its folded weight row, and \(Y=I-C\) its reflected diagonal. Write \(Y_A\) for the original eighteen-stage reflected diagonal. Write \(\boldsymbol{\eta}^{\mathsf T}\) for the restricted original stage-17 incoming contrast and \(\kappa\) for its saved mass. The pinned two-tap packet gives the following on this chart:

* \(E_9(A)\) is exactly the image of \(S\); the two copied coordinates are its only relations. The original \(E_8(A)\) has rank fifteen and \(S^{-1}E_8(A)=\ker\boldsymbol{\eta}^{\mathsf T}\), since \(\boldsymbol{\eta}^{\mathsf T}\) is a nonzero paid contrast on this rank-fifteen space.
* \((B,\mathbf{w})\) has ordinary order ten. At size eleven its output is already exact on every nonunary root. The error on extension of a size-ten child \(u\), defined as exact target minus actual output, is \(\kappa\boldsymbol{\eta}^{\mathsf T}\boldsymbol{\Phi}_u(B)\), where \(\kappa\ne0\). Also \(\boldsymbol{\eta}^{\mathsf T}\) annihilates the entire true prefix tree space through size nine, by the strict prefix identity.
* \(w_{16}\ne0\), \(Y_{16,16}\ne0\), and \(\kappa\eta_{16}=w_{16}Y_{16,16}\).

For \(\mathbf{v}\in\ker\boldsymbol{\eta}^{\mathsf T}\), the actual advance satisfies \(AS\mathbf{v}=SB\mathbf{v}\): \(S\mathbf{v}\in E_8(A)\), so \(AS\mathbf{v}\in E_9(A)=\operatorname{im}S\), and the retained coordinates agree by strictness. Since copies preserve the relevant clocks, for \(k=0,1,2\) the original paid adjoint \((k+1)\mathbf{b}^{\mathsf T}Y_A^kA-\mathbf{b}^{\mathsf T}Y_A^{k+1}\) vanishes on \(S\mathbf{v}\). Therefore the reduced row has the form

$$
(k+1)\mathbf{w}^{\mathsf T}Y^k B-\mathbf{w}^{\mathsf T}Y^{k+1}=d_k\boldsymbol{\eta}^{\mathsf T}.
$$

Strictness at the literal final retained coordinate gives \(d_k=-\kappa y^k\), where \(y=Y_{16,16}\). These are three true reduced row identities, not an assumption that the reduced ordinary order is eleven.

At retained column 15, only row 16 can contribute to the transpose. Put \(a=B_{16,15}\) and \(z=Y_{15,15}\). Subtracting \(y\) times the first equation from the second and \(y^2\) times the first from the third gives

$$
w_{16}ya=w_{15}z(z-y),\qquad
2w_{16}y^2a=w_{15}z(z^2-y^2).
$$

Subtracting \(2y\) times the former from the latter gives \(w_{15}z(z-y)^2=0\). In either possible case this implies \(a=0\), since \(w_{16}y\ne0\). If \(w_{15}z=0\), the first row identity at column 15 also gives \(\eta_{15}=0\).

We can exclude \(w_{15}z=0\) from the known field order-eleven floor. The repair used in both cases is exact: adding \((\kappa/w_j)\boldsymbol{\eta}^{\mathsf T}\) to an original row \(j\) with nonzero weight and strictly after the support of \(\boldsymbol{\eta}\) does not change any true tree profile of size at most ten (the paid rank-one edit). A rooted tree of size eleven either is an extension of a size-ten child, and the edit adds exactly the stated error to its output, or has a nonunary root. In the latter case the edited incoming row only sees child profiles of size at most nine, which \(\boldsymbol{\eta}^{\mathsf T}\) annihilates. Thus the repair yields ordinary order eleven.

* If \(w_{15}=0\), the entire retained column 15 is dead since \(a=0\). Delete stage 15. Induction in rooted evaluation preserves every remaining profile, and \(\eta_{15}=0\) ensures the projected defect and all its true grades are unchanged. The remaining tableau has width fifteen. Append a strict clone of original stage 16 with the same incoming coefficients and shift that stage's nonzero ordinary weight to the clone. Before the repair the clone has the same numerical profiles at every size as original stage 16, so ordinary outputs and the next-size defect are unchanged. Extend \(\boldsymbol{\eta}\) by zero at the clone. Its support now strictly precedes this paid receiver. The repair gives a forbidden width-sixteen ordinary order-eleven tableau.
* If \(w_{15}\ne0\) but \(z=0\), exchange retained stages 15 and 16 simultaneously in the rows, columns and weights. Their two mutual entries are zero, so strictness and all numerical profiles up to that permutation are preserved. The new final stage (old 15) is paid and has \(\boldsymbol{\eta}\)-coordinate zero. The same repair again gives forbidden ordinary order eleven at width sixteen.

Therefore \(w_{15}\ne0\), \(z=y\ne0\), and these last two retained (original stages 15 and 16) are parallel, with both columns identically zero in \(B\). The first reduced adjoint identities at those two columns read

$$
\kappa\eta_i=w_i y\quad(i=15,16).
$$

No restriction on \(w_{15}+w_{16}\) has been used.

## 2. A one-clock late vector lies in the actual sextic space

Define the retained vector by

$$
\mathbf{v}\coloneqq w_{16}\mathbf{e}_{15}-w_{15}\mathbf{e}_{16}. \tag{1}
$$

Then \(\boldsymbol{\eta}^{\mathsf T}\mathbf{v}=0\) and \(S\mathbf{v}\in E_8(A)\). The latter is supported at the single original clock of stages 15 and 16, even if either of those stages is itself an earlier representative of one of the original terminal pairs. The copied coordinates have exactly the same clock as their own representative.

To see that \(S\mathbf{v}\in E_6(A)\), work entirely in the original numerical spaces. Write \(L_j=\operatorname{Ann}(E_j(A))\), and let \(C_A\) mean multiplication by the original clock on rows or columns. The pinned measured flag gives the strict rank-one growth steps \(E_{j+1}=E_j+C_A E_j\) for \(j=6,7,8\). Then \(L_{j+1}+C_A L_{j+1}\subseteq L_j\) by the one-grade clock map. The inclusion is equality for \(j=6,7\): \(L_{j+1}\) is not \(C_A\)-invariant, since otherwise taking its annihilator and using the symmetry of \(C_A\) would make \(E_{j+1}\) invariant, contradicting the strict growth from \(E_{j+1}\) to \(E_{j+2}\). The permitted dimension increase in \(L_j\) is exactly one. A vector supported at one clock annihilates \(C_A L\) as soon as it annihilates \(L\). Starting from \(S\mathbf{v}\in E_8(A)\), apply these two equalities to obtain \(S\mathbf{v}\in E_6(A)\).

## 3. The same two stages cannot be separated by any paid size-ten column

For every \(\mathbf{f}\in F_5(A)\), the product \((S\mathbf{v})\odot\mathbf{f}\) is a pure defect of grade 11. The original ordinary order twelve therefore makes its output zero. Because \(\mathbf{f}\in E_9(A)\) is a copied vector, this true original dot product equals

$$
w_{15}w_{16}(f_{15}-f_{16})=0.
$$

Both weights are nonzero. Hence stages 15 and 16 give the same value on all of \(F_5(A)\). They have the same clock, so their values also agree on \(C_A F_5(A)\) and on all scalar clock polynomials. The pinned \(F_6=F_5+C_A F_5\), followed by the numerical polynomial-plus-defect decomposition, makes their evaluations equal on all \(E_6(A)\). The actual three forward clock span identities propagate that equality through \(E_7(A)\), \(E_8(A)\), and \(E_9(A)\).

This is impossible: \(E_9(A)=\operatorname{im}S\) has arbitrary prescribed and independent values at the distinct retained coordinates 15 and 16. Thus there is no remaining solution in the stated invariant terminal-pair chart. The same proof handles \(w_{15}+w_{16}=0\) and nonzero pooled mass; it uses no ordering or sign assumption.
