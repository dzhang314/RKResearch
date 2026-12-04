# A silent singleton fifth band excludes a proper clean through the fourth dirty row

**Scope.** Consider a real ordinary lower-triangular order-14 tableau of physical width 20, in the marked \(C(2)\) case \(c_s=1\), \(b_s\ne0\), \(e_6=13\), \(e_7=15\), \(e_{11}=19\). Assume thirteen singleton dirty rows, four literal joint-zero ghost axes \(K\), the two actual weighted nonterminal clean rows, and \(F_5\subset K\), \(f_5=3\). Then at least five actual dirties precede the proper clean. The remaining later placements are not excluded here.

Use the physical terminal-normalized representative and the true grade-six and grade-seven bands \(F_6=K+\mathbf w\mathcal P_1(\mathbf c)\), \(F_7=K+\mathbf w\mathcal P_2(\mathbf c)\) from the [singleton flag dispatch](../dirk14-width-twenty-marked-c2-live-fifth-rank-dispatch/README.md#3-thirteen-singleton-dirties-with-two-actual-clean-rows). The two clean cardinals force the normalized \(\mathbf w\)-value \(P(x)=D(x)/(x-r)\) on dirties, where \(D=L_7'/56\) and \(r\) is the proper fixed Lobatto clean clock. This is a grade-six normalization, independent of a visible fifth head. The other clean is the literal first row at clock zero. Use \(Jf(x)=\int_0^x f(t)\,dt\). The proper clean integrates all scalar inputs through degree six and has no taps from \(K\); its own diagonal is
\[
 \delta_r=\frac{J(xP)(r)}{rP(r)}\ne0 .
\]
The diagonal and derivative-root guards are pinned to the [clean cardinal proof](../dirk14-width-twenty-marked-c2-fourteen-live-two-clean-five-before/README.md#2-the-clean-row-is-proper-explicit-scalar-tests-make-its-diagonal-nonzero-and-the-first-four-dirty-heads-are-live). The actual clean column \(J(xP)+P\mathcal P_2\) on dirties and the [ordered distinct-root primitive guard](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-missing-mask-complete/README.md#1-an-explicit-fourth-row-gives-proportional-divided-differences) give \(P\ne0\) at every dirty predecessor.

## 1. The affine cutoff produces an extra primitive condition

There must be at least three earlier distinct nonzero dirty clocks other than \(r\): \(x(x-r)\) times the square of the hull of at most two such clocks would otherwise vanish at every accessible input of the clean row, but have nonzero integral on \([0,r]\). Its degree is at most six. Thus it suffices to treat exactly three or four dirty predecessors.

As in the [one-cut principal calculation](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-missing-mask-single-cut/README.md#1-the-genuine-cutoff-is-one-scalar-condition-on-the-input-not-on-the-polynomial-alone), use the linear cut that the quadratic dirty multiplier of \(A(p(\mathbf c)|_K)\) vanishes. Here the inputs are scalar \(p\) with no grade-five visible head, and \(p(\mathbf c)|_K\) is supported on the actual ghost axes. On the cut the principal primitive discrepancy has only an affine head multiplier; the principal commutator \(CA-AC-A^2\) has a quadratic head multiplier and vanishes at both clean rows. This follows by applying the true grade-six refund at the second application and the identity \(xJ-Jx=J^2\). Only the principal array on the two clean rows and the dirties is used, never a smaller order tableau.

**Three predecessors.** Let \(V_3\) be the monic hull of the three proper nonzero dirty donors, none at \(r\). On \(xV_3\mathcal P_1\), an on-cut input vanishes everywhere before the proper clean. At that clean its commutator value is \(-\delta_r^2 p(r)\). Thus the cut on this two-dimensional space is a nonzero multiple of evaluation at \(r\), so
\(p=x(x-r)V_3\) passes it. Its principal \(A\)-image is zero on the three dirty donors. Their \(Jp/P\) values are therefore affine.

**Four predecessors.** Their first four clocks are nonzero. If a dirty origin occurs there, take the inputs \(xV_3\mathcal P_2\) for the first three nonzero dirty clocks and clear all literal \(K\) axes at grade six. These inputs and their \(A\)-images vanish through all four dirties. Their three proper primitive values have rank three, because four double roots force a primitive of degree at most seven to be zero. At the dirty origin the extra zero primitive and nonzero head cut the quadratic band to dimension two, a contradiction. The explicit fourth is now impossible by the [fixed-head cubic obstruction](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-missing-mask-complete/README.md), whose needed premises are the full grade-six refund, the two head bands, the fixed \(P\), and the four-dirty prefix. They do not require a visible grade-five head once the fourth is explicit.

On \(xV_3\mathcal P_1\) for the first three chronological dirty clocks, an on-cut input has zero commutator on the first three live heads, hence everywhere. The nonzero fourth diagonal forces it to vanish at the fourth clock. Thus \(xV_4\) passes the cut. At the following clean its zero commutator and nonzero \(\delta_r\) again force \(xV_4(r)=0\). Hence one of the four dirty donors has clock \(r\); there are three other proper clocks. Let \(U_3\) denote their monic hull, so \(p=xV_4=x(x-r)U_3\). Its principal \(A\)-image vanishes through the clean, and its primitive is affine times \(P\) on all four dirties. In particular \(Jp(r)=0\) and \(P(r)\ne0\), so the affine multiplier vanishes at \(r\). Since \((x-r)P=D\), the values of \(Jp/D\) on the three off-\(r\) donors must be constant.

## 2. An exact cubic for both chronologies

Scale the three donor clocks by \(r\). Let \(U(t)\) be their normalized monic cubic, and let \(\eta\) be the total scalar coefficient at clock \(r\) in the proper clean row, divided by \(r\). This is \(\delta_r/r\) in the three-donor case, and includes the actual tap to the dirty copy of \(r\) in the four-donor case. Scalar primitives of \(x\) times the donor hull times \(\mathcal P_2\) are exact at the clean row. Hence
\[
 \int_0^1 t U(t) h(t)\,dt=\eta U(1)h(1),
 \qquad h\in\mathcal P_2 .
\]
The exceptional \(\eta=1/12\) is impossible even before computing \(U\): the kernel \(60t^2-60t+12\) reproduces evaluation at one on \(\mathcal P_2\) for \(t\,dt\), and its integral against \(t^4\) is \(34/35\). Applied to the monic cubic the left side is \(U(1)-1/35\), while the right side would be \(U(1)\). For other \(\eta\) this moment system uniquely determines the monic cubic, by the positive Gram on \(\mathcal P_2\) and the rank-one evaluation correction.

It is convenient to clear the leading denominator and use
\begin{equation}
 \begin{aligned}
 W(t)&\coloneqq 5(84\eta-7)t^3+5(12-156\eta)t^2+5(84\eta-6)t+4-60\eta,\\
 H(t)&\coloneqq J[t(t-1)W(t)] .
 \end{aligned}
\end{equation}
The cubic \(W\) has the same roots as \(U\). The primitive conditions in Section 1 are unchanged by the overall dilation and scaling. They say that in the quotient by \(W\), \(H\) belongs to the span of \(P(rt),tP(rt)\) in the three-donor case, or that \(H,D(rt)\) are proportional in the four-donor case.

## 3. Both quotient conditions are impossible

For three donors, \(\eta=J(xP)(r)/(r^2P(r))\) is determined by \(r\). The determinant of the three columns \(H,P(rt),tP(rt)\), reduced modulo \(W\), must vanish. At the six split roots of \(D\) modulo 1237 and 1361, its products are respectively 27 and 808. The denominators in the formula for \(\eta\), in taking the primitive, and in reducing modulo \(W\) are units at every checked place. The nonzero determinants therefore contradict an exact characteristic-zero zero at any root \(r\).

For four donors, use the coefficient vectors of the pseudo-remainders of \(H\) and \(D(rt)\) modulo \(W\); each is scaled from the actual remainder by a nonzero power of the leading coefficient of \(W\). Any two-by-two minor must vanish. Their exact polynomials, reduced modulo \(D(r)\), have the common factor \((12\eta-1)^4\), already excluded. The resulting first two minors have degree five in \(\eta\). Their resultant, reduced modulo \(D(r)\), is a unit at every split root of \(D\) modulo each of 1237 and 1361. Because the determinant has fixed degree and \(D\) has unit leading coefficient there, this proves its characteristic-zero nonvanishing at every possible \(r\). The moving \(\eta\) need not be integral or reduced modulo a prime.

This closes all placements with at most four dirty predecessors. It gives no feasibility claim for the remaining later placements.

## Replay

The fast and direct exact modes check the cubic, the exceptional endpoint functional, the fixed three-donor determinants, and the variable four-donor resultant using independent determinant computations. These are scoped mathematical arguments, not standalone Lean theorems.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
