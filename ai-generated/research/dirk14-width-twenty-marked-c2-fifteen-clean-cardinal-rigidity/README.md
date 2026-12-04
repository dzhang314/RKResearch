# The marked C(2) fifteen-row equality has an affine denominator and a two-axis cubic defect

**Necessary conditions.** Consider an actual real ordinary 20-stage order-14 lower triangular tableau with \((e_6,e_7,e_{11})=(12,14,20)\) and \(\mathbf e_s\in E_7\). Assume the terminal-zero signed space \(M_7^0=\operatorname{Ann}(E_6)\cap\{v_s=0\}\) has exactly fifteen physical coordinates in its union of supports. Then:

* The original cubic stage defect is supported on the two actual unweighted clean axes. The first physical nonzero clock is on one of these axes.
* All live-row moving values obey a single affine-denominator identity against a fixed degree-five polynomial. We determine the exact coordinate multiplicities and signed head in the cyclic reverse case \(k=0\).
* If both cubic-defect axes have different clocks and \(f_4=2\), both clocks must be nonzero. If both axes carry a cubic defect at different clocks, \(f_5=4\), regardless of \(f_4\).

These results use the fifteen-physical-row equality, not just fifteen numerical labels. They do not rule out higher support, all of this equality case, or all width-twenty tableaux.

## 1. Why the cubic defect is forced onto two literal coordinates

Use the [core and clock bands](../dirk14-width-twenty-marked-c2-core-coupling-lobatto/README.md) and the [equality census](../dirk14-width-twenty-marked-c2-lobatto-clean-axis-support/README.md). Write \(R\) for the fifteen live physical nonterminal coordinates, and let \(U\) denote the span of the two actual unweighted clean axes (not all of \(R^\complement\)). The other nonterminal clean rows are the weighted initial origin and the weighted interior Lobatto row at \(a\); the terminal is at 1. The former two axes already saturate the rank-two cap on the maximal clock-invariant pure subspace of \(F_6\). Its genuine one-exit bands are therefore
\[
    F_6=U+w\mathcal P_2(c),\qquad F_7=U+w\mathcal P_3(c).
\]
Subtract the components of \(w\) along the two literal unweighted axes. At the other three rows, all genuine pure values in \(F_7\) are already zero. Thus \(w\) is supported within \(R\).

There are at least five different numerical clocks with \(w_i\ne0\). Otherwise the grade-seven band would be clock-invariant, contradicting the genuine incoming Hermite lower gain of three at grade seven, where \(f_7-f_6=1\). For each genuine \(F_j\) element, \(j=3,4,5\), advancing it by the clock up to grade six forces its numerator degree at most \(j-4\). Indeed, the first forbidden advance from quadratic to cubic would still belong to \(F_6\), and comparison at the five clock labels is injective. In particular
\[
 F_3\subset U,\qquad F_4\subset U+\mathbb Rw,\qquad
 F_5\subset U+w\mathcal P_1(c).
\]
Since \(h=A c^{\odot2}-c^{\odot3}/3\) is the original grade-three cubic discrepancy, it is supported on the two pure axes. At the first physical nonzero clock \(z\), there is no earlier nonzero clock and original \(C(2)\) forces \(A_{ii}=z/2\). Thus \(h_i=z^3/6\ne0\).

## 2. The affine denominator is nonzero and the only possible pole is fixed

Put \(D=L_7'/56\), where \(L_7\) is the shifted Legendre polynomial normalized at 1; set \(P(x)=D(x)/(x-a)\). This is a degree-five polynomial because \(a\) is a simple root of \(D\). The earlier exact scalar lifts of the initial and the proper weighted axes, and of the terminal axis, have scalar parts
\[
               D,\qquad \frac{xP(x)}{aD'(a)},\qquad xD.
\]
The actual pure corrections to both nonterminal lifts belong to \(F_6\), and the actual correction to the terminal belongs to \(F_7\). On \(R\) those three coordinate vectors are zero. Absorbing the nonzero normalization \(aD'(a)\) into the second numerator, their evaluations thus give
\[
 D(c_i)=-w_iQ_0(c_i),\qquad
 c_iP(c_i)=-w_iQ_a(c_i),\qquad
 c_iD(c_i)=-w_iQ_s(c_i).
\]
The degrees of the three \(Q\)'s are at most 2, 2, and 3. On the five distinct nonzero-head clocks, the consequent relations \((x-a)Q_a=xQ_0\) and \(Q_s=xQ_0\) hold. All have degree at most three, so they are polynomial identities. Since \(a\ne0\), this forces \(Q_0=(x-a)L,\ Q_a=xL,\ Q_s=x(x-a)L\) for \(L\in\mathcal P_1\). The second evaluation above for \(c_i\ne0\), and the first for \(c_i=0\), now give
\[
                         w_i L(c_i)=-P(c_i)\qquad(i\in R).
\]

If \(L=0\), then all fifteen live rows have clocks at the five roots of \(P\). On any one of these clock groups, the actual \(E_7\) profile has rank at most two (the scalar constant and \(w\); the two pure axes are off \(R\)). The direct sum of its local supported annihilators has dimension at least \(15-2\cdot5=5\). It is an actual clock-invariant subspace of \(M_6=\operatorname{Ann}E_7\), contradicting \(k\le4\). Thus \(L\ne0\). If an actual live clock vanishes on \(L\), it is one of the five other interior Lobatto nodes. No assumption on signs or scalar pools of the other live rows has been made.

If \(f_5=4\), the grade-five band is exactly \(F_5=U+w\mathcal P_1(c)\). Thus \(P(c)+wL(c)\) is a genuine grade-five contrast. Subtracting its two coordinate values in \(U\) gives a true stage vector supported only on the three individual weighted rows \(0,a,1\), with respective values \(P(0),P(a),P(1)\). All three are nonzero. If \(f_5=3\), this argument only guarantees the corresponding grade-six contrast.

## 3. Exact cyclic multiplicities and signed weights

Now suppose \(k=0\). The paid signed bands give \(M_7^0=\eta\mathcal P_6(c)\), with \(\eta_i\ne0\) precisely on \(R\) and at least eight distinct effective clocks. In particular, this space has no nonzero element supported at a single clock: its multiplier would need to vanish at at least seven distinct other clocks. The physical restriction of \(E_6\) to \(R\) has rank eight. Its kernel has dimension four, since after projecting away the terminal coordinate there are the four independent clean axes, and the projection on \(E_6\) is injective.

* If no live clock is a root of \(L\), the \(E_6\) restriction on \(R\) is contained in \(\mathcal P_7/L\): multiplying a scalar polynomial of degree six or \(w\) times a polynomial of degree two by \(L\) gives degree at most seven. Both spaces have rank eight, so equality holds. Every live row is at a different clock, since repeated equal profiles would give a local signed annihilator. Let \(V_{15}\) be the monic polynomial of the fifteen clocks. The actual pairings of all \(E_6\) values with \(\eta\mathcal P_6(c)\) annihilate degrees 0 to 13 against \(\eta_i/L(c_i)\). By Vandermonde, these weights are a common nonzero scalar times \(1/V_{15}'(c_i)\).
* If the affine denominator has a live root \(\rho\), then away from \(\rho\), \(w=W(c)\) for the actual polynomial \(W=-P/L\) of degree four. On \(R\) the grade-six trace is exactly the span of scalar \(\mathcal P_6\) and the single vector \(w-W(c)\) supported at \(\rho\). This follows by reducing the factor multiplying \(w-W(c)\) to its value at \(\rho\). The extra vector is nonzero by rank eight. There cannot be only one row at \(\rho\), since the scalar and extra pairings against \(\eta\) would then force its nonzero entry \(\eta_i\) to vanish. There cannot be three or more, since the at-most-two local rank would make a nonzero local annihilator. At the two rows the \(w\) values differ, both entries \(w_i-W(\rho)\) are nonzero, and \(\sum_{c_i=\rho}\eta_i(w_i-W(\rho))=0\). All thirteen other live rows have distinct clocks, since their profiles depend only on the clock. Pairing \(\eta\mathcal P_6\) with the scalar \(\mathcal P_6\) yields the zero moments of degrees 0 to 12 on the fourteen pooled clocks. These moments give a nonzero common scalar times \(1/V_{14}'\) for the pooled weights; in particular the pool at \(\rho\) is nonzero. This pool and the stated local relation determine the two individual signed entries.

All local annihilators used here are supported on actual rows, vanish on \(E_6\), and have terminal coordinate zero. No local cancellation is converted to a physical stage deletion.

## 4. A genuinely conditional early pole-free clock restriction

If \(h\) is nonzero at the two axes and their clocks differ, then \(h,Ch\) span \(U\) and \(U\subset F_4\). If \(f_4=2\), then \(F_4=U\) is invariant; outgoing Hermite forces \(f_5\ge4\). For larger \(f_4\), a genuine strict gain already forces \(f_5\ge4\). The grade-five cap above makes this an equality.

Assume now \(f_4=2\), and suppose the two clocks are 0 and \(r\ne0\). Let \(z\) be the first physical nonzero clock outside the two axes (it exists, for example on the weighted clean proper row). The scalar input \(T=x(x-r)\) and its clock multiple vanish at every earlier physical row. The actual commutator \(K=CA-AC-A^2\) sends \(T(c)\) into \(F_4=U\), hence gives zero at \(z\). By lower triangularity its value there is \(-A_{ii}^2T(z)\). Therefore either the diagonal is zero or the input vanishes there, and both \(AT(c)\) and \(A(CT(c))\) give zero there. Their respective primitive errors are in \(F_3,F_4\subset U\), so \(JT(z)=J(xT)(z)=0\). These force \(r/z=2/3\) and \(r/z=3/4\), impossible. The \(F_4=U\) premise is required: the grade-four moving part is not silent on this row in general.

## Replay

The two exact modes cross-check the fixed Legendre coefficients and endpoint values, normalized primitives, quadratic primitive compatibility, polynomial degree budgets, and reverse moment counts. The actual physical and rank hypotheses are discharged as above and in the two pinned parents. This is not a new Lean-native theorem or a change to the real interval of 20 to 21 stages.
