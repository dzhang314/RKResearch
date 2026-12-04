# A single affine cut replaces the missing grade-five refund for most singleton P-head placements

**Scope.** Use the marked real width-20 order-14 \(C(2)\) chart with \(e_6=13,e_7=15,e_{11}=19,c_s=1,b_s\ne0\), thirteen **singleton** dirty rows, two nonterminal clean rows, four literal joint ghosts \(K\), \(f_5=4\), and a genuine fifth head visible on the dirties. The [fifth-rank dispatch](../dirk14-width-twenty-marked-c2-live-fifth-rank-dispatch/README.md) leaves just this fifth-rank-four singleton option in the two-clean thirteen-label chart. The two clean clocks are the literal first zero and a proper fixed Lobatto root \(r\). The full literal \(K\) refund is not available in grade five, and is **not** assumed. The remaining geometry has the proper clean following six or seven actual dirty rows, an available affine-cut fourth pivot, and a genuinely degenerate fifth pivot. This packet excludes other placements, not the whole singleton chart.

## 1. The genuine cutoff is one scalar condition on the input, not on the polynomial alone

Put \(P=D/(x-r)\), \(D=L_7'\). The clean contrast gives a true \(\mathbf w_*\in F_5\) with dirty values \(P(c)\), clean and terminal zero. It need not be zero on all four ghost axes in grade five. All \(K\) axes are genuine in \(F_6\), and the maximal invariant \(F_6\) part is \(K\) by singleton localization. Thus \(F_6=K+\mathbf w\mathcal P_1\) and \(F_7=K+\mathbf w\mathcal P_2\) for a head chosen zero on \(K\). The two exact clean cards proportional to \(D,xP\) lie in the affine sixth head band on dirties; \(xD=(x-r)xP\) then forces the two affines to be a common constant times \((x-r),x\), respectively, by comparing all the distinct dirty values at which \(P\ne0\). Normalize \(\mathbf w=P(c)\) on dirties, zero on other coordinates. As a **cleaned** head, \(\mathbf w\) and \(C\mathbf w\) both belong to \(F_6\), not necessarily \(F_5\).

Use the principal unmasked nonterminal array \(T\), retaining both actual clean rows. Write \(\lambda\) for the quadratic coefficient on dirties of the true \(AK\) head traces. For a polynomial \(p\) of degree at most five put
\[
       \mu=p(0)/P(0),\quad f=p-\mu P,\quad
       \mathbf v=f(c)+\mu\mathbf w_*,\quad
       \mathcal L(p)=\lambda(\mathbf v|_K).
\]
This is a genuine fifth-grade lift, whose principal values are \(p(c)\) on dirties, zero at the initial clean origin, and \(f(r)\) at the proper clean. The **combined** missing mask cut is the single homogeneous condition \(\mathcal L(p)=0\), not merely a condition on \(f(c)|_K\). Under it the \(T\)-primitive of the visible input differs from \(Jf\) by at most an affine head: the original true error is in \(F_6\), and its omitted \(K\)-input contributes no quadratic error on this cut. The principal \(TC\mathbf v\) has the usual quadratic seventh discrepancy without any new cut. To apply \(T\) twice, use \(T\mathbf v=Jf+\mathbf w\mathcal P_1\) on the nonterminal retained rows. Principal scalar inputs through degree six have quadratic error and \(T\mathbf w,T(C\mathbf w)\) have true quadratic trace, since both cleared inputs are in \(F_6\). Hence on this cut
\[
              (CT-TC-T^2)\mathbf v_{\rm visible}\in\mathbf w\mathcal P_2
\]
with zero values at both actual clean rows. Indeed apply the true/quadratic laws to \(TC\mathbf v_{\rm visible}\), to \(T(Jf)\) and to \(T\) on the affine head part of \(T\mathbf v_{\rm visible}\), cancelling scalar terms by \(xJ-Jx=J^2\). This argument does not pretend that the fourth literal ghost axis was physically refunded in grade five or identify the principal array with an order-fourteen tableau.

The actual proper clean own diagonal \(\delta_r\ne0\) by the [fixed Lobatto-cardinal check](../dirk14-width-twenty-marked-c2-fourteen-live-two-clean-five-before/README.md#2-the-clean-row-is-proper-explicit-scalar-tests-make-its-diagonal-nonzero-and-the-first-four-dirty-heads-are-live). There are at least three distinct nonzero earlier dirty donors other than itself: ghost taps vanish there (\(AK\subset F_7\)) and the clean scalar row integrates through degree six exactly. The first three proper dirty heads are nonzero by the exact three-primitive detector (refund \(K\) at grade six). Any dirty numeric zero always has nonzero head because \(P(0)\ne0\). Thus the first three actual dirty heads, whether including zero or not, are live. Finally the clean column has values \(JH_r+P Q_2\) on dirties, where \(H_r\) is its exact scalar cardinal proportional to \(xP\). This polynomial of degree at most seven is nonzero at another proper fixed root by the ordered proper-pair test. It vanishes on all preceding dirty labels, so there are at most seven actual dirty predecessors of \(r\).

## 2. A proper clean before the fifth dirty is impossible, even with the missing mask

Let \(z_1,\dots,z_5\) be the first five distinct dirty clocks and \(V_i(x)=\prod_{j\le i}(x-z_j)\). If the proper clean precedes the fifth dirty, take any nonzero \(p=V_4 L\), \(\deg L\le1\), on the one cut \(\mathcal L(p)=0\). All its earlier principal inputs at the clean row are zero. The zero clean commutator gives \(-\delta_r^2 f(r)=0\), hence \(f(r)=0\). The commutator is also zero on the first three live dirties by causality, hence its entire quadratic multiplier is zero. At the fifth dirty either \(p(z_5)=0\) or the causal commutator forces the diagonal there to vanish. Both principal primitives of the input and its \(C\)-mark thus vanish through that fifth, including both actual clean rows.

Now put \(U=x(x-r)\) and \(H=J^2f=U^3T_1\), \(\deg T_1\le1\). The two triple zeros are paid by the actual clean reads \(f=Jf=J[xf]=0\) there (using \(f(0)=0\) and the primitive origin identities), and \(H\ne0\) since \(p=\mu P\) is incompatible with the live first three heads and the initial hull. On the first five dirty clocks \(H'=-P F_1,\ H=-P F_2\) with \(\deg F_i\le i\). None of these \(P\) values can be zero: a zero through the fourth would add a third triple root of \(H\) (the numerical \(p\) and \(P\) both vanish there), and a fifth zero gives a third double root. The resulting degree-four polynomial identity \(UT_1F_1-BF_2=0\) forces \(F_2=U L_0\) for a **constant** \(L_0\), by endpoint orders. At a dirty endpoint \(0\) or \(r\) among them the zero \(H'\) comparison gives \(F_1=0\) there, forcing \(L_0=0\) by the same local cancellation. Thus
\[
                         U^2T_1+P L_0=\gamma V_5
\]
by its five distinct zero labels and degree at most five.

If either endpoint is among the first four dirties, \(L_0=0\) there and a double (or higher) zero on the left cannot equal the simple \(V_5\) root. Otherwise \(\mu\ne0\), since \(\mu=0\) and \(f=p\) would require a nonzero affine \(L\) to vanish at both endpoints if \(V_4\) is nonzero there. At both endpoints \(V_4 L=p=\mu P\) and \(G=\gamma V_4(x-z_5)=P L_0\). Thus \(L_0 L=\gamma\mu(x-z_5)\) as an affine identity. Neither \(\gamma\) nor \(L_0\) is zero (if \(\gamma=0\), endpoint values force \(L_0=0\) then \(U^2T_1=0\)). Subtracting gives \(U^2T_1=(L_0/\mu) f\), impossible by endpoint multiplicities since \(f=(U^3T_1)''\) loses one additional order at each endpoint. So the entire early-clean range is impossible.

## 3. Late clean: only a genuine fifth-pivot degeneracy survives

For \(j=4,5\) call the pivot available if some \(p\in V_{j-1}\mathcal P_{6-j}\) has \(\mathcal L(p)=0\) and \(p(z_j)\ne0\). Otherwise the restriction of \(\mathcal L\) to that space is a **nonzero multiple** of evaluation at \(z_j\), by its kernel inclusion and \(V_{j-1}(z_j)\ne0\). A failed fourth pivot makes \(\mathcal L\) vanish on \(V_4\mathcal P_1\) and a failed fifth makes \(\mathcal L(V_5)=0\).

If both pivots are available before a proper clean that follows at least five dirties, the first three live heads kill the commutator multiplier, so fourth and fifth are explicit and there is no fourth-to-fifth tap by the first pivot's zero commutator. True grade-six pairs \(f\in x\mathcal P_5,\ q\in\mathcal P_1\) with numerical \(f+\mathbf w q=0\) at the common first three then have dimension at least five, injectively projected to \(f\). In this comparison refund all \(K\) at their earned grade six. Their \(A\)-images vanish through five; \(Jf\) has rank at least four on those labels (double zero at zero and degree at most seven), yet the true quadratic output band has rank at most three. If a dirty zero is among the five, the rank lower bound drops to three and the pure rank upper bound to two. Both contradict the paid common predecessors.

If the clean follows precisely five dirties and either pivot fails, \(\mathcal L(V_5)=0\) by the two alternatives. Using \(p=V_5\) gives \(f(r)=0\) from the clean commutator and the sixth diagonal zero. The same endpoint argument of §2 now uses six dirty clocks and \(p=V_5\): \(G\) has degree at most five and vanishes on all six, impossible since at the endpoints \(L_0=0\) would give \(G=U^2T_1\ne0\).

If at least six dirties precede the clean and the **fourth** pivot fails, \(p=V_4,V_5\) both pass the cut. Hence fifth and sixth are explicit with no direct tap, and use the common first four. The genuine grade-six pair count is now dimension at least four, and the six-row primitive rank at least four (three with a dirty zero). This is again greater than the available three (or two). Consequently the only remaining late case has **available fourth pivot and failed fifth pivot**, with \(\mathcal L\) a nonzero multiple of evaluation at \(z_5\) on \(V_4\mathcal P_1\).

The actual proper-clean column has dirty values \(JH_r+P Q_2\), where \(H_r\) is its exact degree-six cardinal. This polynomial of degree at most seven is nonzero at any other proper fixed root by the exact primitive product. Hence at most seven dirty clocks precede the proper clean. The remaining counts are precisely the possibilities six or seven, not asserted feasible. If there are exactly six, the actual clean must tap the sixth: \(p=V_5\) pays the explicit sixth pivot, and if the clean had no tap to it the same zero commutator would force \(f(r)=0\) even though the sixth input is live. The original projected \(A\) and \(AC\) outputs would both be zero there and through the sixth, so the just-used endpoint contradiction would repeat. Thus that tap is genuinely nonzero.

In the remaining late case, the fifth diagonal and the physical fifth-to-sixth tap are both nonzero. To see this, write the two residual fifth/sixth \(A\)-rows on inputs supported at the fourth and fifth as the actual \(2\)-by-\(2\) block. Its rank must be two: otherwise the grade-six pair space zero on first three, of dimension at least five, would produce scalar evaluation on six dirties in the sum of the quadratic pure band and at most one exceptional direction (rank at most four). If a dirty zero occurs, its scalar value zero lowers that upper bound by one, since the pure band itself has a nonzero coordinate at zero. The rank lower bounds five or four contradict it.

More explicitly, if the fourth-pivot values at fourth/fifth are \(v_4\ne0,\ v_5=\eta v_4\) and \(\delta\) is the fifth diagonal, its two zero commutators give
\[
 \begin{aligned}
 (z_5-z_4-\delta)A_{54}-\delta^2\eta&=0,\\
 (z_6-z_4)A_{64}+(z_6-z_5-\delta)A_{65}\eta-A_{65}A_{54}&=0 .
 \end{aligned}
\]
Here taps are literal proper dirty taps. Thus
\[
 (z_6-z_4)(A_{54}A_{65}-\delta A_{64})
     =(z_6-z_5)A_{65}(A_{54}+\delta\eta).
\]
The rank-two necessity gives \(A_{65}\ne0\) and \(A_{54}+\delta\eta\ne0\), and the first equation excludes \(\delta=0\). No exclusion of the genuinely degenerate six/seven-predecessor remainder is claimed.

## Replay

Both exact modes check the rank budgets, differential degrees and literal two-tap identity; no new universal bound or native Lean theorem is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
