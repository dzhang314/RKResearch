# The marked real width-20 DIRK14 chart has no proper weighted clean row

**Scoped theorem.** Consider the original real ordinary lower triangular order-14 tableau of physical width 20 with \(c_s=1,\ b_s\ne0,\ e_6=13,\ e_7=15,\ e_{11}=19\). A nonterminal row with \(b_i\ne0\) and \(q_i=0\), for the true one-dimensional generator \(\mathbf q\in\operatorname{Ann}E_{11}\), is called weighted clean. Every such row must be at zero, and there is at most one. This leaves the marked zero-clean and sole-clean-origin charts open; other rank tuples and the unrestricted 20–21 real bound are unchanged.

Use the physical representative from the terminal normalization, which preserves the pertinent low ranks and order. The [two-clean dispatcher](../dirk14-width-twenty-marked-two-clean-complete/README.md) pays \(C(2)\), live numerical \(q\)-pools and at most one nonterminal weighted clean. Suppose this sole clean is at a proper clock \(r\). The [live rank dispatch](../dirk14-width-twenty-marked-c2-live-fifth-rank-dispatch/README.md) gives four literal joint-zero ghost axes \(K\), \(F_5\subset K\) of rank three, and exactly fourteen dirty physical rows; \(F_6=K+\mathbf w\mathcal P_1(\mathbf c)\) and \(F_7=K+\mathbf w\mathcal P_2(\mathbf c)\). There are either fourteen distinct dirty clocks, already excluded by the [singleton proof](../dirk14-width-twenty-marked-c2-fourteen-live-one-proper-clean-complete/README.md), or thirteen dirty numerical clocks with one physical pair. We treat the latter without assuming that the pair can be identified.

The true proper-clean card is proportional to \(xP(x)\), where \(P=D/(x-r)\), \(D=L_7'/56\), and \(r\) is a proper fixed root of \(D\). On the dirty rows the card gives
\[
                       \mathbf w_i R(c_i)=c_iP(c_i)
\]
for an affine polynomial \(R\). The pair has unequal actual \(\mathbf w\)-values, so its common clock \(\zeta\) is a root of both \(R\) and \(xP\). In particular it is different from the unique proper clean clock \(r\). Use the actual ordered-pair nonvanishing of \(J(xP)\) at proper roots of \(P\) from the [fixed clean-card check](../dirk14-width-twenty-marked-c2-thirteen-live-two-clean-missing-mask-complete/README.md#1-an-explicit-fourth-row-gives-proportional-divided-differences).

## 1. A pair at zero is removed by the exact shear, not by deletion

The literal first actual row has clock zero and all its pure values, including \(\mathbf w\), vanish. It is neither a ghost (their coordinate axes lie in \(F_6\)) nor this proper clean. Thus if the pair clock is zero, it is one member of the pair. The later member has nonzero \(\mathbf w\)-value by the unequal-head condition.

From the true grade-six order pairing, \(\mathbf b\odot\mathbf w=\mathbf q\,T(\mathbf c)\) for a polynomial \(T\) of degree at most four. At the first member this forces \(T(0)=0\); at the later member it forces \(b_j=0\). The two raw \(q\)-entries are nonzero, with nonzero sum: there are thirteen dirty numerical labels, and at least thirteen nonzero numerical pools. The pair agrees on all true \(E_5\) values because their scalar clock agrees and \(F_5\subset K\).

Thus the [causal same-clock shear](../dirk14-degree-six-causal-same-clock-shear/README.md) is paid, including exact \(D_1=0\). With \(\lambda=q_i/(q_i+q_j)\), its pivot is nonzero and, since \(E_{11}'=S E_{11}\), the transformed generator is \(S^{-\mathsf T}\mathbf q\). This kills its earlier component and puts the nonzero pool on the later. If the earlier ordinary weight is nonzero, the resulting actual order-fourteen tableau has **two** nonterminal weighted clean rows, contradicting the prior dispatcher. If it is zero, it now has five literal ghost axes, contradicting the fifth-rank dispatch in the at-most-one-clean case. Both contradictions preserve \(C(2)\), the precise marked ranks and the original terminal weight and clock. No mere coordinate quotient or row deletion is used.

## 2. For a proper pair, the proper predecessors of the clean are distinct

Suppose the pair clock \(\zeta\) is nonzero, hence a proper root of \(P\). The actual column of the clean row on dirty coordinates is proportional to \(J(xP)+\mathbf w Q_2\), for a quadratic \(Q_2\). If both copies were physically before the clean, their two zero column values and unequal heads would force \(J(xP)(\zeta)=0\), contradicting the fixed ordered-pair guard. Thus any proper dirty predecessor list of the clean has distinct labels. Each earlier proper dirty has nonzero head: a dead head at a nonzero clock would be a root of \(P\) and give the same forbidden primitive zero in the clean column. The only dirty origin is the literal first row.

If there are at least five proper dirty predecessors, the [late singleton proof](../dirk14-width-twenty-marked-c2-fourteen-live-one-proper-clean-complete/README.md) transfers verbatim at those first five rows. Its physical prerequisites are precisely the distinct nonzero live heads, no other unmasked row in that prefix except the initial origin, the actual ghost refund at grade six, and the same proper-clean column. Neither its universal explicit-fifth resonance nor its finite field elimination divides by \(R\): the weights multiplied by \(P\) use only \(\mathbf w R=xP\), and the quotient computations invert the true head on the first four nodes. The fifth uses the same two cubics from the actual primitive laws. This remains valid even if the rational relation is \(0=0\) at the earlier copy of \(\zeta\). It is not an assertion that the later copy is a duplicate profile.

For exactly four proper dirty predecessors, both [early fourth arguments](../dirk14-width-twenty-marked-c2-fourteen-live-one-proper-clean-early-exclusion/README.md#4-exactly-four-proper-dirty-predecessors-are-also-impossible) likewise only use \(\mathbf w R=xP\) and nonzero heads on those first four. In the pass-cut branch the two primitives through the clean and its first four predecessors are already sufficient: their affine and quadratic multipliers vanish at the shared clean clock \(r\), so their ratio on the other three donors has the prohibited affine fit. This argument needs no fifth stage after the clean. In the explicit-fourth branch the two normalized scalar moments and the clean scalar hull test are insensitive to any later copy. Thus four predecessors are impossible. At least three are necessary by the original degree-six sign test, just as in the singleton chart.

## 3. The exactly-three case does not divide by the rational denominator

With exactly three proper dirty predecessors, all three are different from \(r\). Their normalized cubic \(U\), total scaled diagonal \(\eta=J(xP)(r)/(r^2P(r))\), and scaled mass numerator \(N(t)\) are those of the [three-donor calculation](../dirk14-width-twenty-marked-c2-fourteen-live-one-proper-clean-early-exclusion/README.md#2-exactly-three-donors-would-fix-the-denominator). The two clean head reads \(A\mathbf w=A(C\mathbf w)=0\) there imply \(A_{ri}w_i\) is a nonzero common multiple of \(1/U'(t_i)\), by the three-node affine annihilator. A zero common multiple would force all three donor taps zero and contradict the clean \(x,x^2\) scalar reads. Since \(t_i A_{ri}/r=N(t_i)/U'(t_i)\), all \(N(t_i)w_i/t_i\) have the same nonzero value. Rescale the head and denominator so that \(w_i=t_i/N(t_i)\) at these three nodes and \(w_iR_*(t_i)=t_iP(rt_i)\). Thus
\[
                    R_*(t)=\operatorname{rem}_U\big(N(t)P(rt)\big)
\]
as an equality of affine polynomials. This comparison is valid even at the pair clock where \(P(rt_i)=R_*(t_i)=0\).

The genuine grade-five cut on \(xV_3\mathcal P_1\) makes \(p=x(x-r)V_3\) pass, exactly as in the early singleton proof. Its commutator vanishes identically on the dirties because it vanishes at the first three live heads. Through the clean and the following proper dirty, \(A p\) and \(A(xp)\) are zero: the fourth is forced explicit if its input is nonzero; otherwise its input is zero. The affine and quadratic primitive multipliers on the first three nodes remain \(\operatorname{rem}_U(NH_j/t)\), directly from \(w_i=t_i/N(t_i)\). If that fourth proper dirty uses a new dirty clock, the two pinned degree-three and degree-four quotient conditions exclude it exactly as for a singleton, since we multiply by \(R_*\) and never divide by it at the fourth.

The only other possibility is that the fourth proper dirty is the second copy of one of the first three proper dirty clocks. With both \(A p\)-images zero at those two stages, the equal scalar primitive at their common clock equals their two unequal head values times the same affine. Hence that scalar primitive is zero, so \(H_0=\int_0^t u(u-1)U(u)\,du\) has a root shared with \(U\). The exact finite-place check below gives degree six and three for \(H_0,U\), with gcd one at both sets of six fixed residue roots of \(D\). The scalar diagonal and cubic-leading guards are units there. The resultant is nonzero in characteristic zero by the same fixed-root specialization argument, excluding the repeated fourth. This exhausts the three-predecessor placement and hence the nonzero pair.

## Replay

The two exact modes check the only new fixed-root collision (a repeated fourth) and pin the previously proved chronology, shear, and singleton endpoint exclusions. No standalone Lean theorem, unrestricted stage-floor increase, or exclusion of the sole-clean-origin chart is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
