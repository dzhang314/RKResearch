# Full grade eleven limits the genuine quadratic defect to three clocks in the (13,14) ranks

**Necessary condition.** Consider a real ordinary lower triangular Runge–Kutta tableau with 20 physical stages, order fourteen and actual ranks \((e_6,e_7,e_{11})=(13,14,20)\). Its original nonzero quadratic pure defect \(g=Ac-c^{\odot2}/2\) is supported at **at most three distinct numerical clocks**, and every row of its support has zero ordinary weight. Its original first row has \(b_1=0\) and \(a_{11}=c_1\ne0\). Its original last row has \(c_s=1\), \(A\mathbf e_s=0\) and the original leading adjoint defects are zero. This rules out a large-support alternative inside this actual rank window; it is not a new unrestricted width bound.

As usual grade is tree size minus one, \(E_j,F_j\) are the actual numerical/pure spaces, and \(C=\operatorname{diag}(c)\). Products and support are literal on the actual physical rows, with no fold.

## 1. The first-row and actual support conditions

The genuine pairing \(b g\in\operatorname{Ann}E_{11}\) is zero because that space is full. The grade-seven rank relation forces \(L_7(c)\in F_7\) and \((f_6,f_7)=(6,7)\); in particular the original method does not have \(C(2)\), and \(F_7=F_6+CF_6\) by its true unit gain. If the first row were zero, all actual pure profiles there would be zero, contrary to \(L_7(0)\ne0\). Thus \(c_1=a_{11}\ne0\) and \(g_1=c_1^2/2\ne0\), so \(b_1=0\). Full \(E_{11}\) also gives original \(D_1=D_2=0\) by exact history. Their actual terminal equations with \(b_s\ne0\) give \(c_s=1\) and \(A\mathbf e_s=0\).

Let \(r\) count the distinct numerical labels with nonzero entries of \(g\). The invariant pure cap \(\dim U_f\le3\) for these ranks is [already paid](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md). Consequently \(r=4,5\) is excluded: the clock powers of \(g\) through grade six would exhaust an invariant polynomial space of rank \(r\). It remains to rule out \(r\ge6\).

For this purpose \(F_3\) has dimension two (the quadratic defect is nonzero, and the paid grade-six surplus gives \(f_3\le2\)); thus \(F_3=g\mathcal P_1(c)\). In grade six \(g\mathcal P_4\) has rank five; in grade seven \(g\mathcal P_5\) has rank six. Either \(F_6=g\mathcal P_5\), with \(F_7=g\mathcal P_6\) supported entirely on \(g\), or choose \(u\in F_6\) outside \(g\mathcal P_5\). Then \(F_7=g\mathcal P_5+\mathbb R u\), so \((C-\rho)u\in g\mathcal P_5\) for some real scalar \(\rho\). In that latter case every actual \(F_6,F_7\) value is zero at a \(g\)-clean row (one where its \(g\) entry is zero) except possibly at clock \(\rho\). In the former case there is no exception.

Since the ordinary weights are supported on the \(g\)-clean rows, the numerical weighted pools are necessarily exactly the seven Gauss weights. Indeed \(bL_7(c)\) is zero at every physical row except possibly the one numerical value \(\rho\), and its ordinary sum is zero, so its numerical pools are all zero. The original scalar moments identify the seven Gauss pools, strictly positive at each node. In particular there are seven distinct proper weighted clean clocks. This statement still allows raw signed cancellations.

## 2. An exact clean-prefix rule

A true contrast \(Z=P(c)-w\) has one true pure part \(w\) of the stated grade and a true scalar part of no larger degree. In the cases below \(Z\) vanishes on every \(g\)-live row and takes exactly the scalar value \(P\) on each \(g\)-clean one. Call a clean clock active when \(P\) does not vanish there and an actual clean row with that clock has appeared. At a later first witness of a new active clean clock, let \(Q_0\) be the product of all prior distinct active clean clock factors. Then \(Q_0(c)Z\) vanishes at every earlier physical row and is nonzero at the pivot. The genuine commutator \(CA-AC-A^2\) applied to this vector is pure at two grades higher, by \(xJ-Jx=J^2\). If this pure space vanishes at the selected g-clean row, its actual diagonal is zero: the commutator there is minus the diagonal squared times the pivot input. Thus for every further polynomial \(R\) satisfying the grade-six input budget, the pure primitive identity on \(Q_0(c)R(c)Z\) gives
\[
                         J[P Q_0 R](c_i)=0
\]
at that same clean pivot, provided the grade-seven-and-below pure errors vanish there. This is a literal zero-prefix and explicit-diagonal argument. It requires no chronological or numerical assumption about intervening g-live stages, repeated earlier clean rows, or rows with scalar value at a root of \(P\).

## 3. The quadratic scalar trace cannot occur

Suppose \(g^2\in g\mathcal P_2(c)\). Then on the live rows \(g=P_2(c)\) for a nonzero polynomial of degree at most two, so \(Z=P_2(c)-g\) is a true grade-two contrast. If there is no possible exceptional clean clock \(\rho\), the following argument simply uses fewer prior factors.

Take the first active clean witness \(z\ne0,\rho\) in physical order. There is one since the seven weighted Gauss clocks are clean and at most two are roots of \(P_2\). The only prior active clean possibilities are zero and \(\rho\). If there are at most one of those, apply §2 with \(R=P_2Q_0\), giving a nonzero square integrated over a nonzero interval, contradiction. The grade of this input is at most six. Consequently both zero and \(\rho\) are distinct active clean predecessors. Now \(Q_0=x(x-\rho)\), and all tests \(R\in\mathcal P_2\) are allowed at this first proper pivot. It follows that \((x-\rho)P_2(x)\), after rescaling \(x=zt\), is proportional to the fixed degree-three orthogonal polynomial for \(t\,dt\) on \([0,1]\). This uses the nonsingular weighted scalar Gram and holds also if \(z<0\) (the rescaling only changes each equation by a nonzero scalar).

There must be another new active clean clock \(y\ne0,\rho,z\), since at least four of the weighted Gauss clocks are neither \(\rho\) nor a root of \(P_2\). At the first such row the prior active clean clock factors are exactly \(x(x-\rho)(x-z)\). This makes the diagonal-refund input grade five; the first-degree tests \(R=1,x\) are still within grade six. The resulting two primitives, in the scaled variable, require common zeros at \(y/z\) of
\[
                 J[t(t-1)R_3(t)],qquad J[t^2(t-1)R_3(t)] ,
]
where \(R_3=35t^3-60t^2+30t-4\). Their only common zeros are 0 and 1 by the exact gate below. This contradicts the distinct proper clean pivot. Hence greater support is impossible whenever \(g^2\in g\mathcal P_2\).

## 4. The extra grade-four quadratic product cannot occur either

In the other case \(F_4=g\mathcal P_2+\mathbb Rg^2\), since \(F_4\) has rank at most four and \(g^2\) is genuinely pure there. The rank surplus then occurs already at grade four; the three next pure gains are unit. Outgoing Hermite forbids invariance of \(F_4,F_5,F_6\) at those steps, so every step is its clock enlargement. In particular **all** pure grades through seven are supported on the actual \(g\)-live rows, with no exceptional clean clock.

If \(g^2\in g\mathcal P_3\), let \(P_3\) be its polynomial multiplier on the live rows and use the true contrast \(P_3(c)-g\), of grade at most three. Otherwise \(F_5=g\mathcal P_3+\mathbb Rg^2\) and the clock multiple of its extra generator gives \((C-\rho)g^2=g P_3(c)\) for some scalar \(\rho\) and polynomial \(P_3\) of degree at most three. That polynomial is nonzero because \(g\) is live at at least six clocks. Use the true grade-three contrast \(P_3(c)-(C-\rho)g\) in this case. Both contrasts vanish at every g-live row and equal \(P_3(c)\) off the support.

At the first actual active clean proper clock \(z\), if no active origin preceded it, the square test of §2 has grade at most six and contradicts positivity of the integral. Thus the active origin 0 preceded it. Use \(Q_0=x\), then all tests \(R\in\mathcal P_2\) at this diagonally refunded pivot. They force \(P_3\) to be proportional to the same rescaled \(x\)-weight cubic \(R_3\). At the next distinct proper active clean clock (which exists from the seven Gauss clocks and three possible polynomial roots), use \(Q_0=x(x-z)\) and tests \(R=1,x\). The grade-five refund and grade-six primitive budget are exact because \(F_6,F_7\) vanish at every g-clean row in this case. The same two primitive polynomials give the forbidden second pivot.

This excludes every \(r\ge6\), leaving exactly the stated upper support bound.

## Exact replay

The two exact paths derive the fixed cubic's weighted moments and the two primitive factorizations, including their relatively prime remaining factors after the common \(t^2(t-1)^2\) is removed. The interval remains \(20\) to \(21\); no new whole-tableau Lean theorem is asserted.
