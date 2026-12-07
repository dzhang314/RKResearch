# Full-eleven M4-double: the invisible rank-one quintic needs a nonzero terminal remainder

**Scoped theorem.** In the original real ordinary lower-triangular width-twenty order-fourteen rank tuple
\[
(e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
with one reverse and one forward invariant direction, live numerical \(q\)-pools and \(d\in U_r\), suppose \(F_4=U_f+\mathbb RhR,\ F_5=U_f+h\mathcal P_2\). The actual profile \(hR=T\) on all head-live rows from the [fifth low-profile exclusion](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-one-core-live-rankone-fifth-low-profile-exclusion/README.md) has \(\deg T=5,\ \deg R\le1\). The terminal polynomial \(RG+S_5T\) cannot vanish identically. Thus in this rank-four fifth the residual is necessarily a nonzero multiple of the monic hull of the ten head labels. The affine-common-factor fifth and rank-three fifth, and the nonzero residual itself, remain open.

## 1. Literal class trace and a causal compression

The pinned rank-one proof gives the fixed eight ordinary Lobatto pools, \(F_3=U_f=\mathbb R m\) for a single genuine clock-local mask indicator, and pointwise \(h=0\) on that mask, even though its physical ordinary entries need not vanish. The true \(bF_6\subset U_r\) and exactly ten distinct nonzero \([qh]\)-pool labels exhaust, together with those eight ordinary and one mask directions, all nineteen dimensions of \(\operatorname{Ann}U_r\). In particular \(h\) has exactly those ten support labels. The original literal forward origin is a zero row and the terminal has \(c_s=1,Ae_s=0\).

Because \(F_5=U_f+h\mathcal P_2\), the vector \(h\) is a true grade-five pure vector. Its square belongs to \(E_{10}\). Since \(d\) spans \(U_r=\operatorname{Ann}E_{10}\), the local reverse relation annihilates \(1,h,h^2\) and the mask. The joint-class hiding makes it supported entirely on or off the mask. We now earn the actual class-constant trace at its single exceptional clock \(\tau\).

If the reverse relation is on the mask, its ordinary weights there belong to \(U_r\) and its signed weights are zero. Any mask-local vector orthogonal to \(U_r\) has zero ordinary and signed local sums. In the saturated local trace, the scalar direction (when the ordinary pool is nonzero) is detected by the local ordinary sum, and the head direction (when the head pool is nonzero) by the local \(q h\) pairing. Thus such a mask-local vector belongs to the one-dimensional mask line. The mask has precisely two raw copies in this case, with the reverse relation their difference. Off this mask, the same local saturation gives literal singleton ordinary and head rows.

If the reverse relation is off the mask, the mask is a single literal axis. At \(\tau\) the unmasked raw dimension exceeds its scalar/head rank by one. With only ordinary support, \(h=0\) there by saturation, and the two raw rows form a duplicate clean. With only head support, \(1,h\) have the same one-dimensional quotient trace, so the two raw rows have equal nonzero head and form a duplicate head. If both ordinary and head pools are nonzero, there are three unmasked raw rows. Their \(h\)-values cannot be constant: the ordinary pool is positive and its \(h\)-pairing is zero. Three distinct amplitudes would make the three annihilations of \(1,h,h^2\) a Vandermonde contradiction. Hence there are exactly two amplitude classes, and the reverse line is the difference within the duplicate one. Each class has zero reverse-relation sum. Since \(bh\in U_r\), the weighted \(h\)-sum on each class is zero individually, so one class has zero head and the entire nonzero ordinary pool while the other is head-live with zero pooled ordinary weight. There cannot be a nonzero unmasked local relation without either scalar or head support: its unmasked raw dimension would be one, contradicting the nonzero sum-zero relation.

Consequently on all clocks there are exactly eight clean, ten head, and one mask classes, with the single extra physical coordinate a duplicate of one class. The exact \(E_{10}=\operatorname{Ann}U_r\) is the full class-constant space. In particular at each numerical label there is at most one head class, at every fixed Lobatto label one clean class, and the corresponding head or clean may have a second physical representative only in the one duplicate case. The literal terminal is its own clean class (its axis belongs to \(E_7\), so cannot be duplicated).

Select the earliest physical representative of each class, and reconstruct every later copy from this earlier representative. Applying \(A\) between these selection/reconstruction maps gives a genuinely triangular numerical array, reproducing every tested input and output that belongs to \(E_{10}\). Delete the mask class by principal selection; the omitted correction from a scalar polynomial is its mask value times the true \(A m\in F_4\); marked \(h\)-inputs themselves are zero on the mask. Call the resulting array \(B\), with all scalar bases one and retained head \(H\). It has the literal first zero row at clock zero; it retains precisely one head row per head label and all eight clean rows, in earliest physical order. Its diagonal at a retained class is the diagonal of its earliest physical representative, since later copies have no tap there. There are no discarded order hypotheses: this is only a triangular numerical array for the indicated true low-grade inputs.

The true scalar and marked laws in this array are exactly
\[
 Bp-Jp\in H\mathcal P_5\quad(\deg p\le6),\qquad
 B(H\mathcal P_4)\subset H\mathcal P_5,
\tag{1}
\]
and for any compensated genuine grade-five input \(Y=p+H R A_1,\ p\in x\mathcal P_4,\ A_1\in\mathcal P_1\),
\[
 BY-Jp\in H\mathcal P_4,\quad
 B(CY)-J(xp)\in H\mathcal P_5,\quad
 (CB-BC-B^2)Y\in H\mathcal P_5.
\tag{2}
\]
Indeed \(R,xR\in\mathcal P_2\) are true grade-five marks, and the mask correction advances inside \(F_4\). These are precisely the rank-one primitive budgets used in the prior [core-free rank-one completion](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-one-complete/README.md), §§1,5–7. All its required initial clean/head traces have therefore been restored, despite the nonzero reverse relation.

## 2. Exact terminal identity forces the fixed quintic role

Suppose \(RG+S_5T=0\) identically. If \(R\) is constant or coprime to \(T\), then \(T\mid G\) up to a nonzero scalar. Otherwise \(R\) is affine, and after harmless normalization \(T=RP\), with \(P\) a quartic divisor of \(G\). At a head row whose clock is not the root \(\rho\) of \(R\), its actual \(h\)-value is \(P\). Cancel \(R\) in the terminal identity to get \(G+S_5P=0\). At a head row of clock \(\rho\), this proves \(h=P\) whenever \(S_5(\rho)\ne0\). If \(S_5(\rho)=0\), then \(G(\rho)=0\) and \(P(\rho)\ne0\) by squarefreeness. Thus either the quartic fit \(h=P\) is restored on every actual head, or there is precisely one head class at \(\rho\) with a genuinely nonnormal nonzero amplitude; in the latter case \(T=RP\) itself is squarefree and divides \(G\).

The everywhere quartic fit is impossible. The actual grade-five input \(C\big(P(\mathbf c)-h-P(t_m)m\big)\) is supported only on cleans, anchored at zero, and nonzero at some proper clean (there are six proper clean labels, and \(\deg P=4\)). Its first nonzero physical coordinate is at a proper clean \(a\). Its grade-seven pure commutator is zero there, refunding its actual diagonal, and its scalar primitive forces \(J[xP](a)=0\). This contradicts the exact fixed quartic primitive test of the pinned fifth low-profile exclusion. The use of \(Ch\) here is genuine grade five, since \(V=\mathcal P_2\).

In every remaining case the monic quintic \(T\) is squarefree and divides \(G=xD\), and \(hR=T\) on all head rows. Clear the mask from the true grade-five contrast \(\Theta=T(\mathbf c)-hR\); it is supported entirely on cleans. If \(T(0)=0\), its own first nonzero physical input is at a proper clean. Its grade-seven commutator refunds that diagonal, and the primitive of \(C\Theta\) forces \(J[xT](a)=0\). The new small exact replay checks all thirty squarefree quintics consisting of zero and four of the six proper roots, evaluated at either remaining proper root. Their primitive residue products at split primes 202751 and 202987 are 77427 and 163587, respectively, both nonzero. The monic unit-leading normalization and distinct reductions give the characteristic-zero lifting guard, exactly as for the pinned polynomial tests. Thus \(T(0)\ne0\).

Consequently, rescale the actual nonzero quartic mark and its profile so that
\[
                       T=P_*=\frac{D}{x-r}
\tag{3}
\]
for one proper root \(r\), choosing precisely the fixed polynomial normalization of the old proof (not its monic normalization). The true grade-six vector \(v=C\Theta\) has nonzero support only on the clean \(r\) class (value \(rP_*(r)\)) and literal terminal (value \(P_*(1)\)). In the normal case \(R\) is coprime to \(P_*\) and every head is \(P_*/R\). In the other case \(R=x-\rho\) is a factor of \(P_*\) (normalized by scaling the head), \(h=Z_4=P_*/R\) at all heads except for one actual nonnormal nonzero head at \(\rho\). These are exactly profiles R0 and R1 of the old core-free proof, with its denominator \(L=1\) and \(S_1=R\); no singular-denominator \(L\) case is used.

## 3. Restore the old fixed clean column and predecessor cap

The true original \(Av,A^2v\) have their retained values, prior to mask deletion, of the form
\[
 Av=K_1+hQ_5+u_1,\qquad
 A^2v=K_H+hQ_6+u_2,\qquad
 K_1=J(xP_*),\quad \deg Q_5\le5,\quad \deg Q_6\le6 ,
\tag{4}
\]
with \(u_1,u_2\in U_f\). The scalar \(K_H=J K_1-\alpha(L_6+L_7)\) has exactly the previously checked coefficient
\[
           \alpha=\frac{JK_1(r)-K_1(r)^2/[rP_*(r)]}{(L_6+L_7)(r)} .
\]
Indeed \(Av\) is a genuine grade-seven advance and \(A^2v-JK_1\) is pure grade eight, whose scalar component is proportional to \(L_6+L_7\) after the terminal reduction in \(E_8\): the actual origin anchors it and the true pairing through degree five makes it orthogonal to \(\mathcal P_5\). At the earliest physical \(r\)-row, all earlier \(v\)-values vanish. Its actual diagonal is \(\delta=K_1(r)/(rP_*(r))\ne0\), and the true \(A^2v\)-value is \(\delta^2rP_*(r)\); these determine \(\alpha\) also for a duplicated clean class. All these are actual original column primitives, not an assertion that a compressed \(B^2v\) equals the original advance.

The fixed \(K_1\) is nonzero at every proper \(D\)-root by the pinned old arithmetic. Hence the \(r\) class must precede every other proper clean class: \(Av\) is nonzero at each clean and its only nonterminal input is on the actual \(r\) class. Both true advances in (4) vanish at every head preceding its earliest physical representative. The resulting triangular numerical prefix consists of the literal clean origin, then \(N\) distinct live head labels (possibly one head at numerical zero), then the proper clean \(r\); the physical mask has been removed. There are no earlier other clean representatives.

For the \(r\)-row of \(B\), its true marked annihilation of \(H\mathcal P_4\) and scalar exactness through degree six give, with \(V_N\) the monic hull of its earlier heads,
\[
                 a_i H(t_i)=S(t_i)/V_N'(t_i),\quad
                 \deg S\le N-6,\qquad N\ge6,\quad S\ne0 .
\]
If at most five earlier head labels occurred, their marked Vandermonde would kill all those taps, while the two exact scalar reads \(x,x^2\) would contradict a single proper diagonal. The row functional \(\mathcal I(p)=Jp(r)-a_o p(0)-\delta p(r)\) annihilates \(P_*\mathcal P_1\): use the undivided actual identity \(P_*=H R\) at every head, and the barycentric annihilation of the numerators \(S R,x S R\). Thus \(a_o\) and the fixed residue numerator \(W\) are exactly (19)–(20) of the old proof.

We spell out the residue transfer of its §4 because the actual head classes here need not have a later anomalous peer. In R0 the normal predecessor hull \(V\) is all \(N\) heads; the residue rational function \(S R p/(P_* V)\) gives \(WV=-SR\) at each root of \(P_*\). In R1, if there were no earlier anomalous head at \(\rho\), every earlier head would have the normal profile \(Z_4\); its residue rational function \(S p/(Z_4 V)\) would support \(\mathcal I\) only at the four roots of \(Z_4\), contrary to the nonzero fixed weight at \(\rho\) in the checked (21). Thus that unique nonnormal head is earlier. The normal hull \(V\) then omits it, and the rational function for normal rows is \(S p/(P_*V)\). Adding the actual \(\rho\) tap gives \(WV=-S\) at the roots of \(Z_4\), and \(WV=(e-1)S\) at \(\rho\), with \(e=Z_4(\rho)/H(\rho)\ne0,1\). In both cases the rational numerator degree for \(\deg p\le6\) is at least two below its denominator, so these are exact residue relations including the entire physical anomalous tap. No presumed second unequal head at this label is needed.

At the earlier normal heads, (4) with zero outputs gives
\[
                        M K_1+N_0Q_5=V A_*,\qquad
                        M K_H+N_0Q_6=V B_*,
\]
where \((M,N_0)=(R,P_*)\) in R0 and \((1,Z_4)\) in R1. The degree caps are exactly \(10-N,11-N\) on \(A_*,B_*\). The anomalous equations at \(\rho\) of R1 give \(V A_*=(1-e)K_1,\ V B_*=(1-e)K_H\), so the preceding residues, including the anomalous one, yield precisely
\[
 SA_*=-\operatorname{rem}_{P_*}(W K_1),\qquad
 SB_*=-\operatorname{rem}_{P_*}(W K_H)+\gamma P_* .
\tag{5}
\]
The two fixed polynomials on the right and their squarefree-resultant guards are the exact checked (21) of the old proof, with the same \(r,P_*,K_1,K_H,\mathcal I,W\). Equation (5) implies \(S\) divides the squarefree quartic, and \(\deg S\le1\) because two roots of \(S\) at the same \(\gamma\) would contradict the squarefree resultant. Therefore \(N\le7\).

## 4. The two predecessor counts

The explicit seventh prohibition of §5 of the old proof requires only seven distinct live head rows, the true (1), their subsequent clean \(r\)-row with the nonzero diagonal \(\delta\), and the affine barycentric \(S\). All are now paid. Its divided-difference recurrence (26)–(28) therefore rules out a zero diagonal at the seventh earlier head when \(N=7\).

Choose a nonzero pair from the seven-dimensional parameter space in (2) matching zero on the first six head rows. Its scalar \(p\ne0\), since \(p=0\) would force \(A_1=0\) at at least five normal live-marked rows. The commutator in (2) vanishes everywhere, by its six live-head zeros and degree-five cap. If \(N=7\), a nonzero value at the seventh would force it explicit, just excluded. So \(Y\) also matches the seventh; at the clean \(r\), its zero commutator and nonzero clean diagonal force \(p(r)=0\). But the numerator \(p+P_*A_1\) of degree at most six is zero on all seven heads, including any anomaly by the undivided identity \(H R=P_*\). It cannot be the zero polynomial: \(\deg p\le5,\deg P_*=5,p(0)=0,P_*(0)\ne0\) would give \(A_1=0,p=0\). This excludes seven.

For \(N=6\), the same compensation and nonzero clean diagonal give \(p(r)=Jp(r)=J(xp)(r)=0\). Thus the actual \(F=J^2p=xJp-J(xp)\) is a nonzero polynomial of degree at most seven with triple roots at zero and \(r\), of the form \(x^3(x-r)^3(\alpha+\beta x)\).

There are additional clean classes here, unlike the old core-free chart. None can intervene before the next head. Indeed if the next retained row after \(r\) were another proper clean \(c\), all preceding inputs \(Y,CY\) would be zero. If its \(p(c)\ne0\), the already-zero commutator refunds its diagonal; if \(p(c)=0\), its actual input is already zero. In either case the actual next outputs of \(BY,B(CY)\) are zero there. Their scalar laws then give \(Jp(c)=J(xp)(c)=0\), an additional double root of \(F\) distinct from zero and \(r\), impossible in degree at most seven. The unique clean origin is earlier and terminal is last with four head classes still after \(r\), so neither can be this next row. Consequently the next retained row is a new head, with a distinct numerical label \(d_*\). It is normal (the possible \(\rho\) anomaly was earlier). The nonzero numerator \(p+P_*A_1\) has exactly six earlier roots and degree at most six, so its new input is nonzero and the global zero commutator makes this actual next diagonal zero.

All premises of the exact §6–7 transfer of the old proof now hold on these selected seven head labels: the first six and the new explicit head are distinct and live, only the literal origin and proper clean intervene, the actual compensated primitive budgets are (2), and the earlier normal/anomalous residues are the ones just earned. Replacing \(K_1,K_H\) in (5) by \(F'=Jp,F\) gives the same fixed remainders in (31)–(32), with \(F=x^3(x-r)^3(\alpha+\beta x)\) and the constant nonzero row \(S\). Both vanish at the next explicit head \(d_*\). Hence the fixed determinant \(\Delta_r(d_*)=0\) and the derived nonzero polynomial \(F_{d_*}\) proportional to \(Jp\) are exactly those of (32)–(33). No extra assumed chronologies are used.

For completeness the selected divided-difference moments \(n_j=\sum t_i^{j+1}/[H_iV_7'(t_i)]\) are nonzero by their seven-node Vandermonde (at most one zero label). The next head has zero diagonal and the only clean source coefficients are origin and \(r\). Thus their recurrence is exactly (35): the pre-six-head annihilator of \(H\mathcal P_4\) and origin/clean contribution. The two moment zeros of \(P_*,xP_*\) follow here directly from \(P_*=H R\) on all seven heads, including the possible earlier anomaly, since the barycentric numerators are \(xR,x^2R\) of degree at most three. Also the moment of \(Jp\) is zero by the actual vanished primitive \(Jp=-H Q_4\) there, with \(\deg Q_4\le4\). These are precisely the three degree-at-most-six tests \(P_*,xP_*,F_{d_*}\) of the fixed nine-equation moment obstruction of §7. That checked polynomial system has no nonzero solution for any actual \(d_*\) with \(\Delta_r(d_*)=0\), including all resonances. It therefore contradicts the actual nonzero moment vector.

This excludes the last \(T(0)\ne0\) identity case. The preceding transfers required neither a later anomalous head peer nor that there be only two nonterminal cleans. The new argument accounts explicitly for the only additional possibility, an intervening clean before the next head. Thus the claimed terminal identity is impossible. Since its polynomial degree is at most ten and it vanishes on the ten distinct head labels, only a nonzero constant multiple of their monic hull survives in this rank-four fifth. No unrestricted bound change is asserted.

## Replay

The fixed column/residue and moment arithmetic is directly pinned in the prior core-free rank-one completion; the new small replay checks the squarefree quintics with a zero root. The class compression and additional-clean refund are mathematical. No duplicated large elimination or native whole-tableau certificate is added.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
