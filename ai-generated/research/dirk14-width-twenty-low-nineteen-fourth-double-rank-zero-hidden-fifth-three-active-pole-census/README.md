# A hidden fifth-three active pole is a zero-pool double or a live-pool triple

**Exact scope.** Take a real ordinary lower triangular twenty-stage Runge–Kutta method of order fourteen with actual ranks
\[
(e_6,\ldots,e_{12})=(12,14,15,16,18,19,20),\quad \dim U=0,\quad f_5=3 .
\]
Grade is rooted size minus one, \(M_j=\operatorname{Ann}E_{13-j}\), and \(U\) is the maximal clock-invariant subspace of \(M_4\). Use the strict cyclic support \(R=\operatorname{supp}\xi\) with hidden cubic \(g|_R=0\), and suppose the true \(M_2\) generator \(q=\xi m(C)\) has an actual affine zero at a clock \(\rho\) of \(R\). The active raw block is \(I=\{i\in R:c_i=\rho\}\). Here a pool of \(\xi\) means \(\sum_{i\in I}\xi_i\), not an ordinary weight.

**Conclusions.** Exactly two possible multiplicity patterns remain: a zero-\(\xi\)-pool double, with fourteen distinct singleton off-pole raws; or a live-\(\xi\)-pool triple, with thirteen distinct singleton off-pole raws. Both have sixteen physical raws in \(R\). The zero-pool double is not excluded here. For the triple the pole must have one nonzero ordinary weight and a nonzero coefficient in the exact clean moment contrast. Several clean and chronological allocations of the triple are excluded below. This is not a complete pole or rank-tuple exclusion.

## 1. Protected local square and the two exact raw counts

Use only §1 of the [common hidden fifth-three reduction](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-hidden-fifth-three-regular-reduction/README.md#1-common-hidden-cubic-and-raw-versus-pool-bounds): at most sixteen physical \(R\) raws, at least fourteen live numerical \(\xi\) pools, nonscalar fourth and fifth traces, and \(F_4=\operatorname{span}(g,v)\), \(F_5=\operatorname{span}(g,v,Cv)\). Its regular singleton assumption is not used. The [original strict-pole ingress](../dirk14-width-twenty-low-nineteen-fourth-double-rank-zero-equal-support-and-strict-pole-ingress/README.md#3-proposition-2-strict-trace-and-the-active-pole-calibration) gives \(q\odot v=\xi P(C)\) with \(\deg P\le5\) and full local rank of \(E_6|_R\). Since \(P(\rho)=0\), divide the polynomial by \(m\) to get a scalar \(P_4\) of degree at most four, agreeing with \(v\) off \(I\) on \(R\). On \(I\) put \(u=(v-P_4(c))|_I\). It is nonzero, otherwise the fourth and fifth traces would be scalar. The actual grade-four lift has zero \(R\) trace outside \(I\). The true \(M_4\) and \(B_*\) tests give
\[
 \sum_{i\in I}\xi_i u_i=0,\qquad
 \sum_{i\in I}\xi_i u_i^2=0 .
\tag{1}
\]
The square is grade eight, paired with bare \(\xi\in M_4\); no grade-ten or higher pairing with \(\xi\) occurs.

A singleton \(I\) is impossible by the first equation. A double with nonzero pool is impossible: eliminate \(u_2=-\xi_1 u_1/\xi_2\) and the square coefficient is \(\xi_1(\xi_1+\xi_2)/\xi_2\ne0\). Four or more pole raws would require at least seventeen \(R\) raws by the fourteen live pools. A triple of zero pool would do so as well. Thus for a zero-pool double there are fourteen other live singleton labels and no further raws; for a live triple there are thirteen other live singleton labels and no further raws. This proves the exact raw counts.

Let \(K_0\) be the unweighted exterior physical axes except the literal first, and \(Z\) the maximal invariant pure part of \(F_6\). The [fifth-three cap, §1](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-dimension-two-terminal-fifth-three-trace-census/README.md#1-forward-bands-and-the-actual-local-sixth-gain), used only as a forward flag, gives
\[
1\le\dim K_0\le z=\dim Z\le2,\qquad
 F_6=Z+w\mathcal P_{4-z},\quad F_7=Z+w\mathcal P_{5-z},\quad
 v=\zeta+\ell(C)w,\quad \zeta\in Z,\ 0\ne\ell\in\mathcal P_{2-z}.
\tag{2}
\]
In the zero-pool double, (1) makes \(u\), hence \(v\), constant across the pair. Every \(Z\) vector is constant there too: isolate its actual clock-local component by a spectral polynomial, then use that \(\xi\) kills \(F_6\) and the two \(\xi\) entries are opposite. Full local rank of \(E_6\) forces unequal \(w\) values, hence \(\ell(\rho)=0\). Thus \(z=\dim K_0=1,\ Z=K_0\), and \(v|_I=0\). In particular \(P_4(\rho)\ne0\) in that double. No ordinary weight or chronology is assumed for it, and the rest of the packet is only for the triple.

## 2. The triple's genuine weighted pole and its clean moment

In the live triple, local \(E_6\) rank three, the constant scalar trace and one \(w\)-direction at a fixed clock in (2) give \(\dim Z|_I\ge1\). Since \(K_0\) is nonzero outside \(R\), \(z=2,\ \dim K_0=1\). Isolate the additional \(Z\) direction using its actual \(\rho\)-spectral component and subtract \(K_0\). The resulting nonzero pure vector \(z_\rho\) is supported just on the actual triple: pure values vanish at every weighted exterior and at the literal first. This gives
\[
             Z=K_0+\mathbb R z_\rho,\qquad
             F_6=Z+v\mathcal P_2,\quad F_7=Z+v\mathcal P_3
\tag{3}
\]
because the nonzero \(\ell\) in (2) is constant. One has \(b\odot z_\rho\in M_6\) by \(6+7=13\). A true local covector in the actual cyclic \(M_6=\xi\mathcal P_5\) is zero, since all thirteen other labels would be zeros of its polynomial. Thus the support of \(z_\rho\) consists entirely of unweighted raws. It has at least two of them by \(\xi^\mathsf{T}z_\rho=0\) and nonzero \(\xi_i\) on every raw in \(I\). There is at most one weighted raw \(\omega\) at the pole. If it exists, both unweighted raws are in the support of \(z_\rho\).

The genuine \(b\odot v=\xi T_3(C)\in M_4\), \(\deg T_3\le3\), vanishes on the unweighted pole raws, so \(T_3(\rho)=0\), including at any weighted pole raw. Consequently \(v_\omega=0\) if \(\omega\) exists. By (3), both true \(F_6\) and \(F_7\) vanish there, since \(Z\) does as well. This is a physical weighted read; it does not assert that \(e_\omega\in E_7\).

The off-pole scalar \(P_4\) is nonzero. Otherwise clear \(K_0\) from \(v\) to make it truly clock-local at \(\rho\), putting \(v\) in \(Z\), impossible by (2). Write \(a_i\) for the weighted exterior clean labels and \(\beta=b_\omega\) if the weighted pole exists, otherwise \(\beta=0\). The original contrast \(b\odot P_4(c)-\xi\odot T_3(c)\) vanishes on \(R\setminus I\) and equals \(b_iP_4(\rho)\) on the pole. Hence
\[
 \int_0^1 P_4(x)p(x)\,dx
       =\sum_{\rm exterior\ clean}b_iP_4(a_i)p(a_i)
                  +\beta P_4(\rho)p(\rho),\qquad \deg p\le9 .
\tag{4}
\]
The ordinary budget is \(4+9=13\) and signed is \(3+9=12\). **No pole contribution** means the contrast coefficient \(\beta P_4(\rho)=0\), which includes but does not require all ordinary pole weights to be zero.

There are four exterior raws, so with the one \(K_0\) axis there are either two weighted exterior cleans and the literal unweighted exterior first row, or three weighted exterior cleans without that ghost. All exterior clean axes actually lie in \(E_7\), and true \(F_6,F_7\) vanish there; their clock labels are distinct and any zero clean is literal first. The exterior clean reciprocity of [the exact old gates, §1](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#1-the-exact-profiles-available-at-the-weighted-clean-rows) therefore applies to the exterior cleans, never to an assumed pole axis.

## 3. The live triple with zero pole contribution, shared label, or exterior Gauss cleans

Here is the actual supported input used throughout. For a polynomial \(D\) of degree at most two,
\[
                     D(C)\bigl(P_4(c)-v\bigr)
\tag{5}
\]
is a true \(E_6\) input with scalar model \(D P_4\). It vanishes on \(R\setminus I\); at each exterior clean its value is \(D(a_i)P_4(a_i)\). Clear its actual \(K_0\) coordinate with the pure axis. A literal first ghost is also zero if \(D(0)P_4(0)=0\). A factor \(x-\rho\) kills all three physical pole values. Alternatively, when at most one unweighted pole raw precedes a chosen exterior receiver and the weighted pole is later, clear that one physical raw by \(z_\rho\), nonzero there, without changing any outside values. Both clearings are true grade-six pure adjustments. If the resulting input is zero through a physical receiver which is an exterior clean or the paid weighted pole \(\omega\), triangularity makes the actual read zero there. The true primitive error lies in \(F_7\) and vanishes there, so \(J(DP_4)=0\) at that clock. No cancellation between early and late inputs is presumed.

If \(\beta P_4(\rho)=0\) or \(\rho\) equals an exterior clean label, (4) is supported on just the exterior clean set. For at most two labels with hull \(B\), the positive square \(\int B^2P_4^2=0\) is paid by test degree at most eight, impossible. For three labels \(BP_4\) is orthogonal to \(\mathcal P_6\) and has degree at most seven, hence a nonzero multiple of \(L_7\). The three exterior cleans must be proper Gauss roots. The literal first then belongs to \(R\), since there is no ghost and no Gauss root at zero. If \(\rho\ne0\), actual first purity gives \(P_4(0)=v_1=0\), contradicting \(BP_4\propto L_7\) at zero. If \(\rho=0\), at the first exterior clean \(a\) take \(D=x(x-a)\); this kills the entire active pole, and the two later cleans \(u,t\) give scalar model proportional to \(xL_7/[(x-u)(x-t)]\). This is exactly the prohibited 105-role Gauss equation of [the fixed clean gates, §2](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates). Thus \(\beta\ne0,\ P_4(\rho)\ne0\), and the pole clock is distinct from every exterior clean, in every survivor.

If there are three exterior Gauss cleans, let \(B_4\) be the hull of those three labels and the distinct pole. By (4),
\[
 B_4P_4\in\operatorname{span}(L_6,L_7,L_8)
              =\operatorname{span}(L_6,L_7,xL_7).
\]
Vanishing at an exterior Gauss root kills the \(L_6\) coefficient. Thus \(B_4P_4=L_7\) times a nonzero affine polynomial. If \(\rho\) is a Gauss root, it is proper, and the literal first is in \(R\) off the pole. Its initial value forces the affine factor proportional to \(x\). Take \(D=(x-\rho)(x-a)\) at the first exterior clean \(a\); the whole pole input vanishes, and the same 105-role equation at \(a\) results. If \(\rho\) is not Gauss, the affine factor must be proportional to \(x-\rho\). If \(\rho\ne0\), the literal first in \(R\) is off the pole, contradicting the nonzero resulting value \(P_4(0)\). If \(\rho=0\), take \(D=x(x-a)\) at \(a\), killing all pole raws and giving the same forbidden equation. These are all three-exterior-Gauss triples.

## 4. Two Gauss exterior cleans and the actual chronology guard

With two exterior cleans, (4) is now supported at the three distinct labels including the weighted pole. The hull times \(P_4\) is a nonzero multiple of \(L_7\), so all three labels are proper Gauss. Let \(a,t\) be the two exterior cleans in physical order, and let \(\omega\) be the one weighted pole raw.

* If \(\omega\) is before \(a\), take \(D=x(x-\rho)\) in (5) with receiver \(\omega\). It kills the ghost and all pole raws; both exterior cleans are later. It gives the fixed 105-role Gauss equation at the genuine weighted pole.
* If \(a\) is before \(\omega\) and at most one unweighted pole raw is before \(a\), use \(D=x(x-a)\) at \(a\). Clear the one earlier unweighted pole raw with \(z_\rho\) if present. The only remaining inputs are on later pole raws and \(t\). The same fixed equation at \(a\) follows.

The remaining two-clean triple chronology has both unweighted pole raws before \(a\), and \(\omega\) after \(a\). The one clock-local clearing does not independently cancel both earlier raws. This layout is not excluded by these gates.

## 5. Three exterior non-Gauss cleans: additional paid gates, not full dispatch

With three exterior non-Gauss cleans and no ghost, use their actual ratio \(L_6(a_i)/L_7(a_i)=\lambda a_i-1\). The same degree-eight space as in §3 and its zeros at two distinct exterior non-Gauss labels force \(B_4P_4\) proportional to \(M=L_6-(\lambda x-1)L_7=x(H-\lambda L_7)\). In particular \(\rho\) is a further root of \(M\). A proper pole root is non-Gauss because \(L_6,L_7\) have no common root.

If \(\lambda=0\) and all three exterior cleans are proper, take \(D=(x-\rho)(x-a)\) at the earliest exterior clean \(a\). The actual entire pole is killed, and the other two later proper cleans \(u,t\) give \(xH/[(x-u)(x-t)]\). The 60-role fixed endpoint applies. It does not apply in this form if an exterior clean is the literal origin.

Suppose \(\lambda\ne0\) and all four nominal labels (including the pole) are proper. If \(\omega\) is before the first exterior clean \(a\), take \(D=(x-\rho)\mathcal P_1\) at \(\omega\), killing all pole inputs and using three later exterior groups. If \(a\) is earlier than \(\omega\) with at most one earlier unweighted pole raw, use \(D=(x-a)\mathcal P_1\) at \(a\) and the same single-raw clearing. In either case the physical first receiver sees the two old three-later primitive equations, from the family \((M/S_J)\mathcal P_1\) on the three distinct later nominal labels \(J\). The receiver \(r\) satisfies \(H(r)=\lambda L_7(r)\ne0,\ r\ne0\) and the real three-later endpoint applies. If both unweighted pole raws precede \(a<\omega\), this inference does not apply.

Finally suppose \(\lambda\ne0,\ \rho=0\) and the three exterior cleans in physical order are \(r,a,t\), all proper. With \(D=x(x-r)\), the active pole is killed and the actual forward clean read at \(r\) pays old equation (3). If the single weighted pole raw \(\omega\) precedes \(t\), an independent reverse condition is paid as well. Set \(P=(x-t)P_4\) and take the genuine reverse input
\[
                 b\odot P(c)-\xi\odot(C-tI)T_3(c).
\]
This has scalar degree at most five and a true \(M_5\) mark of degree at most four. Its actual support consists only of the earlier exterior cleans \(r,a\) and the weighted pole, since it is zero on the off-pole cyclic support, only weighted entries can survive at the pole, and the factor \(x-t\) kills the final clean. Its reflected error is in \(M_6\) and vanishes at the actual exterior clean \(t\). Reverse triangularity and \(b_t\ne0\) therefore give old equation (4), \(\int_t^1 Q_r(x)/(x-a)\,dx=0\), using \(P\) proportional to \(Q_r/(x-a)\) with \(Q_r\) as in [the independent reverse gate, §3](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#3-the-last-origin-clean-case). The exact paired elimination uses the actual distinct proper \(r,a,t\) and \(H(r)\ne0\), and discharges this orientation. It requires no fiction that \(\omega\) is literal first; the two original read supports just proved suffice. If \(\omega\) is after \(t\), the reverse support condition is missing.

No claim is made here on the other three-non-Gauss chronologies, the zero-pool double, or any different rank, reverse core, or fifth rank.

## Verification

Check the immutable local files and the four pinned parent manifests/payloads. All gate receipts are inherited. This packet adds written restrictions and scoped triple exclusions, not arithmetic or an unrestricted stage-count change.
