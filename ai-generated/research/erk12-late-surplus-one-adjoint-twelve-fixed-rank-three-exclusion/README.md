# Twelve clocks require three cubic-varying clean fibres

**Theorem.** A real nineteen-stage, twelve-clock tableau in the neutral aligned full-spread late-surplus, head-one single-clock second-adjoint chart with an interior three-pool donor cannot have exactly two clean cubic-varying labels. Thus its only remaining local rank pattern is **three rank-two cubic disagreements, one fixed and two nonfixed**, one of the latter being \(e=2s\). This does not exclude that pattern, all minimal donors, or all nineteen-stage tableaux.

Suppose there are just two. By the [rank alternative](../erk12-late-surplus-one-adjoint-twelve-fixed-cubic-rank-alternative/README.md), the varying labels are nonfixed \(e\) of rank two and fixed \(H\) of rank three. All other fibres have rank one; the dirty abscissa is pure with \(v=\chi=0\). On the \(H\)-fibre the three functions \(1,v,\chi\) are linearly independent. Every clean grade-six defect is a linear combination of \(v,\chi\) there, with **zero constant coefficient**, including
\[
                            v^2=a_Hv+b_H\chi .
\]
In particular a fixed fibre can have many profiles; we will control only those seen up to a stopping event, not all its stages at once.

Use the normalized abscissae \(z=c/s\), \(Z=C/s\), and \(h=H/s\). Retain the preceding proof's \(u=(Z-2I)v\), \(B=z^2(z-2)^2/4\), \(J=5I_B/4\), \(k=\chi+(Z+7I)u/4\), and the genuine primitive \(T\) of \((J,k)\). The fifth-grade defect \(g=(Z-hI)u\) is constant on every numerical label: it vanishes on the two varying fibres, and all other clean fibres have rank one. Hence its mean on the three Gaussian nodes of the interior donor \(t\), with relative weights \(5,8,5\), vanishes. Call a clean input aligned when \(u=B(z)\).

## The fixed partner is the third positive clean label and changes before the fourth

If \(H=0\), its initial origin profile cannot change before the fourth distinct positive clean label, by the cubic and quartic origin identities in the previous proof. While clean inputs are aligned, the quartic moment also forces \(k=J\), so this argument does not presume a one-to-one relation between \(v\) and \(\chi\). No truthful positive row can precede a mismatch since it must both annihilate \(u\) and integrate the nonnegative nonzero polynomial \(B\). Thus the four nonfixed positive clean labels are all aligned on first occurrence. The same conclusion holds if \(H>0\) and does not occur among the first four distinct positive clean labels: all other positive fixed rows would be truthful and cannot intervene. On all four nonfixed labels \(g\) now agrees with \((z-h)B(z)\), regardless of future changes at \(e\) or \(H\). Its necessary zero Gaussian mean would be
\[
                \sum_{x\in G}\omega_x(x-H)x^2(x-e)^2=0.
\]
Here \(s\) is nonfixed, so the [catalogue](../erk12-late-surplus-one-adjoint-fixed-resonance-free-clock-exclusion/README.md) leaves five \((s,e)\) pairs per donor. The sum is nonzero on all **175** pairs and fixed \(H\)'s, including the endpoints. It follows that \(H\) is positive and lies among the first four positive clean labels.

Suppose its first differing cubic is not before the fourth such label. Those four original profiles are then aligned. Stop at the first departure \(k\ne J(h)\) on the \(H\)-fibre or the first positive truthful fixed row outside it. Such a row exists because all other fixed positive labels are truthful. Before the stop, \(k=J(h)\) is an affine relation \(\chi=J(h)-(h+7)(h-2)v/4\) on \(H\). Substitution into the monic quadratic above allows **at most two** cubic values, and hence two profiles there. There is only one still-unseen positive nonfixed label; apart from it, the only new profile after the four aligned labels is the other possible class at \(H\). They are at different abscissae. The [five-profile argument](../erk12-late-surplus-one-adjoint-twelve-fixed-cubic-rank-alternative/README.md#the-common-first-departure-argument) now forces \(k=J\) on every prefix predecessor. A truthful stop is impossible since \(T=I_J(z)>0\) there.

For a departure at \(H\), first suppose two different cubic classes occurred there before the stop. On both, \(k=J(h)\) and \(T=I_J(h)\). Their \((v,\chi)\) coordinates are linearly independent because the affine line has nonzero intercept \(J(h)\). Since \(k,T\) each have **no constant term** on the whole fixed fibre, this yields the identity of restrictions
\[
                      T\big|_H=(I_J(h)/J(h))\,k\big|_H .
\]
As \(I_J(h)>0\), this precludes the first departure. If instead only one class at \(H\) had occurred, that initial class was aligned; there could have been at most one mismatching profile, at the other, numerically different fifth label \(w\). With no such mismatch the clean quartic row identity gives \(k=J(h)\); otherwise the five-profile identity at \(h\) gives \(2(w-h)(k-J(h))=0\). This also rules out the stop.

Consequently \(H\) changes its cubic before the fourth distinct positive clean label. It cannot be \(s\): the three-node cubic nodal identity and its four-node quartic successor with third label \(x\ne1,2\) force the original cubic at normalized 1 to retain its first value until a fourth label occurs. Thus \(h\) is **third**, and \(s\) is nonfixed (its initial cubic is nonzero, while every fixed label other than \(H\) is truthful). The two early actual \(h\)-classes have \(k=J(h)\), since all predecessors were aligned up to the first change. The preceding linear independence therefore establishes the fibre identity for \(T\) on this branch as well. It does not require every stage on this rank-three fibre to satisfy the initial affine relation.

## All five relevant labels occur before departing from the fixed fibre's affine relation

Denote the two remaining nonfixed clean labels in order by \(sa,sb\). Before any intervening truthful row or first \(k\ne J(h)\) at \(h\), the three normalized labels \(1,2,h\) are already present. Take the fifth-grade defect \(q=k-5g/4\) and the degree-five polynomial \(S(z)=J(z)-5(z-h)B(z)/4\). They agree at \(0,1,2,h\), including both classes at \(2,h\). If a fourth positive label \(a\) occurs, the [original three-predecessor quartic identity](../erk12-late-surplus-one-adjoint-four-clean-fixed-resonance-finite/README.md#the-changing-nonfixed-clock-must-be-third-and-change-before-the-fourth) reads
\[
                    k_a-J(a)=5(a-h)(u_a-B(a))/4 .
\]
It uses the nodal polynomial on \(0,1,2,h\), so repeated earlier \(H\)-classes are allowed. Therefore \(q_a=S(a)\), without any assumption that \(a\) is aligned. Its rank-one fibre retains this same value on repeats.

Until a fifth label appears, the corrected primitive of \((S,q)\) thus takes its scalar value \(I_S(z)\) at any target with all predecessors as above. Its two early values on \(h\) prove that on that entire fixed fibre it equals \((I_S(h)/J(h))k\), by the same two-row independence. By integration by parts,
\[
                             I_S(h)=2I_J(h)>0.
\]
Hence the putative first departure at \(H\) cannot occur while only those four labels have appeared. A truthful positive fixed row outside \(H\) would require \(I_S(Y/s)=0\). The checker excludes this for every fixed \(Y\ne H\) in all **750** donor, scale, \(H,Y\) choices; it uses the scalar identity \(I_S(y)=y^3[h(3y^2-15y+20)-y(y-2)(2y-5)]/48\). This reasoning also applies if only three of the four labels have appeared yet. Thus both \(a,b\) do occur before either stop. All five sampled rows are nonterminal, even if \(H=1\).

## Four necessary columns on five physical labels

Use the five original label samples \((1,2,h,a,b)\), taking first occurrences. On the two observed classes at \(2,h\), the fifth-grade \(q\) is constant and \(q_2=1/3,\ q_h=J(h)\ne0\). A grade-six expression constant on both observed pairs must on these rows belong to
\[
                         \langle g,Zg,q,Zq\rangle.
\]
Indeed replacing \(\chi\) by \(q\) retains the clean representation \(vQ_3(Z)+qD_1(Z)\). Constancy at those pairs forces \(Q_3(2)=Q_3(h)=0\). No such constancy is being assumed at a future third independent class on \(H\).

Let \(N(z)=z(z-1)(z-2)(z-h)(z-a)\), and let \(U_g(z)\) be the degree-at-most-five polynomial interpolating the five actual \(g\)-values and zero at the origin. Four columns in this four-dimensional space are
\[
                     F(sz),\quad I_N(z),\quad I_S(z),\quad I_{U_g}(z).
\]
The first is the stage marker on nonterminal samples; the others are actual corrected primitives of \((N,0),(S,q),(U_g,g)\). Each sampled input need only match its polynomial on *predecessors* of that sample. In particular no value for \(q_b\) is presumed. At the earlier pairs at \(2,h\), the same matching proves equal values across both original classes for all four columns.

Here \(g_1=(1-h)/4\) and \(g_2=g_h=0\). The two remaining labels \(sa,sb\) are both Gaussian: if \(e\) is Gaussian, \(s=e/2\) is the extra point; otherwise \(e=2s\) is extra and \(s\) an outer Gaussian. For the Gaussian weights \(\omega\) (zero off that triple), take \(U=g_a\); the necessary zero Gaussian mean fixes \(g_b=-(\omega_sg_1+\omega_{sa}U)/\omega_{sb}\). Hence the fourth primitive column is affine in \(U\). If \(s\) is not Gaussian then \(U\ne0\): otherwise \(g\) would be supported only at the one numerical label \(s\), contrary to the independence of \(g,Zg\) resulting from the four independent cubic marks.

For any one of the four columns \(M\), the affine function \(D_M\) with \(D_M(2)=3M_2, D_M(h)=M_h/J(h)\) is forced by membership. Then \(M_i-D_M(i)q_i\) at \(i=1,a,b\) must equal \(g_i\) multiplied by an affine polynomial in \(i\). The three-row collinearity determinant is exactly the [five-label elimination formula](../erk12-late-surplus-one-adjoint-four-clean-fixed-resonance-finite/README.md#a-five-row-calculation-on-the-original-tableau): writing \(V=q_b\), it is
\[
 \begin{split}
 B_M &=(a-1)g_1g_aM_b+(1-b)g_1g_b[M_a-D_M(a)S(a)]\\
     &\hspace{16mm}+(b-a)g_ag_b[M_1-D_M(1)S(1)]\\
     &=(a-1)g_1g_a D_M(b)V .
 \end{split}
\]
Thus \(D_M(b)B_L-D_L(b)B_M=0\) for all six pairs of columns, even if a cofactor or multiplier vanishes. Their degrees in \(U\) are at most two for two constant columns, three for a pair with \(I_{U_g}\). If \(\omega_s=0\), then \(g_b\) is proportional to \(U\) and every \(B_M\) is divisible by \(U\); remove only this explicitly nonzero factor and decrease the caps by one.

The exact-at-a-place replay gives gcd one for **all 300 systems**: five donors, five scales, six positive fixed \(H\)'s, and both chronological orders of the remaining Gaussian labels. All denominators are units at the common split place above \(10{,}000{,}019\); at least one polynomial retains its proven characteristic-zero degree cap in every system. Its leading unit forces any putative common characteristic-zero amplitude to be algebraic and integral at an extension of the place. It would reduce to a common zero, contrary to the unit gcd. The uncontrolled amplitude \(V\) was eliminated without being reduced. This excludes the two-disagreement case.
