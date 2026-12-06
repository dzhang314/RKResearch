# Two possible fixed-cubic rank profiles at twelve clocks

**Theorem.** In the real nineteen-stage neutral aligned, full-spread late-surplus, head-one single-clock second-adjoint chart, assume an interior three-pool donor and twelve numerical abscissae. Precisely the following alternatives remain necessary:

* two cubic-varying clean labels: the nonfixed resonance \(e=2s\) has local rank two, the other label is **fixed of local rank three**, and all other numerical labels have rank one;
* three cubic-varying clean labels: exactly **one** is fixed, the other two (including \(e\)) are nonfixed, each has local rank two, and all remaining labels have rank one.

Here rank is the dimension of the space spanned by the restrictions of the original sixth-grade features to the stages of that numerical fibre. Neither alternative is asserted to occur. The eleven-clock case and the unrestricted stage interval are unchanged.

The [previous theorem](../erk12-late-surplus-one-adjoint-small-clock-fixed-cubic-required/README.md) requires a fixed clean cubic disagreement. The [clock catalogue](../erk12-late-surplus-one-adjoint-fixed-resonance-free-clock-exclusion/README.md) gives four nonfixed clean labels \(N\) (three Gauss points and one additional point) and the nonfixed \(e\in N\), with a purely dirty stage-two clock \(f\) different from every clean label. There are three dimensions in excess of the twelve labels. A fixed rank-two cubic-varying fibre has precisely two cubic values \(0,v_*\ne0\), and every defect is proportional to the cubic there: the fixed weighted evaluation has nonzero mass and kills the defects, including \(v,v^2\), while \(1,v\) span local features. Both values must occur. In particular only **one** nontruthful profile at such a fixed label can precede the first truthful positive fixed row. Other fixed labels of rank one are individually truthful. All abscissae in this finite catalogue are nonnegative.

## The common first-departure argument

Use normalized \(z_i=c_i/s,Z=C/s,L=A/s,\theta=f/s\) and the actual defects \(v,\chi\), as in the linked results. Set
\[
 u=(Z-2I)v,\quad B(z)=z^2(z-2)^2/4,\quad
 K(z)=-z^2(6z^2-23z+21)/12,\quad
 J(z)=5I_B(z)/4,\quad k=\chi+(Z+7I)u/4 ,
\]
where \(I_S(z)=\int_0^zS(x)\,dx\). The first cubic and quartic nodal identities force \(u=B,\chi=K\) through four distinct nonzero clean labels as long as each preceding label keeps its initial \((u,\chi)\) and the origin is unchanged. At the resonance multiple cubic values are harmless: \(u=0\) there and the two early classes have \(\chi=1/3\). If the origin can change its cubic, it cannot do so before the fourth nonzero label: with only \(1,2\) the cubic nodal polynomial forces zero there; with a third aligned label \(x\), the quartic relation \((x-z)(z-2)(z^3-2z^2-4v)=0\) again forces zero at the origin. These are the [original first-four and origin calculations](../erk12-late-surplus-one-adjoint-four-clean-fixed-secondary-exclusion/README.md#why-a-fixed-secondary-abscissa-is-impossible).

If the first mismatch \(\delta=u_w-B(w)\ne0\) occurs after four aligned nonzero profiles, its original row gives \(k_w=J(w)\), since on clean rows
\[
        k_i-J(z_i)=\tfrac54\!\sum_{j<i,\ {\rm clean}} L_{ij}(u_j-B(z_j)).
\]
Thus \(\chi_w-K(w)=-(w+7)\delta/4\). On the four aligned profiles the five columns \(u,Zu,Z^2u,\chi,Z\chi\) have rank four. The [original five-profile rank test](../erk12-late-surplus-one-adjoint-four-clean-fixed-secondary-exclusion/README.md#a-first-mismatch-at-the-origin-is-also-detectable) gives rank five after adjoining this first mismatch, even when it is a changed origin (the zero-polynomial test has kernel evaluation \(2xy\delta\) there). On clean stages, every grade-six vector constant on the two early resonance classes has its representation in these five columns. In particular, writing \(Y,V\) for the corrected primitives of \((K,\chi)\) and \((zB,Zu)\), respectively, the vector
\[
                   E=2Y+3V-(2Z-14I/5)k
\]
is zero on all five profiles by \(2I_K+3I_{zB}=(2z-14/5)J\). Hence **its five coefficients are all zero**: on the entire tableau \(E=a d\), where \(d\) is the quadratic defect. If the only prior clean mismatches are copies of this same \(w\)-profile and earlier dirty \(\chi=0\), a subsequent clean row at \(l\) therefore gives
\[
                 0=E_l=2(w-l)(k_l-J(l)).
\]
This includes a repeat on another label and the origin. In particular, a prefix with the four aligned profiles plus at most two other profiles at distinct numerical labels still has \(k=J\) throughout. If no mismatch occurred before the last of these profiles this follows directly from the row identity. A repeat of an already sampled \((u,\chi)\)-profile keeps its value.

The [corrected primitive](../erk12-late-surplus-one-adjoint-four-clean-fixed-secondary-exclusion/README.md#the-same-primitive-controls-even-a-rank-three-resonant-fibre)
\[
                T=I_J(\mathbf z)-LJ(\mathbf z)+Lk-2J(\theta)v/\theta
\]
equals \(I_J(z)\) at any clean target when its earlier clean \(k=J\) and dirty \(\chi=0\). It is a grade-six defect. On every clean resonance stage \(T=\chi\), including in rank three, by evaluating both early resonance classes: \(I_J(2)=J(2)=1/3\). Moreover \(I_J(z)=z^4((z-3)^2+1)/96>0\) whenever \(z\ne0\). Thus, under that antecedent, neither a truthful positive row nor a changed \(\chi\ne1/3\) on the resonance is possible.

## Two fixed disagreements among three are impossible

Both fixed disagreements would have rank two, the dirty fibre rank one, and no other changes in grade-six data away from the nonfixed resonance. Stop at the first truthful positive fixed row. If the fixed disagreements are both positive, the eligible positive clean labels before it are the four nonfixed ones plus the two fixed nontruthful classes. Each has only one \((u,\chi)\)-profile there. If a fixed disagreement is at zero, there are instead at most five distinct positive labels and a possible changed origin. The origin cannot change before the fourth positive label by the original nodal relations. Thus after the first four aligned profiles there are at most two different numerical sites that can deviate. The preceding rank argument gives \(k=J\) at all clean predecessors in either case. This contradicts the primitive at the stop.

## Two disagreements: one spare dimension

Call the fixed disagreement \(H\). Suppose for contradiction it has only rank two; the two varying labels then consume only two surplus dimensions. There is precisely one more. We consider separately each placement, without assuming a fifth-grade change is a cubic change.

**At the resonance.** Stop at the first truthful positive row or the first \(\chi\ne1/3\) there. Either a stage on the fixed nontruthful class at \(H>0\) or the changed origin for \(H=0\) can join the four ordinary nonfixed profiles before the stop. Thus there are at most five relevant profiles beyond the initial origin, with the first four aligned. All predecessors have \(k=J\), dirty \(\chi=0\); the primitive forbids either stop.

**On dirty stages.** Stop at the first truthful positive row or the first dirty row with \(\chi\ne0\). The same clean count again leaves at most one mismatch, at a profile \(w\). On the dirty target, subtract stage two of the same clock \(\theta\). Its positive-degree clean scalar moments through degree three vanish, its quartic moment is \(4\chi_i/5\), and its total dirty incoming weight is zero; these are the [original dirty moment subtractions](../erk12-late-surplus-one-adjoint-thirteen-dirty-rank-exclusion/README.md#a-nonzero-dirty-fifth-grade-value-must-intervene-before-every-positive-fixed-row). Consequently with no earlier mismatch \(\chi_i=0\); if there is one, its pooled coefficient \(\lambda\) satisfies \(\lambda\delta=4\chi_i/5\). The five-profile argument gives \(E_i-E_2=0\). On the other hand the two corrected primitives change, relative to stage two, by \(-(w+7)\lambda\delta/4\) and \(w\lambda\delta\) respectively: before the stop all dirty marks vanish and at all clean predecessors except the mismatch both inputs match their scalar polynomials. Since \(k_i=\chi_i\) and \(k_2=0\), the difference is \(2(w-\theta)\chi_i\). All clean abscissae differ from \(\theta\) by purity. Dirty change is impossible, and the positive truthful stop is already forbidden.

**On a fixed label \(R\ne H\).** Its clean cubic is constant, hence zero by the fixed mass. Only \(\chi\) can change on this fibre. If \(R>0\), stop at the first truthful positive row or the first row at \(R\) on which \(\chi\) differs from its *first* value there. Until then there are the four nonfixed labels, at most a single nontruthful \(H\)-profile, and one \(R\)-profile. As before the first four aligned profiles and the last two account for all, including a potential changed origin when \(H=0\). Thus \(k=J\) at earlier clean stages. At the first and the putatively changed \(R\)-row \(T=I_J(R/s)\ne0\). On this fibre \(v=0,d=0\), so the grade-six expression of \(T\) is a fixed scalar times \(\chi\). Its multiplier cannot be zero and the two \(\chi\)'s must agree. The truthful stop is impossible as before.

If \(R=0\), then \(H>0\), the ordinary origin has \(u=0,\chi=0\), and at most five positive clean labels are available. Stop at the first origin with \(\chi\ne0\) or first truthful positive row. With no earlier mismatch the quartic identity gives \(\chi=0\) at zero. A sole possible mismatch \(w\) is positive, after the four aligned positive profiles, and \(E_0=2w\chi=0\) in the potentially changed origin row. This precludes the origin stop also.

**On a nonfixed label \(R\ne e\).** Here \(v_R\) is constant, but need not be zero. Stop at a truthful positive row or the first change in \(\chi\) at \(R\). All preceding clean profiles are single-valued in \((u,\chi)\) except possibly the changed fixed origin if \(H=0\). Only the four nonfixed labels and the sole nontruthful \(H\)-class are eligible, so there is at most one mismatch \(w\) after the first four aligned profiles. The truthful stop is impossible. Without any earlier mismatch the changed row itself would still have \(k_R=J(R/s)\), the same as its first class. If \(w\ne R/s\), then \(E\) at the changed row likewise implies this equality. Therefore \(H>0\) and the first mismatch is **the first occurrence of \(R\), fifth among distinct positive clean labels**. (For \(H=0\) only four positive labels exist before the stop, all aligned.) Both occurrences of \(R\) in question share the same \(u_R\); both give \(T=I_J(R/s)\).

Write \(r=R/s\), \(F(x)=x(132x^5-330x^4+300x^3-120x^2+20x-1)\), and use subscripts \(m,T\) for coefficients in the two clean representations \(uQ_2(Z)+\chi D_1(Z)\) of the original marker \(m=F(\mathbf c)-\mathbf e_{19}\) and primitive \(T\). Both are unchanged across these two different \(\chi\)-classes at \(R\), hence \(D_m(r)=D_T(r)=0\). The two early classes at \(e\) give \(D_m(2)=3F(e),\ D_T(2)=1\). This determines both affine polynomials. At the other three labels \(z\) of the four aligned ones (excluding 2) the quadratic coefficients must obey
\[
 Q_m(z)=\frac{F(sz)-K(z)D_m(z)}{B(z)},\qquad
 Q_T(z)=\frac{I_J(z)-K(z)D_T(z)}{B(z)} .
\]
Every denominator is nonzero by the strict stage chronology. Even when \(H=1\) the observed prefix lies before the terminal stage, so the marker on it is precisely \(F(sz)\). Interpolating the two quadratics at \(r\), the actual \(R\)-row then requires
\[
                  F(R)Q_T(r)-I_J(r)Q_m(r)=0 ,
\]
with no division by a fitted coefficient or cubic amplitude.

The checker exhausts all five interior donors, ten possible scale pairs per donor, every possible positive fixed \(H\) (if \(s\) is fixed it must equal \(H\)), and every nonfixed \(R\ne s,e\). The test on all **375** admissible placements is nonzero at the common place over \(10{,}000{,}019\). All node differences, scalar denominators and cubic factors divided by are units there; all fixed nodes and both Gaussian orientations are accounted for. Characteristic-zero vanishing would imply vanishing at this place. This excludes the last placement outside \(H\) itself. The theorem follows; it neither eliminates rank-three fixed fibres with genuinely different profiles nor rules out the remaining three-disagreement profile.
