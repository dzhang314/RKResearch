# Thirteen abscissae require two genuinely different cubic profiles

**Theorem.** In the real, neutral, aligned, full-spread late-surplus nineteen-stage order-twelve chart with one length-one adjoint escape and a single-clock second adjoint, suppose there are thirteen distinct numerical abscissae. At **each** of the two rank-two fibres, the cubic defect takes at least two different values. Having two different fifth-grade values but just one cubic value on the second fibre is impossible, whether that fibre is fixed, nonfixed, or the origin. This does not assert existence with two varying cubics, does not cover the other nineteen-stage charts, and leaves the unrestricted real interval 19–20 unchanged.

The [solitary clean-fibre theorem](../erk12-late-surplus-one-adjoint-thirteen-dirty-secondary-exclusion/README.md) leaves one nonfixed, entirely dirty, rank-one label \(f=c_2\); the other twelve labels are clean. Seven are fixed. Normalize the first nonzero clean abscissa \(s\) to 1 by \(Z=C/s,\ L=A/s\); lowercase \(z_i\) denotes a diagonal entry of \(Z\). The first exceptional label is the nonfixed early cubic resonance 2. Write \(r\ne2\) for the second. Suppose the normalized cubic \(\mathbf v\) is constant on \(r\). Its fifth-grade mark \(\boldsymbol\chi=LZ\mathbf v+4\mathbf v/3\) must then vary there, by the [sixth-grade space formula](../erk12-late-surplus-one-adjoint-fourteen-all-solitary-exclusion/README.md):
\[
 F_6=\mathbb R\mathbf d+\mathbf v\,\mathcal P_3(Z)+\boldsymbol\chi\,\mathcal P_1(Z),
 \qquad \dim F_6=7 .
\]
Here \(\mathbf d\) is the quadratic defect; it is zero on all clean rows and a single nonzero constant \(d_f\) on dirty rows.

## The only places that can supply a second integration

Use the quartic source of the [commutator argument](../erk12-late-surplus-one-adjoint-thirteen-rank-three-resonance-exclusion/README.md#a-global-identity-from-the-first-actual-discrepancy):
\[
 P(X)=X^2(X-2)/4,\quad B(X)=(X-2)P(X),\quad
 K(X)=-X^2(6X^2-23X+21)/12,
\]
\[
 S_i=B(z_i)-B(f/s)d_i/d_f-(z_i-2)v_i,\qquad \mathbf U=L\mathbf S .
\]
Its scalar model is \(B\). Write \(I_T(Y)=\int_0^Y T(X)\,dX\). On any individually truthful fixed row,
\((L\mathbf S)_i=I_B(z_i)\) and \((L^2\mathbf S)_i=I_{I_B}(z_i)>0\) for \(z_i\ne0\); the positivity is valid for either sign. At every fixed fibre the corresponding compensated averages agree with these same quantities.

Constancy of the cubic away from 2 gives the four aligned distinct nonzero clean labels \(1,2,x,y\), by the first-four calculation in the cited commutator proof. Their first representatives have \((z-2)v=B(z),\ \chi=K(z)\); at 2 both early distinct cubic classes have \(\chi=1/3\). Representatives on those labels always have \(S=0\). The same holds at the clean origin: its cubic is constant there and vanishes at stage one. All four nonzero labels are nonfixed, since \(1,x,y\) have nonzero cubic and any *constant* cubic on a fixed fibre must be zero by its nonzero compensated mass. This leaves precisely one more nonfixed clean label \(b\).

For clarity, the global commutator criterion needs only those initial observations, not a rank-three fibre. Some \(S\ne0\) must precede a truthful nonzero fixed row. Its first occurrence has abscissa \(a\ne0,2\); it need not be nonfixed. Earlier clean \(\chi\)-values agree with \(K\) up to that stage by the exact input formula, and dirty \(\chi\) is zero by rank one. The degree-six columns \((ZL-LZ-L^2)\mathbf S\) and \(\mathbf G\) of the [fourteen-abscissa proof](../erk12-late-surplus-one-adjoint-fourteen-all-solitary-exclusion/README.md#a-second-independent-column-will-exceed-the-rank) vanish on six independent initial evaluations (dirty stage, \(1,2,x,y\), and the second early cubic at 2). At the first \(S_a\ne0\), the former is zero and the latter is \(-S_a a(a-2)/4\ne0\), using only alignment on the predecessors. The kernel has dimension one, so
\[
                       (ZL-LZ-L^2)\mathbf S=0 .                    \tag{1}
\]
If all earlier \(U\) vanish and all earlier nonzero \(S\) are at a single label \(a\), (1) forces \((z_i-a)U_i=0\).

**Fixed \(r=0\).** Before the first positive fixed label the only possible nonzero \(S\) occur at \(b\). There \(U=0\) on first appearance and hence always, by rank one. Equation (1) prevents a first nonzero \(U\) anywhere else, including on a later occurrence at the origin. This contradicts \(L^2\mathbf S>0\) at that fixed stage.

**Fixed \(r\ne0\).** Let \(Y\) be the first physical occurrence of a positive fixed label other than \(r\). It is individually truthful. Apart from \(b\) and \(r\), all earlier \(S\) vanish and all earlier \(U\) vanish: the rank-one evaluations and both resonance classes have \(U=0\) on their initial representatives. Both \(b\) and \(r\) have \(U=0\) on first appearance: before the second new label, possible nonzero \(S\) are confined to just the first, and until a repeat of \(r\) all \(U=0\); if \(r\) repeats first, the first \(b\) still has \(U=0\) **or** it already follows that a second \(r\) was necessary. In particular, a second \(r\) must precede \(Y\): without one, \(U\) can never first be nonzero. Moreover \(U\) vanishes on every predecessor of the first two \(r\) stages. Indeed before the second \(r\), \(b\) either has not appeared or its first \(U=0\) has propagated by rank one. Thus \(L^2\mathbf S\) vanishes at both early \(r\) stages.

Before \(Y\) we have at least nine distinct physical rows: the origin, \(f\), four nonfixed clean labels, the extra early resonance class, and the first two \(r\) stages. All five other positive fixed labels contribute compensated scores outside those nine. Four distinct zero-compensated pivots also occur outside those nine: each precedes in reverse order the second distinct compensated interior score, and at least four interior labels other than \(r\) first appear at or after \(Y\) in forward order. See the [physical pivot chronology](../erk12-late-surplus-one-adjoint-neutral-order-six-prefix/README.md#recover-an-actual-explicit-method-from-a-clock-fibre). Count the first physical appearance of \(b\) separately, wherever it lies. It is not one of those five fixed scores and cannot be any of the four pivots: each is the leading reverse coefficient of a vector in the clockwise sum-zero space \(K\) (the single-clock second adjoint or one of the three localized first-adjoint vectors). A nonzero leading coefficient needs a second nonzero entry on that same fibre **later** in reverse, hence **earlier** physically. Thus \(9+5+4+1=19\) leaves no other slot for a nonzero compensated \(r\)-score. At each such score \(L^2\mathbf S=0\), contradicting the compensated evaluation \(I_{I_B}(r)>0\) of nonzero mass.

**Nonfixed \(r\).** Now all positive fixed stages are individually truthful. Before the first such stage the only possible nonzero \(S\) occurs at \(b\). By (1) the first nonzero \(U\), necessary for the positive double integral, must also be there. Since \(U=0\) at its first representative, \(b\) must be the exceptional \(r\). Write
\[
       \Delta=(b-2)v_b-B(b)\ne0 .
\]
The value \(v_b\) is the same on every repeat by hypothesis. The first \(b\) has \(\chi_1=K(b)-(b+7)\Delta/4\); this follows by applying the original input formula with all earlier \(S=0\). There is a first later \(b\) with \(\chi_2\ne\chi_1\), before the fixed stage. We next derive a contradiction from these two physical evaluations.

## Two ranks on a single fibre

Put \(e=x+y,\ m=xy,\ M(X)=X(X-1)(X-2)(X^2-eX+m),\ N=XM,\ k=M(b)/\Delta\). For \(T\in X^2\mathcal P_4\), write uniquely \(T=BQ+KD\) with \(\deg Q\le2,\deg D\le1\). Its grade-six defect column is \(\widehat T=(Z-2I)\mathbf v\,Q(Z)+\boldsymbol\chi\,D(Z)\), notation denoting pointwise multiplication by the scalar polynomials. For the two genuine columns \(L\boldsymbol\chi+\mathbf v\) and \(LZ(Z-2I)\mathbf v-2\mathbf v/3\), respectively, the incoming clean data at \(0,1,2,x,y\) are the evaluations of
\[
                       f_0=K,\qquad f_1=XB-M/4 .
\]
Both have degree at most four. For an incoming clean polynomial \(f(X)=\sum_{j=1}^4 c_j X^j\), the actual transfer on a clean output with abscissa \(z\), excluding dirty inputs, is
\[
 I_f(z)+[2c_1+4c_2/3+(2-z)c_3]v
       +(4c_4/5)[\chi-(4/3+z^2-2)v].
\]
This is the [original clean moment formula](../erk12-late-surplus-one-adjoint-fourteen-clock-exclusion/README.md#three-genuine-sixth-grade-vectors-give-three-linear-equations). Add respectively \(+v\) and \(-2v/3\); denote the result on \(v=P,\chi=K\) by \(F_j(X)\). Both are in \(X^2\mathcal P_4\); both transfers at 2 are independent of its cubic value. Subtract \(\widehat F_j\) from the two genuine columns to get \(\mathbf G_0,\mathbf G_1\). These two and \(\widehat N\) vanish on the six initial independent evaluations above. Thus their evaluation matrix on *any* two further rows has rank at most one.

For clarity, for each column use as its evaluation pair the first \(b\)-value divided by \(\Delta\) and the difference on the two \(b\)-rows divided by \(\chi_2-\chi_1\). At the second row the possible error in the incoming polynomial is confined to earlier \(b\) stages, all of which have \(\chi_1\). Their total coefficient is \(4(\chi_2-\chi_1)/(5\Delta)\): on a clean row
\[
              L\mathbf S=I_B(z)-\tfrac45\bigl[\chi+(z+7)(z-2)v/4\bigr],
\]
and the only nonzero source is \(S_b=-\Delta\). The differences between the original incoming values on that source and \(f_0(b),f_1(b)\), divided by \(\Delta\), are respectively \(-(b+7)/4,\ b+k/4\). Substitution in the displayed transfer gives these three pairs:
\[
\begin{split}
 \mathbf G_0 &: \bigl(b(b-2)/4,\ -6(b-1)/5\bigr),\\
 \mathbf G_1 &: \bigl(-(be-2b-m)/4,\ (4b+e+k-6)/5\bigr),\\
 \widehat N &: \bigl(bk+Q_N(b)-(b+7)D_N(b)/4,\ D_N(b)\bigr).
\end{split}
\]
Here \(D_N(X)=12(4-2e+m)(X-2)\), and \(Q_N=(N-KD_N)/B\). The first column paired with each of the other two now has zero determinant. After scaling by nonzero rational constants the resulting two equations are
\[
\begin{split}
0={}&-4b^3+5b^2e-b^2k+2b^2-4be+2bk-6bm+6m,\\
0={}&2b^3e-b^3m+4b^3-16b^2e+2b^2k+4b^2m+16b^2+4be-2bk+6bm-4m .
\end{split}                                                        \tag{2}
\]

## The first truthful row makes the product of two nonzero abscissae zero

Let \(Y\) now denote the normalized abscissa of the first positive fixed stage. Write \(\alpha\) for its total incoming coefficient on the numerical fibre \(b\). Every predecessor with nonzero \(S\) belongs to \(b\), with the same \(S=-\Delta\); all other predecessors are on the five roots of \(M\) or on the dirty fibre. Truthful evaluation of \(L\mathbf S,LZ\mathbf S\) gives \(-\alpha\Delta=I_B(Y)\) and \(b I_B(Y)=I_{XB}(Y)\). Truthfulness of the clean polynomial \(M\) gives \(\alpha M(b)=I_M(Y)\): the total incoming dirty coefficient is zero by truthfulness of \(L\mathbf d\). Consequently
\[
 b=\frac{Y(5Y^2-24Y+30)}{2(3Y^2-15Y+20)},\qquad
                    I_M(Y)+k I_B(Y)=0.                              \tag{3}
\]
After the substitution for \(b\), (2) and the last equation of (3) divided by \(Y^2\) are three *linear* equations in \(e,m,k\). Their determinant is
\[
 \frac{-5Y^3(Y-2)^3(Y^2-6Y+10)^2(5Y^2-24Y+30)}
 {128(3Y^2-15Y+20)^5}
 (25Y^6-390Y^5+2588Y^4-9312Y^3+19116Y^2-21200Y+9920).
\]
The known fixed \(Y\ne0,2\); exact Sturm counts exclude real roots of the sextic or of the three quadratic factors. The unique solution, verified by direct substitution, is
\[
        e=2,\qquad m=0,\qquad k=-10(Y-2)^3/(3Y^2-15Y+20).
\]
This is impossible because \(m=xy\) and both early abscissae are nonzero. This proves the claimed exclusion. The independent runnable symbolic checks accompany the written argument; this is not a new Lean proof.
