# At thirteen abscissae the next cubic disagreement must come before the fourth clean abscissa

**Theorem.** Consider the real neutral, aligned, full-spread late-surplus nineteen-stage order-twelve chart, with one length-one adjoint escape, single-clock second adjoint and thirteen distinct numerical abscissae. Its two rank-two fibres must be the **second and third distinct nonzero clean abscissae**, both nonfixed. Both must already exhibit two different cubic values **before the fourth distinct nonzero clean abscissa first appears**. In particular the secondary cubic disagreement cannot be at any fixed abscissa, including zero. No admissible tableau is asserted to realize this remaining chronology; the unrestricted real ERK12 interval remains 19–20.

We use the [secondary cubic theorem](../erk12-late-surplus-one-adjoint-thirteen-secondary-cubic-required/README.md). There are seven fixed labels, five nonfixed clean labels, and one nonfixed purely dirty label. Both exceptional fibres are clean and cubic-varying. At either one the local space is spanned by \(1,v\), where \(v\) is the normalized cubic; this has **exactly two** distinct values since \(v^2\) belongs to the same space. Every quantity through grade six is thus determined there by its values on the two classes. Write \(z=c/s,\ Z=C/s,\ L=A/s\) as in that proof; the first and second distinct nonzero clean abscissae are \(1,2\). There are already two different cubics at 2 before the third such abscissa. The other rank-two label will be denoted \(r\).

## A first discrepancy, and the extra stage it needs

Keep \(P=X^2(X-2)/4,\ B=(X-2)P,\ K=-X^2(6X^2-23X+21)/12\) and \(I_f(Y)=\int_0^Y f(X)\,dX\). The actual \(\mathbf S\) is zero on dirty stages and \(S_i=B(z_i)-(z_i-2)v_i\) on clean stages; \(\mathbf U=L\mathbf S\). Their scalar models are \(B\) and \(J=I_B\). Every individually truthful nonzero fixed stage \(Y\) needs an earlier nonzero \(U\), since \((L\mathbf U)_Y=I_J(Y)>0\), for either sign of \(Y\).

Here are the precise prefix facts we need.

1. Before the third distinct nonzero clean label \(x\), all the clean inputs have \(S=0\), including both early cubic classes at 2. At the first \(x\), \(v=P(x)\) and \(S=0\). As long as earlier clean inputs at \(0,1,2,x\) remain aligned, the exact [quartic identity, equation (5)](../erk12-late-surplus-one-adjoint-solitary-gaussian-exclusion/README.md) on the current clean row is
   \[
                       (x-z)(z-2)(z^3-2z^2-4v)=0 .
   \]
   This identity uses the single dirty fibre and the previously determined quartic multiplier; the [virtual intercept proof](../erk12-late-surplus-one-adjoint-solitary-offgauss-four-clean/README.md) does not need an actual zero cubic at 2. Hence until a fourth distinct nonzero clean label occurs, *only* a repeat at \(x\) can first change \(S\); in particular a repeat at 1 or 0 cannot. If there is no such early change, the fourth distinct nonzero clean label \(y\) has \(v=P(y)\). This does not assume anything about later repeats. Until the first nonzero \(S\), all earlier clean \(\chi\)-values equal \(K\), by the actual input identity used in the secondary cubic theorem.
2. In this four-aligned-label situation the early dirty stage and five clean evaluations \(1,2,2,x,y\) have rank six on \(F_6\), which itself has dimension seven. If the first \(S\ne0\) occurs at a nonzero label \(a\), then \(a\ne2\), and the [first-discrepancy test](../erk12-late-surplus-one-adjoint-thirteen-rank-three-resonance-exclusion/README.md#a-global-identity-from-the-first-actual-discrepancy) proves on **every** original row
   \[
                       (ZL-LZ-L^2)\mathbf S=0.                       \tag{1}
   \]
   Indeed both this column and the corrected transfer \(\mathbf G_0\) vanish on the six initial evaluations. At that first discrepancy the commutator is zero, whereas \((G_0)_a=-S_a a(a-2)/4\ne0\). The preceding aligned input suffices; \(a\) need not be a new numerical label. If all earlier \(U\) vanish and all earlier nonzero \(S\) are at just \(a\), (1) forces \((z_i-a)U_i=0\). Also \(U=0\) on every stage in the primary resonance, since it is zero on its two initial cubic classes.
3. There is a corresponding test when the first mismatch occurs on a repeat **at zero** and all nonzero clean predecessors are among \(1,2,x,y\). Use \(\mathbf G_1\), the corrected sixth-grade transfer of \(Z(Z-2I)\mathbf v\) from the [secondary cubic theorem](../erk12-late-surplus-one-adjoint-thirteen-secondary-cubic-required/README.md#two-ranks-on-a-single-fibre). Its first-discrepancy value at \(a\), before any incoming discrepancy, is \(-\Delta(a(x+y)-2a-xy)/4\) for \(\Delta=-S_a\). This formula evaluates without division by \(a\); at \(a=0\) it is \(xy\Delta/4\ne0\). The input interpolant \(XB-M/4\), for \(M=X(X-1)(X-2)(X-x)(X-y)\), is correct on every preceding clean row under the stated restriction. Again the commutator is zero there, so (1) holds everywhere.

## Fixed secondary labels cannot supply a nonzero second transfer

Suppose first that \(r\) is a nonzero fixed label. On this fibre every sixth-grade defect is a multiple of \(v\): the local affine expression in \(v\) has zero intercept, by the compensated evaluation of nonzero mass which kills all defects, including \(v\). In particular \(v^2=\rho v\); the two cubic values are \(0,\rho\ne0\), and every stage in the zero class is individually truthful. Every other positive fixed label is rank one and individually truthful. Before the first truthful positive fixed stage, therefore, all clean labels except 2 have only **one** observed profile each: \(r\) can contribute only its nontruthful class. At most six distinct nonzero clean labels are then available, the five nonfixed labels and \(r\).

By item 1 the first four are aligned, if they are reached; a truthful positive stage cannot be reached any earlier, as all previous \(S\) would vanish. At most two further single-profile labels remain. The first \(S\ne0\), necessary to produce nonzero \(U\), is at one of them, so (1) holds. Neither can provide a first nonzero \(U\): on its first appearance the first has no earlier source, and the second has at most the other numerical source, so (1) makes its \(U\) zero too. Repeats preserve these values. This contradicts the required \(I_J(Y)>0\).

If \(r=0\), all positive fixed stages are individually truthful. By item 1 no secondary change is possible before four aligned nonzero labels have been seen. Besides those four, prior to the first positive fixed stage the only possible new profiles are the fifth nonfixed clean abscissa \(b\) and the second cubic class at 0. If the first nonzero \(S\) is at \(b\), use item 2. If it is at 0 before \(b\), use item 3. In either case (1) prevents a first nonzero \(U\) on either new profile: until both have occurred there is at most the *other* numerical source, and afterwards the values are determined by the established classes. If \(b\) has already occurred aligned before the first nonzero \(S\) at 0, all five nonfixed labels have \(U=0\) permanently, and both classes at 0 then have \(U=0\) as well. This case needs no commutator. All alternatives contradict the first truthful positive stage.

## A nonfixed secondary label among the first four

Suppose \(r\) is nonfixed and the two distinct cubic classes at the third clean abscissa did not already appear before the fourth. The four labels \(1,2,x,y\) are aligned by item 1. No positive fixed label can be first reached among these four, or even before an actual nonzero \(S\): the positive fixed stages are individually truthful. If \(r\in\{1,x,y\}\), the only two possible subsequent new profiles before the first positive fixed stage are the second class at \(r\) and the fifth nonfixed clean abscissa \(b\). The first \(S\ne0\) occurs on one of these two nonzero labels, so (1) holds. At either profile's first occurrence the only possible earlier nonzero \(S\) is on the other label; hence neither can provide a first nonzero \(U\). Again \(I_J(Y)>0\) is impossible.

It remains to exclude \(r=b\), so the secondary fibre itself is the fifth distinct nonzero nonfixed clean label. This is the one case where the preceding commutator argument is insufficient: two nonzero successive transfers at the *same* new label are possible.

## At the fifth abscissa both cubic classes must appear before the first fixed stage

At every other nonfixed label \(S=U=0\). This includes both primary resonance classes. At the first \(b\), put \(\Delta=(b-2)v_1-B(b)\). Its predecessors have \(S=0\), hence \(U_1=0\) and \(\chi_1=K(b)-(b+7)\Delta/4\). At the first positive fixed stage \(Y\), \(I_J(Y)>0\) requires the other \(b\) class already to have appeared with \(U_2\ne0\). Also \(\Delta\ne0\), since otherwise \(S\) would have vanished before that second class, making \(U_2=0\) too. Define
\[
 d=(b-2)(v_2-v_1),\quad h=\chi_2-\chi_1+(b+7)d/4,\quad
 e=x+y,\quad m=xy,\quad k=M(b)/\Delta,\quad n=kd/h .
\]
Then \(U_2=-4h/5\) by the exact clean transfer. In particular none of \(d,h,k,n\) is zero.

Retain the columns \(\mathbf G_0,\mathbf G_1,\widehat N\) from the [secondary cubic theorem](../erk12-late-surplus-one-adjoint-thirteen-secondary-cubic-required/README.md#two-ranks-on-a-single-fibre), with \(N=XM=BQ_N+KD_N\). Each vanishes on the six independent initial evaluations, so their two \(b\)-reads give a matrix of rank at most one. For each column take the first read divided by \(\Delta\) as the first coordinate. As the second use the difference between its reads, less \(d\) times the first coordinate, all divided by \(h\). Directly in the original first and second rows, the resulting pairs are
\[
 \begin{array}{c|cc}
       &\text{first}&\text{second}\\ \hline
 G_0 & b(b-2)/4 & -6(b-1)/5\\
 G_1 & -(be-2b-m)/4 &(4b+e+k-6)/5\\
 \widehat N & bk+Q_N(b)-(b+7)D_N(b)/4&D_N(b)-bn .
 \end{array}                                                       \tag{2}
\]
To see why the same first two pairs work for unequal cubics, the row change in \(v,\chi\) is \((d/(b-2),-(b+7)d/4+h)\). The incoming error confined to earlier \(b\) rows has total coefficient \(4h/(5\Delta)\). Thus the part proportional to \(d\) is exactly the first coordinate on \(G_0,G_1\) and is removed by our row operation. For \(\widehat N\), the constant term \(N(b)/\Delta=bk\) in its first coordinate has no counterpart in a *difference*; subtracting it supplies precisely \(-bn\).

## Two genuine inputs supported just on positive fixed abscissae

Let \(\mathbf M\) be \(M(z_i)\) on clean stages and zero on dirty ones; its scalar model is \(M\), because the sole dirty constant can be removed by a multiple of \(\mathbf d\). Form
\[
 \mathbf T=(Z-bI)\mathbf S,\qquad
 \mathbf V=\mathbf M+k\mathbf S-\tfrac54 n\mathbf U,\qquad
 T(X)=(X-b)B(X),\quad V(X)=M(X)+kB(X)-\tfrac54 n J(X).
\]
These are actual inputs of grade at most five, with indicated models. Both vanish on every nonfixed stage and on the origin. At \(b\), this holds for \(\mathbf V\) on the first class because \(M(b)=k\Delta\); on the second the changes are \(-kd+n h=0\). Elsewhere on the nonfixed clean and dirty stages all terms are zero. At a positive fixed stage they simply have scalar values \(T(z),V(z)\), by individual truthfulness.

Let \(Y,W\) be the first two **distinct** positive fixed abscissae in physical order (in normalized units). Repeats of the first are allowed. At the first \(Y\), actual transfer of either input is zero, which gives
\[
 I_T(Y)=I_V(Y)=0,\qquad
 b=\frac{I_{XB}(Y)}{I_B(Y)}
  =\frac{Y(5Y^2-24Y+30)}{2(3Y^2-15Y+20)} .
\]
At the first \(W\) only predecessors with abscissa \(Y\) can contribute to either input. Eliminating their common total coefficient gives
\[
                     T(Y) I_V(W)-V(Y) I_T(W)=0.                    \tag{3}
\]
These statements concern original physical rows and place no sign or multiplicity restriction on their coefficients.

## No pair of real fixed abscissae satisfies the rank and transfer conditions

Use the two determinants in (2) pairing the first column \(G_0\) with the other two. Those two equations and \(I_V(Y)/Y^2=0\) are linear in \(e,m,k\) at given \(n\). With the stated unscaled determinants their coefficient determinant is
\[
 \frac{3Y^3(Y-2)^3(Y^2-6Y+10)^2(5Y^2-24Y+30)D_6}
 {2560(3Y^2-15Y+20)^5},\quad
 D_6=25Y^6-390Y^5+2588Y^4-9312Y^3+19116Y^2-21200Y+9920 .
\]
It is nonzero: \(Y\ne0,2\), since 2 is nonfixed, and \(D_6\) and all displayed quadratics have no real roots. Thus \(e,m,k\) are affine in \(n\); at \(n=0\) they are \(2,0,4(1-b)\), giving \(V=4T\). Substitute their unique values into (3) and clear denominators. Its left-hand side is
\[
 \frac{nY^3W^2(W-Y)^2(Y^2-6Y+10)}
 {2304(Y-2)(3Y^2-15Y+20)D_6}\,H(Y,W).
\]
The explicit checker constructs \(H\) by exact divisions; it is an integer polynomial of bidegree \((8,2)\). Its quadratic discriminant in \(W\) is
\[
 -32(Y-2)^2(5Y^2-24Y+30)^2(5Y^2-24Y+32)D_8,
\]
where
\[
 D_8=125Y^8-2625Y^7+24710Y^6-135790Y^5+475560Y^4
      -1085368Y^3+1574864Y^2-1327440Y+497600 .
\]
Exact real-root counts for \(D_8,D_6\) and the four involved quadratics are zero and all are positive at zero. This discriminant is strictly negative for every admissible real \(Y\). It also precludes loss of quadratic degree at that \(Y\), which would make the discriminant a square. Since \(nYW(W-Y)\ne0\), (3) is impossible. The sole remaining thirteen-abscissa chronology is therefore the early double disagreement in the theorem. This is a written proof with exact arithmetic replay, not a new Lean certificate.
