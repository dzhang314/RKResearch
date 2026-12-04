# Many quadratic labels: a diffuse extra row requires rank-three fit and at most sixteen seeds

**Theorem.** Let a real strictly explicit 25-stage Runge–Kutta tableau have ordinary rooted order sixteen, \(f_8=9\), zero first reverse seed and \(L_6=E_8^\perp\) of rank seven. Let the actual quadratic reverse seed have \(n\ge15\) distinct numerical labels on \(m\) original physical nonzero seed rows. Write
\[
 L_6=D_6+\mathbb R\ell,\qquad D_j=\mathbf d\,\mathbb R[Y]_{\le j-1}(\mathbf y),
 \qquad
 J=\{i:d_i=0,\ y_i b_i\ne0\},
\]
where \(Y\) is multiplication by the original reflected clock \(y=1-c\). Assume the extra restriction \(\ell|_{\{d_i=0\}}\) meets **at least two different numerical clocks**, and that it has a nonzero entry in \(J\). Write \(h\) for the number of nonorigin, nonterminal, zero-seed, \(yb\)-zero physical rows. Then the actual fifth seed fit has rank three, \(h\ge2\), and
\[
                        15\le n\le m\le16,\qquad m+h\le18 .
\]
The actual base fit has degree at most three, and the true contrast has at least five distinct labels. When there are exactly five contrast labels, the original origin is a dead offseed row (\(d_o=b_o=0\)). Every signed numerical quadratic-seed pool in this reduced physical range is nonzero. This is only a reduction of the diffuse many-label gate; it gives **no** conclusion for an offseed row on a single numerical clock, even if that clock itself has repeated physical entries.

## 1. Exact lower reverse flag and weighted fit

The [real first-seed census](../erk16-width25-eighth-nine-real-first-seed-zero/README.md) earns the live literal terminal, \(c_t=1,d_t=0,\mathbf e_t\in E_8\). The [literal offseed fits](../erk16-width25-eighth-nine-literal-offseed-fit/README.md) apply since the offseed support is not wholly in \(J\) at one numerical clock. They give positive fifth trace \(d_i w_i=d_iQ_w(y_i)\) with \(\deg Q_w\le5\), the actual ranks \(f_5,f_6,f_7=5,6,7\) and actual clock steps into \(F_6,F_7\), and \(F_7|_J=0\). Its proof does not assume the rank-six reverse flag for these claims.

In fact \(L_5=D_5\). Any \(L_5\)-row with a nonzero offseed restriction must be proportional to \(\ell\) there, since \(L_5\subset L_6\). Its clock mark is in \(L_6\), which would require the offseed restriction of \(Y\ell\) to be proportional to that of \(\ell\). Two different clocks make this impossible. Thus \(L_5\) is seed-supported, hence contained in \(D_6\). It cannot equal \(D_6\), since then \(L_6\) contains \(D_6+Y D_6=D_7\), of rank seven and entirely seed-supported, contrary to its nonzero offseed direction. The paid \(D_5\subseteq L_5\) has rank five, proving equality.

For \(\mathbf w\in F_7\), the actual weighted row \(\mathbf b\odot\mathbf w\) annihilates \(E_8\) at \(7+8+1=16\), so its offseed restriction is a multiple of \(\ell\)'s. It vanishes on \(J\) by the pure read law. Since \(\ell|_J\ne0\), that multiple is zero: \(\mathbf b\odot F_7\subseteq D_6\). Thus \(\mathbf b\odot\mathbf w=\mathbf d\odot B_w(\mathbf y)\) for \(\mathbf w\in F_5\), initially with \(\deg B_w\le5\). Its second \(Y\)-mark belongs to \(F_7\); comparing with its degree-five fit on \(n\ge15\) distinct seed labels gives the polynomial equality \(Y^2B_w=B_{Y^2\mathbf w}\). Consequently \(\deg B_w\le3\), without assuming that every offseed live stage has nonunit clock.

Let \(r\) be the positive rank of the first polynomial fit on \(F_5\). Its actual marked next trace on \(F_6\) gains exactly one by the top polynomial degree and the measured rank increment; evaluation on \(n\ge15\) labels separates all these polynomials through degree six. Thus \(F_5,F_6\) have the same seed kernel, of rank \(5-r\), which is invariant under \(Y\). The [universal one-head theorem](../erk16-universal-grade-four-one-head/README.md) gives \(r\ge3\) from its rank-two cap on the largest invariant part of \(F_5\).

The one-dimensional polynomial trace gain gives a consecutive basis \(Q_0,YQ_0,\dots,Y^{r-1}Q_0\), by leading-term subtraction (the same actual polynomial argument as in the [low fit theorem](../erk16-width25-eighth-nine-rank-seven-fifteen-seeds/README.md)). In detail a mark of any element below the top degree remains in the old trace, since otherwise its new quotient direction would be proportional to that of the top mark, which has higher degree than the whole old trace. Mark a least-degree element until it reaches the top; these consecutive degrees span the trace by successive leading cancellation. In particular \(\deg Q_0\le6-r\). For any base lift in \(F_5\), its ordinary partner \(B_0\) satisfies \(\deg B_0\le4-r\): on each actual seed the partner of a lift of \(Y^jQ_0\) is \(Y^jB_0\), by the \(b_i/d_i\) identity, and the degree-three partner bound and separation then give equality as polynomials. A negative degree bound means the zero polynomial.

## 2. True contrast and cubic rank

The actual row \(\mathbf V=Y\mathbf b\odot Q_0(\mathbf y)-\mathbf d\odot YB_0(\mathbf y)\) vanishes on all true seeds by the two original fits, and is supported on \(J\). For every polynomial \(P\) of degree satisfying \(\deg(Y Q_0P)\le15\) and \(\deg(YB_0P)\le13\), the scalar moments of \(\mathbf b\) and \(\mathbf d\in E_{13}^\perp\) give
\[
          \sum_i V_i P(y_i)=\int_0^1 YQ_0(Y)P(Y)\,dY .
 \tag{1}
\]

If \(r\ge4\) then \(\deg Q_0\le2,\ \deg B_0\le0\). The row \(\mathbf V\) is not zero, by (1) with \(P=Q_0\) and positivity. At the latest physical true contrast \(a\ne0\), all three \(N(Y^j\mathbf V)\), \(j=0,1,2\), have zero reads by strictness. For these masks the genuine reverse scalar inputs \(Y^{j+1}Q_0\) have degrees at most five, and the true seed terms have multipliers \(Y^{j+1}B_0\) of degrees at most three. The [paid monomial reverse primitive](../erk-native-paid-primitive-and-physical-reverse-port/RKPaidReversePrimitiveFlag.lean) and the actual flag recursion put both discrepancies in \(L_5=D_5\), so they vanish at this \(J\)-site. Dividing by its ordinary nonzero weight gives \(I_{0,a}(Y^{j+1}Q_0)=0\) for \(j=0,1,2\). Combining them with the coefficients of \(Q_0\) would give \(I_{0,a}(YQ_0^2)=0\). This is impossible over the reals: on the interval between 0 and \(a\) the factor \(Y\) has a constant nonzero sign almost everywhere, and the orientation accounts for \(a<0\). Thus \(r=3\).

Now \(\deg Q_0\le3,\deg B_0\le1\) and (1) holds through \(\deg P\le11\). Let \(S\) be the set of distinct numerical clocks on the actual physical nonzero contrast entries and \(Z_S\) its monic nodal polynomial, \(v=|S|\). If \(v\le4\), apply (1) with \(P=Z_S^2Q_0\) of degree at most eleven. The left side is zero and the right side is the strictly positive real integral of \(Y Z_S^2Q_0^2\), a contradiction. Hence \(v\ge5\). In rank three the same right-mask argument earns both \(I_{0,a}(YQ_0)=0\) and \(I_{0,a}(Y^2Q_0)=0\) at the latest contrast: the scalar input degrees are at most four and five, and the two seed multipliers have degrees at most two and three.

## 3. A five-contrast grid cannot contain the literal origin label

The disjoint physical count of the \(m\) seeds, \(h\) blind sites, \(|J|\) sites of \(J\) and the terminal gives \(m+h+|J|+1\le25\). Since \(|J|\ge v\ge5\) and the invariant rank-two fit kernel is in the compensated blind space of dimension \(h\), we have \(h\ge2\) and \(m+h\le19\).

Suppose \(v=5\) and \(Y-1\) divides \(Q_0 Z_S\). By (1), \(Q_0 Z_S\) has zero \(Y\)-weighted moments through degree six. Dividing off \(Y-1\) gives a nonzero polynomial of degree at most seven orthogonal to degrees zero through six for the positive weight \(Y(1-Y)\) on \([0,1]\). It cannot have degree at most six, by testing it against itself. It is therefore a scalar multiple of the monic degree-seven beta Jacobi polynomial. This has seven distinct internal roots, and no endpoint roots. Thus \(S\) consists of five labels on the eight-node grid (the seven beta roots plus 1), and \(Q_0\) is a nonzero constant times the monic nodal polynomial of the three missing labels.

At the physically latest true contrast \(a\in S\), the original right stop \(I_{0,a}(YQ_0)=0\) holds whether \(a\) is internal **or equal to 1**. No physical distinctness of contrast sites is needed here. The independent replay verifies all 245 missing-triple/available-internal-node scalar values and the 35 additional endpoint values (the missing triple then consists entirely of internal nodes). All 280 are nonzero at the good prime 103. The rational Jacobi coefficients are integral there, the reductions distinct and avoiding the endpoints, and the primitive denominators are units. A zero characteristic-zero value on the actual algebraic grid would reduce to one of the excluded values. No unknown clock or original coefficient is specialized.

If \(v=5\), an origin in a true seed gives \(Q_0(1)=0\) by the pure origin anchor on an actual lift of \(Q_0\). An origin in \(J\) either is itself a contrast (then \(Z_S(1)=0\)), or has \(Q_0(1)=0\). Both possibilities have just been excluded. If the original origin is neither seed nor in \(J\), its reflected clock is 1 so \(b_o=d_o=0\); this is the dead offseed origin claimed in the theorem. If \(m+h=19\), the physical count forces \(v=|J|=5\) and leaves no spare original origin slot, so this last possibility cannot occur either. Hence \(m+h\le18\), and \(m\le16\).

The [offseed fibre debit](../erk16-width25-eighth-nine-offseed-fibre-debit/README.md) gives at least fifteen nonzero signed numerical seed pools. If \(n=15\) that is all of them; if \(n=16\) then \(m=16\) and each label is a singleton with its nonzero signed value. No conclusion is made for a one-clock extra restriction or for the remaining diffuse \(m+h\le18\) cases.
