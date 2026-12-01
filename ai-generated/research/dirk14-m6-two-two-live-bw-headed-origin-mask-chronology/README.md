# Original real DIRK14 M6 (2,2): actual masks and first head in the isolated headed-origin case

**Exact scope.** Original real ordinary width-19 order-14 lower triangular RK, full \(E_{11}\), actual \(M_6\) double gain \(E_7\to E_8\), original \((k,z)=(2,2)\), live numerical \(q,bw\), saturated \(f_5=4\), genuine \(w\in F_4\), and \(m=12\) or 13 heads. Assume the residual of the [headed-origin reduction](../dirk14-m6-two-two-live-bw-headed-e-origin-reduction/README.md) with the true second reverse axis \(e\) at numeric origin and original \(d\) at a **different** clock. We prove that the forward core consists of two actual disjoint pure mask indicators, that the literal row2 is a mask with nonzero clock, and that the first actual forward head cannot have numeric clock zero. Both nonzero head amplitudes of the original three-row axis at zero therefore occur after an actual nonzero-clock head has already appeared. This is not a full headed-origin or width exclusion.

## 1. Literal two masks, including a possible genuine duplicate

From the [head origin reduction](../dirk14-m6-two-two-live-bw-headed-e-origin-reduction/README.md) §2, the actual \(e\) is supported on three literal raw physical rows at zero, including raw1, with \(w\) amplitudes \(0,u,v\) where \(u,v\) are nonzero and distinct. On these three raw coordinates \(U_f=0\). At all other raw positions of numeric clock zero, the ordinary weights vanish, the actual raw indicators belong to \(V\), and those indicators are the local \(U_f\) by the exact radical identity. The Euclidean head gauge gives \(w=0\) there.

At every nonzero clock, the true local space \(V=\operatorname{Ann}U_r\) is the full raw coordinates unless it is the actual local \(d\) clock. At the latter it is the literal one-pair coordinate algebra given by the [saturated local \(d\) proof](../dirk14-m6-two-two-live-bw-eleven-head-cubic-anomaly/README.md) §1: true \(d\) annihilates the products of two genuine \(E_5\) restrictions so all local \(1,U_f,w\) values agree on exactly its two raw nonzero support coordinates. All other raw stages at that clock are singleton classes. The actual ordinary pairing is diagonal in these local class indicators, and its radical is the span of the ordinary-zero **class** indicators. Its local radical is exactly \(U_f\) there by the actual tight Gram result. Hence full \(U_f\), of dimension two, is precisely the span of two disjoint original coordinate-class indicators \(H_1,H_2\) of zero ordinary class mass. Each class is a singleton except that one may be the true \(d\) pair without being physically deleted. Both may be supported at the same numeric clock. The real raw \(w\) is zero on both because it is constant in each class and Euclidean-perpendicular to \(U_f\). These are physical mask coordinates, not synthetic matching stages. This argument does not identify the three distinct-amplitude origin \(e\) block with a coordinate algebra.

## 2. Every row before the first actual head is accounted for

Call an actual raw row headed if its \(w\ne0\). At zero any unheaded row other than literal raw1 is one of the mask rows, by §1 and the three-row origin classification. At 1 the literal terminal is last; any unheaded preterminal row must be a mask, because the actual terminal equation \(e_s=G(c)+u_s+wS(c)\), \(G(1)=1\), would otherwise read \(0=1\) at that preterminal row.

At any nonzero nonterminal numeric label that is not formally clean, the entire local unit is in \(U_f+\mathbb R w\) by definition of formal cleanliness. Thus an unheaded row there is a mask (the unit cannot evaluate to 1 where both summands vanish). When \(m=13\) there is no formal proper clean. When \(m=12\), there is exactly one formal proper \(a\), and the [headed-origin companion proof](../dirk14-m6-two-two-live-bw-headed-e-origin-reduction/README.md) §3 shows its two actual ordinary-live classes have nonzero amplitudes. Its other classes are true mask directions because this block is full or \(d\)-only and has true radical \(U_f\). Thus any unheaded raw row at \(a\) is again a mask. This class argument allows one of the ordinary-live amplitudes to physically repeat as a true \(d\) pair, but never treats it as a zero head.

Consequently before the first actual headed stage the raw prefix contains only literal raw1 and any number of copies of the two paid mask classes. The literal geometric origin is the sole raw row in the initial \(c=0\) prefix: every true pure vector through \(F_5\) is zero throughout an initial numerical-zero prefix by the triangular rooted recursion, whereas every actual additional raw zero row either has \(w\ne0\) or belongs to a nonzero \(F_5\) mask indicator. Thus the first nonzero clock occurs at literal raw2. The true \(C(2)\) there gives diagonal \(c_2/2\) and
\[
   h_2=(A c^2)_2-c_2^3/3=c_2^3/6\ne0.
\]
Since the actual cubic \(h\) belongs to \(U_f\), this makes raw2 one of the two literal mask classes, not itself a head.

## 3. A true grade-four zero-clock head cannot be the first one

Suppose the first actual headed row \(i\) has numeric \(c_i=0\). Every earlier nonzero numeric input coordinate lies on one of at most two earlier mask classes. Distinct physical copies at a repeated mask contribute only by their actual chronological tap sum and retain the same actual \(h\) on that class. At row \(i\), \(h_i=0\) since the two mask classes have \(w=0\), and \(C(2)\) gives
\[
    (A c)_i=(A c^2)_i=0 .
\]
There are no additional prior nonzero head clocks, and the diagonal and all previous \(c=0\) rows contribute zero to those moments. If the one or two possible nonzero mask clocks are distinct, their actual aggregate taps are zero: for two the coefficient determinant is \(ab(b-a)\ne0\) for the distinct nonzero clocks \(a,b\), and the singleton case is immediate. If both masks have the same nonzero clock, their aggregate tap sum is zero by the first moment, likewise yielding \((A c^3)_i=0\). Thus in all cases \((A c^3)_i=0\) holds on the actual row.

The actual \((A h)_i\) is also zero. A prior numeric-zero mask has \(h=0\): at its physical prefix there can be at most one other distinct nonzero mask clock, so its true \(C(2)\) first moment zero forces that aggregate tap zero and hence its true \(A c^2\) zero. If the earlier nonzero masks are at distinct clocks, the just-paid separate aggregate tap zeros and the actual constant \(h\) on each mask class finish the claim. If two earlier masks have the same nonzero clock \(a\), then **at each earlier such physical mask row** every nonzero predecessor clock including its own diagonal is that same \(a\). Its actual \(C(2)\) first moment is \(a^2/2\), so its true \(A c^2\) equals \(a^3/2\) and it has the same \(h=a^3/6\) as the other mask. The aggregate zero of the taps at \(i\) still forces \((A h)_i=0\). This uses no equality of their ordinary weights or of actual raw columns.

Under true \(C(2)\), the pure grade-four space is spanned by \(h,Ch,Ah,A c^3-c^4/4\). Indeed there are no pure defects in grades 1 or 2 and the only pure cubic is \(h\); the grade-four rooted product/advance adds the one clock product, the pure advance, and the remaining scalar primitive error. All four vectors have now been shown zero at the candidate row \(i\), while \(w\in F_4\) is supposed nonzero there, contradiction. This is a real lower triangular prefix argument, not a fit based only on numerical abscissae.

As an independent small consequence, if \(f_4=2\) here then \(F_4=\operatorname{span}(h,w)\). The genuine \(Ch\) lies both in \(F_4\) and in actual clock-invariant \(U_f\), so \(Ch\) is proportional to \(h\): the literal cubic is clock-local in this subcase. This does not assert that the second actual mask has the same clock.

## 4. Exact replay and the remaining issue

Both stdlib modes pin the actual origin and isolated \(d\)-pair arguments and check the guarded two-clock identities by Cramer and separate moment elimination. The general true rank/chronology proof is above and not inferred from the convenience arithmetic. There is still no contradiction for a numeric-zero origin head once a nonzero head has already occurred, and a shared \(d,e\) clock is separate.

~~~sh
bash replay.sh
bash replay.sh direct
sha256sum -c SHA256SUMS
~~~
