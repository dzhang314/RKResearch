# Real DIRK14 width 19, M₅ with reverse local axes: sharp zero-pool reduction

This is a remaining-branch reduction only. Use the real terminal-one C(2) width-19 full-E₁₁ M₅ shape with ranks \((14,15,17,18,19)\) and the true endpoint/low-forward strip of the [core-free companion](../dirk14-m5-corefree-local-grade-nine-refund/README.md), but **allow nonzero reverse invariant core** \(U_r\). Write its dimension \(k\) and the forward \(U_f\) dimension \(z\). The normal form and [three-core exclusion](../dirk14-m5-reverse-three-core-exclusion/README.md) leave \(k=1,2\) here. Use the unchanged low forward cap \(0\le z\le2\) as derived in the [cubic-hiding companion](../dirk14-m5-corefree-cubic-hiding/README.md) before using its core-free reverse restriction; no pointwise cubic hiding from that packet is assumed here.

In the actual forward coordinate \(c\), the signed reverse bands are
\[
 M_5=U_r\oplus q\mathcal P_{3-k},\qquad
 M_6=U_r\oplus q\mathcal P_{4-k},\qquad M_7^0=U_r\oplus q\mathcal P_{5-k}.
\]
The head \(q\) is orthogonal to \(U_r\) on each numerical-clock block and has at least \(7-k\) raw supported labels. The lower cap \(M_4\subset U_r+q\mathcal P_{2-k}\), \(M_3\subset U_r+q\mathcal P_{1-k}\) follows by the same adjacent shift comparison as in the earlier reverse normal form. When \(k=2\), the actual \(d\) belongs to \(U_r\), and if it supports two distinct labels then \(d,Cd\) fill \(M_4=U_r\); if \(M_4\ne U_r\), then \(d\) is clock-local and \(M_4\cap U_r=\mathbb R d\). These alternatives do not assume \(b_i=0\) on a marked physical row.

## 1. Full numerical clock closure and the two pooled alternatives

Define \(B_s=\sum_{i\le s-8}C^i E_8\) for \(s\ge8\). Its annihilator is the intersection of the corresponding inverse shifts of \(M_5\). At each step, on at least \(7-k\) raw supported \(q\)-labels, polynomial degree comparison after the shift reduces the allowed head cap by one, using the nodewise orthogonality to \(U_r\). Thus until saturation, at \(s=12-k\),
\[
 \operatorname{Ann} B_s=U_r\oplus q\mathcal P_{11-k-s},
 \qquad B_s=\mathcal P_7(c)\oplus U_f\oplus w\mathcal P_{s-2-z}(c).
\]
Here a negative cap means zero. For the forward strip multiply the terminal relation \(e_s=G(c)+u_s+w S(c)\), \(G=xD\), by \(C-I\), and reduce every higher scalar degree by the literal resulting relation for \((x-1)G\). Its head coefficient costs at most \(6-z\); successive shifts have exactly the displayed cap. Dimensions force each sum direct. In particular \(B_{12-k}=\operatorname{Ann}U_r\), with full local trace on the span of the unit, \(w\), and local \(U_f\), in the sense that its **local annihilator** is exactly the corresponding part of \(U_r\). This is numerical; it is not an assumption on \(E_9,E_{10}\).

The actual signed pooled \(q\) has scalar moments zero through \(11-k\), by the genuine \(M_6\) and scalar \(E_7\) bands. Thus a nonzero pooled \(q\) needs at least \(13-k\) distinct nonzero pools. This is a necessary condition, not its exclusion.

Suppose instead that **all** raw-clock pools of \(q\) vanish. At any clock where its physical restriction \(q|_\lambda\ne0\), its \(qw\) pool is nonzero. Otherwise that restriction kills the unit, \(w\), and \(U_f\) (the last because \(U_f\) is clock-local and lies inside \(E_8\)); hence it belongs to \(U_r\), contradiction to local Euclidean orthogonality. The sharp \(qw\) moment budget is
\[
      \sum_i q_i w_i c_i^j=0,\qquad 0\le j\le9-k-z,
\]
because \(q\mathcal P_{5-k}\) kills \(F_6\), which contains \(w\mathcal P_{4-z}\). Thus at least \(11-k-z\) distinct labels have nonzero \(qw\) pool; these are **all** raw supported \(q\)-labels by the preceding result.

Apply \(q|_\lambda\) to the terminal relation. Its left side is zero even at the terminal label since \(q_s=0\), its scalar term is zero by the assumed pool, and its local core term is zero by the true grade. Thus \(S(\lambda)(qw)_{\rm pool}(\lambda)=0\) at every such label. Since \(\deg S\le5-z<11-k-z\),
\[
                        S=0,\qquad e_s=G(c)+u_s.
\]
At any off-grid clock (outside \(\{0,1\}\cup D^{-1}(0)\)), the whole clock indicator is a scalar multiple of the local \(u_s\), so belongs to \(U_f\) and has zero ordinary pooled weight. The literal ordinary scalar quadrature is therefore the exact positive **pooled** eight-node Lobatto rule; this gives no sign of an individual physical weight at a repeated label. In fact \(b\odot u\in U_r\) for every local \(u\in U_f\), since it is in the true \(M_6\), is supported on one clock, and its \(q\)-polynomial part must vanish on at least \(6-k\) other supported labels despite degree at most \(4-k\).

Apart from the seven roots of \(G\), each nonzero raw \(q\)-label requires a different nonzero local part of \(u_s\): it contains a \(q\)-active nonterminal row and there \(u_s=-G(\lambda)\ne0\). This includes numerical clock 1 if it is repeated before the terminal. Thus there are at most \(7+z\) raw supported labels. Combining \(11-k-z\le7+z\) shows:
- at \(k=1\) only \(z=2\) remains;
- at \(k=2\), \(z=0\) is impossible.

## 2. The equality case \(k=2,z=1\): one literal exceptional mask, and \(f_5=3\)

For \(k=2,z=1\) the preceding bounds are both eight, so the supported \(q\) and \(qw\) labels are exactly the seven fixed roots of \(G\) and one extra real number \(t\) not a root of \(G\). This exhausts the one forward core direction. If \(t\ne1\), \(U_f\) is generated by the **literal indicator** \(H_t\) of the full \(t\)-block, by \(e_s=G+u_s\). If \(t=1\), \(H_t\) is the indicator of the preterminal rows at clock 1, since \(e_s-G\) is zero at the literal terminal. At any other clock different from the seven \(G\) roots and the literal terminal there can be no physical stage (it would cost a second direction). The terminal does not contribute to \(w\), so \(w\) has exactly these same eight supported labels. On each one there are at least two raw nonzero \(q\)'s with zero pooled sum. The \(qw\) sum is the sharp real barycentric covector of these eight nodes, since its moments vanish through six:
\[
        (qw)_{\rm pool}(\lambda)=\eta/[((x-t)G)'(\lambda)],
        \qquad \eta\ne0.
\]
This formula is on numerical pools only. The block at \(t\) has nonconstant \(w\) values on its indicator support, because its \(q\) pool is zero and its \(qw\) pool is nonzero.

Every true endpoint-zero localized \(F_8\) vector is in \(U_f\) here. Its scalar part in canonical \(E_8\) is only \(L_6+L_7\) as before, so its terminal zero kills that part; its remaining head polynomial has degree at most five and would vanish on the other seven head labels. The same localization refund trivially holds in the true \(F_7\) band.

If \(f_5=4\), the low cap is saturated: \(F_5=U_f\oplus w\mathcal P_2\), so both \(H_t\) and \(w\) are genuine \(F_5\). The actual \(h\in F_3\) is \(h=\alpha H_t+\gamma w\) by the backward cap. If \(\gamma\ne0\), the actual localized \(hH_t\in F_8\) must lie in \(U_f\), making \(h\) constant on the mask and hence \(w\) constant there, impossible. If \(\gamma=0\), then \(\alpha\ne0\) by the first proper forward cubic, and the actual localized \(hw\in F_8\) similarly gives \(w\) constant, impossible. Thus \(f_5=3\) and \(f_4=2\).

There are two sharply distinguished grade-three entrances in this last case:

* If \(\gamma\ne0\), normalize \(h=w+\alpha H_t\) for a nonzero common head scaling. Its true square lies in \(U_f+w\mathcal P_3\). On each of the seven \(G\)-root blocks, \(w\) is therefore either zero or the value of one common polynomial \(P_3\) of degree at most three. It must take its nonzero value on each such block, and also have an actual zero-head row there; otherwise \(qw\) would have zero pool since \(q\) does. Thus \(h,Ch,C^2h\) are independent, the first two span \(F_4\), and all three span \(F_5\). The mark has a true nonlocal head; it is not replaced by the off-grid mask.
* If \(\gamma=0\), \(h\) is a nonzero multiple of \(H_t\). The first proper forward row is at \(t\ne0\) and the earliest distinct proper row forces \(Ah\) nonzero off the mask by the two C(2)/cubic scalar equations used in the cubic-hiding proof. Subtract its mask part and rescale to get a true grade-four head \(v=w L_f(c)\), \(\deg L_f\le1\). The localized \(h v\in F_7\) is in \(U_f\), so \(v\) is constant on the mask. Nonconstant \(w\) there forces \(L_f(t)=0\), hence \(v=w(c-t)\) after rescaling. Its square is \(u_2+wP_5(c)\), \(\deg P_5\le5\), in the true endpoint-zero \(F_8\) band. At the mask \(v=0\) and \(w\) is nonconstant, so \(u_2=0\) and \(P_5(t)=0\). Thus \(v=P_0(c)\) on actual head support away from the pole, with \(P_0=P_5/(x-t)\) of degree at most four. Every one of the seven \(G\)-root blocks has a true clean row and a head row, again by its nonzero \(qw\) pool and zero ordinary \(q\) pool. The fit is not a division at \(t\), and \(P_0\) is not asserted a fixed Jacobi divisor.

The two entrances still need their actual chronological exclusion. In particular the result does not treat \(k=1,2,z=2\) with zero pools beyond the fixed-grid reduction, or either nonzero-pool case.
