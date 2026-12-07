# M4-double: complete non-C(2) live exclusion, including the invariant fourth

**Scoped theorem.** Every real ordinary lower-triangular width-twenty order-fourteen tableau in the original rank tuple
\[
                   (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
with zero maximal reverse clock-invariant core and live numerical \(q\)-pools is impossible if it fails \(C(2)\).

The [non-C(2) rank dispatch](../dirk14-width-twenty-marked-full-eleven-m4-corefree-nonc2-live-rank-dispatch/README.md), [three-clean completion](../dirk14-width-twenty-marked-full-eleven-m4-corefree-nonc2-live-three-clean-complete/README.md) and [two-clean moving-fourth completion](../dirk14-width-twenty-marked-full-eleven-m4-corefree-nonc2-live-visible-two-clean-complete/README.md) leave only the invariant \(F_4=U\), rank three, with two weighted nonterminal cleans. We exclude it by forcing a literal original zero row from the rank-one cubic primitive error. This does **not** require the grade-three subspace to be the entire literal mask space. Once the zero row is obtained, the full-refund numerical obstruction is available without the original \(C(2)\) assumption.

Together with the [non-C(2) zero-pool completion](../dirk14-width-twenty-marked-full-eleven-m4-corefree-nonc2-zero-complete/README.md), the result excludes every non-\(C(2)\) zero-reverse-core chart of this rank tuple. Other rank tuples and nonzero reverse cores remain separate.

## 1. Actual literal rank-three invariant fourth

Use the actual flag of the preceding dispatch. In the remaining case
\[
                   \dim U=3,\quad F_4=U,\quad
              F_6=U+h\mathcal P_2,\quad G_7=F_6+CF_6=U+h\mathcal P_3 .
\]
The common flag gives true \(F_3\subset K\subset U\), with \(K\) the literal joint-zero coordinate space, \(f_3\ge2\) by non-\(C(2)\). The scalar quadrature supplies at least thirteen distinct nonzero numerical \(q\)-pools in the signed moment bank through degree eleven. The true annihilation and local kernel description are
\[
 q\perp E_9+CE_9+C^2E_9,\quad M_6=q\mathcal P_4,\qquad
 U=K+\sum_\xi\{\text{local }q\text{-kernel on ordinary-zero dirty coordinates at }\xi\}.
\]
Here grades are rooted-tree order minus one, as throughout the research. Because the invariant fourth has an outgoing rank gain at least two by the genuine two-detector test of the rank dispatch, \(f_5=5,\ F_5=U+h\mathcal P_1\); in particular both \(h,Ch\) are true grade-five vectors. The remaining possible pure seventh allocation is either \(F_7=G_7\) or \(F_7=G_7+\mathbb R L_7(\mathbf c)\).

In fact \(U=K\). If not, \(k=2\) and the single nonliteral invariant line is the \(q\)-kernel of two ordinary-zero dirty coordinates at a shared clock. Let \(u\) be its localized generator, whose two entries are both nonzero. The true \(q\cdot u=0\) and \(q\cdot u^{\odot2}=0\) (the latter from \(u\in F_4\), true grade eight) force equal entries and opposite raw signed weights. Normalize to their indicator. At that physical pair the original full local \(E_7\) trace requires the two \(h\)-values to differ: since
\[
                      E_7=\mathcal P_7(\mathbf c)+U+h\mathcal P_3
\]
all contributions other than the \(h\)-powers are equal there. Fullness holds because any clock-local annihilator in \(M_6=q\mathcal P_4\) would require a polynomial vanishing at the other at least twelve dirty labels. Thus \(q\cdot(u\odot h)\ne0\), contradicting the true grade-nine product of \(u\in F_4,\ h\in F_5\), killed by \(q\). This is the same intrinsic local argument as in §1 of the three-clean completion, and does not use the clean count or \(C(2)\).

Consequently \(K=U=F_4\) is the literal three-axis mask space. By strict pure growth \(f_3=2\); it is not necessary to assume its two-dimensional subspace is spanned by individual literal axes or is clock-invariant.

## 2. A literal physical zero row from the actual missing mask

Delete just the three literal mask coordinates by principal projection \(\pi\) and insertion \(E\), with actual retained matrix \(T=\pi AE\). The retained scalar bases are all one. Since the original \(F_4=K\) disappears under \(\pi\), each scalar primitive through degree three obeys
\[
        Tp(\mathbf c)-Jp(\mathbf c)\ \in\ \pi A K,\qquad
                         \deg p\le3,\quad Jp(x)=\int_0^x p(t)\,dt .
\tag{1}
\]
Here and below polynomials on the retained coordinates denote their actual evaluation there. To verify (1), the original primitive discrepancy is in \(F_4=K\), and the omitted input consists of the literal mask entries of \(p(\mathbf c)\), whose actual \(A\)-image is the only remaining correction after deletion. Moreover \(AF_3\subset F_4=K\); as \(F_3\subset K\) has codimension one, the image \(\pi A K\) has dimension at most one. This rank bound does not assume the missing invariant direction is refunded already at grade three.

By exact ordinary quadrature, unchanged after deleting these ordinary-zero literal masks, there are at least two distinct nonzero retained clocks. Let \(t_1,t_2\) be their first two distinct nonzero numerical debuts in actual retained chronology, and \(V_2=(x-t_1)(x-t_2)\). If no retained zero is in the prefix through second, then the two-dimensional scalar family \(V_2\mathcal P_1\) (degree at most three) has all inputs and outputs zero through that prefix, including any repeated labels. Its two scalar primitive evaluations have rank two: a common kernel would give a degree-at-most-four primitive with a root at zero and double roots at the two distinct nonzero labels. But (1) places these values in an error space of rank at most one. Contradiction. Therefore some retained zero-clock row precedes the second nonzero debut.

Use the scalar input \(p=x V_2\), of degree three. It vanishes throughout that same actual prefix, including all its zero-clock rows, so its actual \(T\)-output vanishes there as well. Its two primitive values at \(t_1,t_2\) cannot both be zero, by the three-double-root test in degree at most four. Thus the rank of \(\pi A K\) is exactly one; choose a nonzero generator \(w\). Equation (1) gives \(-Jp=\lambda w\) throughout the prefix for one \(\lambda\ne0\). It follows that \(w=0\) at every zero-clock row of that prefix and that \(w\) has the same value on all its retained copies of \(t_1\).

Consider the **earliest** retained zero row. If any rows precede it, they all have numerical clock \(t_1\). They cannot have a repeated label. Indeed all have equal \(w\)-values, hence equal row sums of the actual \(T\) by (1) on the scalar constant one. Also every original tap into any of the three literal mask axes is the value of the corresponding \(\pi Ae_j\) column, and every such column is a multiple of \(w\) by its very definition as generator of \(\pi AK\). Thus all these actual rows have equal coefficients into every literal mask, not merely their total mask tap. Since all other preceding retained coordinates have this one clock, induction on the original rooted weight vectors shows their entries equal in every rooted weight: leaf is constant; extension applies equal individual mask taps and equal retained tap sums to the preceding common retained weight; rooted sum preserves equality. No later retained row contributes by triangularity, and later omitted mask taps are also zero wherever not physically available. This would contradict full local \(E_7\) trace at repeated physical rows. Therefore at most one retained row precedes the earliest retained zero.

At that actual zero row \(w=0\), so (1) makes the numerical primitive exact through degree three, with scalar primitive value zero at zero. By scalar tests of degree zero and one on its at most one earlier nonzero clock and own zero clock, every tap in its actual row of \(T\), including the diagonal, vanishes. Also the original taps into **every** deleted literal mask axis vanish since their \(\pi A K\)-coordinates are multiples of \(w\). Thus its entire row of the original physical matrix \(A\) is zero. This proves the literal original zero row, not just an apparent zero in the numerical projection.

Move this original zero row to first by a simultaneous stage permutation, preserving lower triangularity: its row is zero, and its column had no nonzero entries in earlier rows by causality. All original rooted weights, order equations, ranks, \(b,C,q\) and local invariant spaces simply permute. The terminal (clock one) stays last. All pure grades now vanish at the literal first origin. Hence the alternative \(F_7=G_7+\mathbb R L_7(\mathbf c)\) is impossible because \(L_7(0)=-1\ne0\), leaving the true unit seventh \(F_7=U+h\mathcal P_3\).

## 3. Earn the complete full-refund numerical obstruction

The exact original terminal representation is in \(E_7=\mathcal P_7(\mathbf c)+G_7\). Its scalar polynomial \(H_s\) now vanishes at the literal first origin and equals one at terminal. Its weighted pairing is orthogonal to \(\mathcal P_5\) for the weight \(1-x\) by the true grade-thirteen pairing with \(b(1-c)\mathcal P_5(c)\). Thus factoring the origin root and using positive \(x(1-x)\)-Gram determines
\[
                  D=L_7'/56,\quad H_s=xD,\quad
                     e_s=xD(\mathbf c)+u_s+h R_3(C),\quad \deg R_3\le3.
\tag{2}
\]
This is precisely the fixed Lobatto scalar card, now derived from the actual original zero row rather than \(C(2)\). Its two nonterminal weighted cleans are at literal zero and one proper root \(r\) of \(D\), by the exact ordered-root primitive guard of the rank dispatch. Their original zero-head data and terminal last-column zero are retained. As \(U=K\) is literal, the numerical projection has no zero-base residual. Its nonterminal dirty rows remain actual physical rows; the local trace spanned by the unit and \(g=\pi h\) is full with unequal heads on any two retained peers at one label. At least thirteen distinct live \(q\)-pool labels retain base one, and the nonterminal numerical count is sixteen. The literal origin has zero row, zero head and base one, while terminal has clock one, zero head and zero column.

We have the genuine full-refund numerical laws
\[
\begin{aligned}
 Tp-Jp&\in g\mathcal P_2&&(\deg p\le5),\\
 Tp-Jp&\in g\mathcal P_3&&(\deg p\le6),\\
 T(g\mathcal P_2)&\subset g\mathcal P_3,\qquad Tg\in g\mathcal P_2 .
\end{aligned}
\tag{3}
\]
They follow from \(U\subset F_5\), \(F_6=U+h\mathcal P_2,\ F_7=U+h\mathcal P_3\), and the genuine grade-five mark \(h\). The omitted corrections come from \(AK\subset F_5\subset F_6\). We may choose the moving fifth mark simply \(w=g\), corresponding to constant \(R=1\), with no silent origin repeat.

The remaining proper-card and pure grade-eight inputs of the [rank-three projected visible-refund obstruction](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-three-projected-visible-refund/README.md), §§2–3, also follow directly. In the actual original equality (2), applying \(C-I\) reduces scalar degree eight into \(\mathcal P_7+U+h\mathcal P_4\); combining with the true unit \(E_8=E_7+CE_7\) gives that exact strip. All \(U+h\mathcal P_4\subset F_8\) are genuine. The remaining scalar part of a pure grade-eight vector is orthogonal to \(\mathcal P_5\) by the actual degree-thirteen scalar pairing, and is zero at the literal origin. Hence it lies on \(\mathbb R S_0(\mathbf c)\), \(S_0=L_6+L_7\); after projection the required band is \(g\mathcal P_4+\mathbb R S_0(\mathbf c)\). At a proper repeated label, the fixed terminal card \(gR_3=-xD\) on original nonterminal dirties gives \(D=0\) if both are dirty (unequal heads), while a weighted clean proper label is already a root of \(D\). The Legendre identity \(S_0=2xL_7\) at proper \(D\)-roots gives the required nonzero scalar line there. No claim about \(S_0\) at a repeated zero is needed.

All premises of the exact numerical proof in §§2–3 of the cited projected visible-refund theorem have now been earned: the actual primitive and marked laws (3), literal origin and terminal, full local trace and base-one array, retained count, chosen genuine grade-five moving mark with \(R=1\), fixed proper and terminal cards, and the true grade-eight strip. That contradiction uses these numerical and original pure-space facts only (the rational/guarded arithmetic and the direct causal fifth/sixth comparisons in the pinned theorem), and never needs \(C(2)\) itself once these facts are paid. In particular the zero row here is an original physical row and the omitted space really is refunded, not a modification that treats \(T\) as a new RK method. Applying the proof excludes this remaining invariant-fourth chart.

The preceding actual rank and clean dispatch, three-clean exclusion and moving-fourth two-clean exclusion exhaust every other non-\(C(2)\) live choice, proving the stated complete non-\(C(2)\) live exclusion.

## Replay and scope

The new argument is purely mathematical: the true missing-mask rank-one image and actual zero-row proof, followed by the exact numerical transfer. Its direct pinned endpoints include the rank dispatch, three-clean and moving-fourth closures, zero-pool completion and the prior full-refund numerical obstruction. No duplicate arithmetic script, Lean-native whole-tableau proof or unrestricted stage lower bound increase is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
