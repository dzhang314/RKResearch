# The full-eleven quadratic defect has literal grade-four masks in its three-class alternatives

**Exact structure.** Use the original real ordinary lower triangular 20-stage order-14 cell \((e_6,e_7,e_{11})=(13,14,20)\) with genuine defect \(g=Ac-c^{\odot2}/2\). The [preceding support theorem](../dirk14-width-twenty-unmarked-full-eleven-quadratic-support-three/README.md) gives \(bg=0\), nonzero original first defect, and at most three numerical labels supporting it.

* At three support clocks, \(g\) is constant on the live rows of each clock.
* At two support clocks, it can vary on at most one, and on that clock it has at most two distinct nonzero values on its live rows.
* Whenever these alternatives give three nonzero-defect classes (three separate clocks, or two values on one of two clocks), their literal indicators are genuine grade-four pure vectors and span the full invariant pure core. In this case \(f_5=5\) and the grade-five through grade-seven pure bands are \(U+w\mathcal P_j\) with \(j=1,2,3\), respectively. The pure grade-four space is \(U\) or \(U+\mathbb Rw\). If the actual ordinary weighted coupling of moving heads is nonzero, the head \(w\) may be chosen identically zero on every mask.

A class means the physical rows with one specified clock and one specified nonzero defect value. Distinct classes can share a clock. All of their individual ordinary weights are zero; the assertions are not pooled ones. This does not remove those physical rows or claim a new width bound.

## 1. Genuine low-grade powers give the class indicators

Grade equals tree size minus one. The true \(C\)-invariant cap in \(F_6\) is three. At three defect clocks, each local piece \(g\mathbf1_a\) belongs to \(g\mathcal P_2(c)\subset F_4\) by interpolation on the actual support; similarly its square on that clock belongs to \(g^2\mathcal P_2(c)\subset F_6\). These local vectors are genuine clock eigenvectors. If any local piece of \(g^2\) were independent of the piece of \(g\), the invariant span of all these vectors would have dimension at least four. Thus \(g^2\) is proportional to \(g\) at every live clock, forcing the same nonzero value on that support. The three scaled pieces of \(g\) themselves are the literal requested indicators, already in \(F_4\).

With two clocks, the corresponding local pieces of \(g,g^2\) lie in \(F_3,F_5\) using degree-one clock interpolation. Variation on both clocks would again give invariant dimension four. If variation occurs at one, subtract the other clock's constant local contribution from \(g^3\in F_6\), obtaining its localized cubic. A third distinct nonzero value would make the three powers independent by Vandermonde on that one label, in addition to the other label's live line. Thus only two values can occur. The two localized powers \(g,g^2\) on the varying label in fact already lie in \(F_4\): for \(g^2\) subtract from the unlocalized \(g^2\in F_4\) its contribution on the other label, a known constant times that label's \(g\)-piece in \(F_3\). Their two-value Vandermonde combination yields both literal indicators, while the other label's indicator was already in \(F_3\).

## 2. The full pure bands and masking the weighted head

In either three-class case let \(U\) be the span of the actual indicators. It is invariant of dimension three, hence maximal by the paid cap. It lies in \(F_4\). If \(f_4=3\), equality \(F_4=U\) makes the outgoing grade-four Hermite bound require at least two next directions, so \(f_5=5\). If \(f_4=4\), then \(f_5=5\) already by strict gains into \(f_6=6\). Thus \(F_6=F_5+CF_5\) and \(F_7=F_6+CF_6\). The real one-exit cap of the [forward/core theorem](../dirk14-width-twenty-unmarked-forward-core-weighted-coupling/README.md) puts the genuine \(F_5\) quotient inside a degree-one head band of dimension two and the grade-four quotient inside its constant line. Their actual dimensions give
\[
                F_5=U+w\mathcal P_1,qquad
                F_6=U+w\mathcal P_2,qquad
                F_7=U+w\mathcal P_3 .
\]

If the moving weighted coupling is nonzero, let \(k\) be the actual reverse invariant dimension in \(M_6\). That theorem writes the image of \(bw\) modulo the reverse core as \(\eta p(c)\) where \(\deg p\le3-k\), and the effective \(\eta\) has at least \(8-k\) labels. At least five distinct actual labels therefore contain a row with \(b_iw_i\ne0\). Every one of those rows is outside the masks since \(bg=0\). The genuinely pure product \(gw\in F_7\) has representation \(u+wS(c)\) with \(u\in U,\deg S\le3\). On those off-mask rows, its left side and \(u\) vanish while \(w_i\ne0\), so \(S\) has at least five roots and is identically zero. Thus \(gw\in U\), so \(w\) is constant on each mask by division by its fixed nonzero defect value. Subtracting the respective actual mask indicators makes \(w\) identically zero on all masks without changing the three exact bands. No such normalization is asserted merely from numerical pooling when the moving coupling is zero.

## Replay

Separate exact paths check the local-power independence and the finite head-degree budget; the actual stage order and invariant cap are supplied by the written arguments and pinned preceding theorems. No whole-tableau Lean theorem or global width improvement is claimed.
