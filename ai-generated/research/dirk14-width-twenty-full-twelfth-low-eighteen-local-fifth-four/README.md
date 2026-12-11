# The full-twelfth local reverse line cannot have a four-dimensional fifth

**Theorem.** No original real ordinary lower triangular twenty-stage order-fourteen Runge–Kutta tableau with full \(E_{12}\) and ranks \((e_6,e_7,e_{11})=(12,14,18)\) has the local-line reverse arrangement and \(f_5=4\). Both shared and disjoint supports of the local line and main generator are included. The \(f_5=3\) local-line case is not included.

## 1. Six effective clean or ghost classes

Use the [physical support result](../dirk14-width-twenty-full-twelfth-low-eighteen-support-reduction/README.md). Write \(M_j=\operatorname{Ann}E_{13-j}\). Here \(M_j=\mathbb R d+\eta\mathcal P_{j-2}\) for \(2\le j\le6\), and \(\eta\mathcal P_5\subset M_7\). The actual \(\eta\) masks kill scalar powers through degree eleven. In this \(f_5=4\) case the support of \(d\) is a pair \(D=\{i,j\}\), \(i<j\), at a single clock, with \(d\) a nonzero multiple of \(\mathbf e_j-\mathbf e_i\). The true rooted entries on the pair agree through \(E_{11}\). We do not delete either physical row.

On the support of \(\eta\) the \(E_6,E_5,E_4\) traces are scalar through degrees six, five, four, respectively. For the fourth, \(\eta\odot E_4\subset M_6\) by the genuine \(4+7=11\) product. The local \(d\) term is absent because every \(E_5\) input is constant on \(D\) and \(\eta\perp d\). For \(f\in F_j\), \(j=4,5,6\), its ordinary mark is \(b\odot f=\eta T(c)+\alpha d\), \(\deg T\le j-2\).

If \(D\) shares the \(\eta\)-support, both its rows do, and there are fourteen active physical rows of \(\eta\) (thirteen numerical labels). Use the six individual rows outside this support. Otherwise there are thirteen singleton \(\eta\)-rows. Outside them use the five physical rows outside \(\operatorname{supp}(\eta)\cup D\) as singleton classes, together with the two-row class \(D\). Thus in either case there are six classes outside the active support. All numerical values on a class are common for every genuine \(E_j\), \(j\le11\). Its class indicator lies in \(E_7\): it is killed by \(M_6\), since \(\eta\) is zero there and the \(d\)-sum on the class is zero.

Call a class weighted if its total ordinary weight is nonzero, and a ghost otherwise. Let \(m\) be the weighted-class count and \(k=6-m\) the ghost-class count. Each \(F_6\) vector is zero on each weighted class: sum \(b\odot f\in M_6\) on that class to obtain its nonzero ordinary pool times its common value, hence zero. The same holds for \(F_7=F_6+CF_6\). Weighted class clocks are distinct, since their actual indicator columns in \(E_7\) are distinguished by their scalar degree-seven profiles on weighted classes. One at clock zero must contain the literal first row, since all \(F_7\) entries at that first row are zero. This does not say that both members of a weighted local pair are physically first.

Any ghost-class indicator not containing the literal first row has scalar profile proportional to \(L_7\), by the true pairings with \(\mathcal P_6\) and its zero ordinary pool. Its zero first entry forces that profile to be zero. It is thus in \(F_7\), and as a genuine invariant single-clock indicator it is in \(F_6\) by the paid clock-exit test. Let \(K_0\) span these indicators, excluding the literal first class if ghost. The pure \(F_6\) profile kernel on \(\eta\) is exactly \(K_0\): each kernel vector vanishes on the weighted classes and the literal first class, and is constant on each other class. The invariant cap gives \(\dim K_0\le3\), so in particular \(m\ge2\).

## 2. The full profile families and the low-clean exit

For a true \(f\in F_6\) with \(\eta\)-profile \(P\), subtract its actual ordinary mark from \(bP(c)\). Outside the \(\eta\)-active rows this contrast has pooled values \(b_{\rm class}P(c_{\rm class})\) on weighted classes and zero on ghosts, because \(f\) is constant on each class and vanishes on the weighted ones. The \(\alpha d\) mark contributes no scalar moment. Therefore
\[
 \int_0^1 P(x)Q(x)\,dx
   =\sum_{\rm weighted\ classes}b_{\rm class}P(c_{\rm class})Q(c_{\rm class})
      \quad(\deg Q\le7).
\]
The signed degree is \(4+7=11\), the ordinary degree is \(6+7=13\). The identical \(F_5\) formula holds through degree eight, since its signed mark has degree at most three and its scalar profile at most five. These are actual univariate scalar identities and do not require a positive ordinary weight on any raw row.

The [exact clean reciprocity and saturation proof](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#1-the-exact-profiles-available-at-the-weighted-clean-rows) uses precisely the indicators in \(E_7\), zero \(F_7\) on their classes, the literal-origin scalar anchoring, and the displayed scalar moments. It thus applies with the weighted classes in place of individual weighted cleans. In detail the scalar model of a class indicator at \(a\) has form \(b_{\rm class}K_6(x,a)+\gamma L_7(x)\). Evaluate it at other weighted classes and the literal first, as in that proof: either all weighted labels are Gauss or none are, and in the latter case \(L_6(a)/L_7(a)=\lambda a-1\) for a common \(\lambda\). The profile space of \(F_6\) has rank at most \(m-1\) unless the first class is ghost and all weighted labels are Gauss, when it has rank at most \(m\). Indeed the non-Gauss \(L_7\) amplitude constraint is nonzero, or all Gauss and literal first not ghost makes the real \(P(0)=0\) anchor nonzero on every individual Gauss cardinal. For a first ghost and non-Gauss labels the total dimension bound is \((k-1)+(m-1)=4\), impossible. In each surviving case the total bound is five and saturated.

If \(\dim K_0=3\), there are three weighted classes when the literal first is not ghost, or two Gauss weighted classes otherwise. Their true \(F_5\) profile rank is at most one. With two Gauss use the nonzero \(L_6\) amplitude constraint. With three Gauss the \(L_6\) and origin-kernel constraints are independent since \(K_6(0,a)/L_6(a)\) is a fixed nonzero multiple of \(1/a\) on the distinct Gaussian labels. With three non-Gauss labels, the \(L_6,L_7,L_8\) constraints include both \(L_7(a)\) and \(aL_7(a)\) by the three-term recurrence, since one of the slopes \(\lambda,(30-7\lambda)/8\) is nonzero. The \(F_5\) formula through degree eight pays all of these. Thus its kernel is the full \(K_0\), and \(F_5=K_0+\mathbb Rw\) with \(w\) cleared on the actual mask classes. The two true clock steps give \(F_6=K_0+w\mathcal P_1,\ F_7=K_0+w\mathcal P_2\). The [refunded five-knot proof](../../lower-bounds/proof-dependencies/dirk_grade_five_single_head_refunded_fifth_debut_through_seven_20261123.md) applies to these disjoint physical single-clock mask indicators, and at least five distinct nonzero exterior clocks occur already on \(\eta\). This contradicts the required rank-three \(K_0\).

Thus there are at least three weighted classes if the literal first is ghost (then all Gauss), or at least four if not. The exact earlier saturated profile families are available: for Gauss, the spans of \(L_7/(x-a)\), subject to the first anchor when needed; for non-Gauss, the pair profiles \(M/[(x-a)(x-t)]\) with \(M=L_6-(\lambda x-1)L_7\), and their permitted linear combinations. Every selected profile \(P\) gives a genuine \(E_6\) input by subtracting its true \(F_6\) lift from \(P(c)\) and clearing \(K_0\). When the first class is ghost we use only the profiles with \(P(0)=0\), so the first class is clear on every member. The resulting input is supported on precisely the selected weighted classes and has common values \(P(a)\) there.

## 3. Physical directions of the clean primitive gates

Order the weighted classes by their **earliest actual physical member**. The forward primitive at a receiving class earlier in this order than the entire support vanishes: at its earliest actual member every input in that support is strictly later, and the pure grade-seven discrepancy is zero there. This pays exactly the [fixed Gauss, fixed \(\lambda=0\), and three-later non-Gauss gates](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#2-fixed-gauss-and-three-later-gates) of the prior proof. For Gauss the first class and two later are available. For \(\lambda=0\), the earliest proper class has two later proper classes; for \(\lambda\ne0\) it has three later proper classes except in the one case of four classes with the literal first in the weighted origin. The prior fixed norms and cubic remainder check therefore eliminate all but that exact case. No assumption about the placement of the second raw member of \(D\) was used.

For the remaining weighted origin plus three proper labels, write the class order \(0,r,a,t\) and set
\[
                         G=M/[x(x-r)(x-a)(x-t)] .
\]
The saturated \(F_6\) family contains \(G,x^2G\), and their lifts can be cleared on every true ghost indicator. They are already zero on the first class if it is ghost, though here it is weighted. They vanish on every weighted clean class. Write \(b\odot f_G=\eta T_0(c)+\alpha d\). Pointwise, \(b\odot f_{x^2G}=C^2(b\odot f_G)\): it holds from the profiles on \(\eta\) and from pure zero on the weighted classes; on a disjoint ghost pair both lifts are cleared, while elsewhere all ordinary entries on ghosts are zero. Thus \(x^2T_0\) agrees with a polynomial of degree at most four on the at-least-twelve distinct \(\eta\) labels outside \(D\); it has degree at most six, so equality is exact. Hence \(T_0\) has degree at most two. For \(P=(x-t)G\) the contrast
\[
                   bP(c)-(C-tI)(\eta T_0(c)+\alpha d)
\]
has genuine signed grade five: its mark is in \(\eta\mathcal P_3+\mathbb R d=M_5\), and \(P\) has degree at most five. If \(D\) is a disjoint ghost with zero pool, also subtract its literal contrast there, a multiple of \(d\) because both entries have the same scalar factor and zero sum. The result is supported on the earlier weighted classes. It has the correct signed primitive profile, with discrepancy in \(M_6\).

It remains to verify the **reverse** zero at the last clean without imposing a false single-row chronology.

* If \(t\) is a singleton, all earlier singleton inputs are physically earlier. If the disjoint weighted class \(D=\{i,j\}\) is among the earlier classes, its first member is earlier. Even if \(j\) follows the singleton receiver, its tap into that receiver's column is zero: \(A^{\mathsf T}d\in M_3\) has zero entry in that column outside the supports, so \(A_{j,t}=A_{i,t}=0\). Thus the numerical reverse primitive receives no input and the actual \(M_6\) discrepancy is zero at this clean singleton.
* If \(t\) is the weighted pair class, every other weighted class is singleton and earlier than its first member. Both numerical reverse outputs are zero by triangularity. Sum the two discrepancy values: the \(d\) contribution has sum zero, and \(\eta\) is zero there. Its nonzero ordinary pool therefore multiplies a zero scalar primitive.

In both cases \(\int_t^1 P(x)\,dx=0\). This is exactly the independent reverse primitive used in the [last-origin clean exit](../dirk14-width-twenty-deficient-twelfth-low-nonplateau-complete/README.md#3-the-last-origin-clean-case). Its other forward test was just paid at the earlier proper class \(r\). Both exact resultant conditions now apply to the actual numerical \(r,a,t\), with the inherited distinct proper labels, \(L_7(r)\ne0,\lambda\ne0\). They contradict that exact guard as in the earlier exit. This excludes the entire local-line \(f_5=4\) case without performing any same-clock change to the tableau.

## Replay

The two modes check the local class counts and exact scalar/signed degree budgets with the directly pinned support proof, refunded mask lemma and prior arithmetic gates. This proves a mathematical branch exclusion, not a Lean-native certificate or a claim about the local-line \(f_5=3\) case.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
