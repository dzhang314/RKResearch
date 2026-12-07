# Full-eleven M4 reverse cores: an original-tableau causal perturbation barrier

**Scoped result.** In the original real width-twenty lower-triangular order-fourteen M4-double rank tuple
\[
                    (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20),
\]
use the genuine nonzero reverse-core ingress, with maximal clock-invariant \(U\subset M_6\), \(\dim U=k\), escaping head \(q\), and true reflected cubic \(d=D_3\ne0\). Assume \(k=2\), or \(k=1\) with \(d\notin U\).

Take any actual covector \(r\in M_5^0\) with head coefficient a monic polynomial of degree \(3-k\) in the reflected clock \(y=1-c\); its invariant \(U\)-part is arbitrary. Let \(j\) be its last nonzero physical index in **forward** chronology. Then
\[
 \left.U\right|_{\{j,\ldots,s\}}
   \subset
 \operatorname{span}\left\{
    \left.b\right|_{\{j,\ldots,s\}},
    \left.Cb\right|_{\{j,\ldots,s\}},
    \left.C^2b\right|_{\{j,\ldots,s\}},
    \left.C^3b\right|_{\{j,\ldots,s\}},
    \left.d\right|_{\{j,\ldots,s\}}\right\}.
\tag{1}
\]
In particular at any fixed clock, the local restriction of \(U\) to this same physical suffix lies in the span of its restricted ordinary weights and \(d\). This is an actual causal rank condition on each such suffix, not an assumption that a numerical-clock pool or a folded method retains the original order.

The reason is an order-preserving rank-one perturbation of the original tableau. Any failure of (1) would cancel the top coefficient of the actual \(N U\) quotient, and force a previously impossible signed primitive bank. This is a necessary restriction, not yet a full nonzero-core exclusion. The case \(k=1,d\in U\) remains separate.

## 1. The forbidden smaller adjoint image in the two stated core cases

Use the [M4 nonzero reverse ingress](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-ingress/README.md). Grades are tree order minus one, \(M_i=\operatorname{Ann}E_{13-i}\); \(M_i^0\) means zero at the literal terminal. Use actual reverse physical chronology for \(N\) (reversed transpose), \(Y=\operatorname{diag}(1-c)\), \(v\) (reversed ordinary weights), but keep physical forward indices for suffixes in (1). The original terminal has \(b_s\ne0,c_s=1,Ae_s=0\), hence first reverse zero row and clock with nonzero scalar base. The true first two reflected defects vanish, and \(d=N(Y^2v)-Y^3v/3\) is nonzero. The ranks and bands are
\[
 \begin{gathered}
 \dim(M_3,M_4,M_5,M_6,M_7^0)=(1,3,4,5,6),\qquad
 M_3=\mathbb R d\subset U+q\mathcal P_{1-k},\\
 M_4=U+q\mathcal P_{2-k},\quad M_5=U+q\mathcal P_{3-k},\quad
 M_6=U+q\mathcal P_{4-k},\quad M_7^0=U+q\mathcal P_{5-k}.
 \end{gathered}
\tag{2}
\]
All displayed grades below seven are already terminal-zero. These bands, the actual scalar moments through thirteen and true primitive rules, are literal at the original tableau and did not require \(C(2)\). The head has at least \(7-k\) distinct raw support labels. In the actual causal clock-local quotient \(\pi\) along \(U\), with \(E\) zero reinsertion, \(Q_*=I-E\pi\), \(T=\pi NE\), \(\beta=\pi v,\ W=\pi q\), all scalar and signed summation moments are preserved. As usual, this is an actual triangular numerical array, not an asserted smaller RK tableau.

If \(k=2\), define the top head functional
\[
                            \Lambda(u)=[y](\pi Nu/W),\quad u\in U.
\]
The quotient means the coefficient in the unique affine head multiplier, not pointwise division at a zero head. By the actual [two-core chronology](../dirk14-m4-two-core-chronology/README.md) transferred in the ingress, \(\Lambda\ne0,\ \ker\Lambda=\mathbb R d\), and \(N U\subset M_4\) is impossible. The slope-zero contradiction of that proof uses the unchanged bands \(M_4,M_5,M_6,M_7^0\), first reverse zero row, genuine scalar moments and true primitive rules through degree five. It does not need \(M_3\) itself still rank one when the slope is zero: in the slope-zero case its smaller cubic primitive and commutator caps follow directly from \(NU\subset M_4,\ N^2U\subset M_5\) and the genuine cubic scalar error in \(M_4\).

Suppose \(k=1,d\notin U\). We similarly prove that \(N U\subset M_4\) is impossible, so
\[
                             \Lambda(u)=[y^2](\pi Nu/W)
\tag{3}
\]
is nonzero on this one-dimensional \(U\). This needs a separate check of the fourth marked degree in the prior affine-cubic obstruction. Let \(u\) span \(U\), localized at clock \(\tau\) in reflected coordinates. If \(NU\subset M_4\), let \(H=\pi Nu\in W\mathcal P_1\). The actual omitted component of \(v p(Y)\) is \(\gamma p(\tau)u\) for every scalar polynomial \(p\), with \(\gamma=v_i/u_i\) at the actual eliminated earliest pivot (nonzero \(u_i\)). Thus the first two projected defects of \(T\) are \(-\gamma H,-\gamma\tau H\).

Repair these two scalar moments using the exact causal rank-one repair from the [signed affine-cubic obstruction](../dirk14-m3-affine-cubic-closure/README.md). Explicitly, choose a row functional \(\ell\) on the literal retained origin and, if needed, the first retained nonzero proper weighted debut at clock \(a\), such that \(\ell(\beta)=\gamma,\ \ell(Y\beta)=\gamma\tau\). If \(\gamma\tau=0\), the origin alone suffices. Otherwise the projected second scalar equation forces \(H=0\) at every row strictly before that first proper weighted debut: all preceding \(Y\beta\) inputs vanish there, and the second projected error is \(-\gamma\tau H\). Thus \(T+H\ell\) is lower triangular. It restores the first two exact primitives and leaves the genuine zero first row since \(H\) is zero at that origin.

Its cubic residual is
\[
                     \pi d+\gamma\tau(a-\tau) H\in W\mathcal P_1,
\]
where the formula also applies when \(\gamma\tau=0\) (then the second correction is zero). All scalar primitive errors in degrees \(j=3,4,5\) lie in \(W\mathcal P_{j-2}\) by the actual \(M_{j+1}\) bands, and the omitted and repair corrections are affine head multiples, so those bounds persist.

Crucially, because \(d\notin U\), its projected value is a nonzero multiple \(\eta W,\ \eta\ne0\), by the true \(M_3\) cap. The four marked inputs \(W Y^m,\ 0\le m\le3\), may be lifted using \(\eta^{-1}dY^m\) of genuine grades \(3+m\), with actual primitive in \(M_{4+m}\) ending in terminal-zero \(M_7^0\). Their projected primitive errors lie in \(W\mathcal P_{m+1}\) by (2); the omitted correction is again a multiple of \(H\in W\mathcal P_1\), and so is the rank-one repair. Thus **all four** marked budgets, including \(m=3\), are paid. We do not lift the fourth one as \(qY^3\) of falsely assumed lower true grade. The retained scalar moments hold through thirteen, the head has zero moments through at least degree two by its actual \(M_4\) membership, and the zero first origin has nonzero scalar entry. These are the premises of the affine-cubic signed-bank impossibility, which permits arbitrary signs, unweighted head rows, and repeated labels. Contradiction.

This latter argument also works if the exact line property of \(M_3\) is lost under a later perturbation, provided \(d\) is still its same true cubic and has a nonzero projected multiple of \(W\), with the same \(M_4,\ldots,M_7^0\) bands and actual order and scalar zero-origin data. Its marked lifts use \(d\) itself; the scalar errors in degrees three through five use \(M_4,M_5,M_6\). We make no such assertion for \(k=1,d\in U\), where the fourth marked lift from \(d\) would project to zero.

## 2. A rank-one perturbation preserving the true order

Return to physical forward coordinates, so \(q,d,r\) are covectors in the original stage space. Take
\[
                       r=u_0+q R(Y),\qquad u_0\in U,
                   \quad R\text{ monic of degree }3-k .
\]
This lies in \(M_5^0=\operatorname{Ann}E_8\) by (2). Its head part is nonzero by the raw support guard. Let \(j\) be its last physical nonzero index in forward order; it is at most \(s-1\) since \(r_s=0\).

Suppose a real column \(z\) supported on \(\{j,\ldots,s\}\) satisfies
\[
          b^{\mathsf T} C^a z=0\ (0\le a\le3),\qquad
                            d^{\mathsf T}z=0.
\tag{4}
\]
For any real \(\theta\), modify the original matrix only by
\[
                                    A_\theta=A+\theta z r^{\mathsf T}.
\tag{5}
\]
This is lower triangular because every row with \(z_i\ne0\) is at or after every possible column of \(r\). Since \(r\) annihilates one and \(r_s=0\), the original clock vector and last column are unchanged. Ordinary \(b\) is unchanged. The following proves exact preservation of all original elementary weights through order fourteen, using the **actual** one-missing-subtree degree, not an assumption that a projected array is an RK tableau.

First recall the true adjoint row for a rooted context with one input slot, of grade cost at most three. The cost is the number of extra vertices added to that input tree. Every such coefficient row belongs to
\[
                      \{b\odot p(\mathbf c):\deg p\le3\}+M_3
                                         = b\mathcal P_3(C)+\mathbb R d .
\tag{6}
\]
For completeness prove the finer statement at each cost \(m\le3\). Start with output row \(b\) at cost zero. An extension of the context applies \(A^{\mathsf T}\) to the row; the genuine reflected scalar primitive of \(b p(c)\) has degree at most \(m+1\) with deficit in \(M_{m+1}\), and \(A^{\mathsf T}M_m\subset M_{m+1}\). A rooted product by a fixed original tree of grade \(a\) multiplies the coefficient row entrywise by its true \( \Phi_t(A)\), whose scalar model is a polynomial of degree at most \(a\) and whose pure discrepancy is in \(F_a\). The scalar product has degree at most \(m+a\), and its ordinary pure product lies in \(M_{m+a}\) by pairing with \(E_{13-m-a}\) at genuine grade thirteen. The previous deficit \(M_m\) multiplied by this tree weight also lies in \(M_{m+a}\), by the true original graded product in \(E_{13-m}\). These facts prove (6); \(M_1=M_2=0\) here by full original \(E_{11}\). Costs add under extensions and rooted sums, so all one-slot contexts of the stated degrees are covered.

Expand the original rooted stage recurrence with (5), replacing each extension by its original \(A\) term or rank-one \(\theta z r^{\mathsf T}\) term, and distributing rooted products. In any nonzero term containing an inserted rank-one operation, an innermost such operation receives a wholly original rooted vector. Since \(r\perp E_8\), its input grade is at least nine, and its output grade at least ten. Thus rooted vectors of grades through nine are unchanged pointwise. In a tree of grade at most thirteen, two inserted operations cannot lie in separate branches, as each such subtree has grade at least ten and the sum would exceed thirteen. They all lie on one ancestry path. Choose the outermost inserted operation along that path. Its output is a scalar times \(z\); every operation and every other branch from there to the root is wholly original, and their total grade cost is at most three. The weighted contribution of this term is the scalar times the one-slot coefficient row of that cost applied to \(z\). By (4),(6) it vanishes. This proves exact preservation of the elementary weight of every rooted tree through grade thirteen, even when a term contains several nested inserted rank-one operations. No perturbative approximation or small-\(\theta\) assumption occurs.

Consequently (5) is a genuine real order-fourteen ordinary lower-triangular tableau for every \(\theta\). Every original stage space through grade nine is unchanged pointwise. Thus \(M_4,M_5,M_6,M_7^0\) and their exact invariant core \(U\) are unchanged. The original \(D_1,D_2,d=D_3\) are unchanged as well: the modified transpose adds \(r z^{\mathsf T}\), which is zero on each input \(b C^a\), \(0\le a\le2\), by (4); clocks are unchanged. In particular the first two defects still vanish and \(d\ne0\). The zero reverse row and its base are unchanged by the last-column property. We have **not** assumed that \(E_{10}\) or \(E_{11}\) retains its rank: this is unnecessary in §1's two forbidden smaller-image arguments, which use the unchanged bands through \(M_7^0\), actual order-fourteen primitive rules, and the unchanged true \(d\) where its fourth marked lift is needed.

## 3. Cancel the missing top coefficient

With the original clock-local projection along unchanged \(U\) as in (2), the original reversed transpose of (5) has the form \(N_\theta=N+\theta r z^{\mathsf T}\) in reverse indexing. Its top head coefficient on \(U\) is therefore
\[
                              \Lambda_\theta(u)=\Lambda(u)+\theta z^{\mathsf T}u .
\]
Indeed \(\pi r=W R(Y)\) with monic leading coefficient one in the actual degree \(3-k\). If \(z^{\mathsf T}|_U\ne0\) and (4) holds, then for \(k=2\) it is a nonzero linear functional on the two-dimensional \(U\) vanishing on the line \(\mathbb R d\); this line is exactly the kernel of the nonzero \(\Lambda\) by §1. For \(k=1,d\notin U\), any nonzero functional on its one-dimensional \(U\) is proportional to the nonzero \(\Lambda\). In either scope choose the unique scalar \(\theta\) canceling the whole top functional. Then the genuine modified tableau has \(N_\theta U\subset M_4\), by the unchanged bands, which is impossible by the appropriate argument of §1. This contradiction proves that **every** suffix-supported \(z\) satisfying (4) must annihilate \(U\).

Equivalently its restricted \(U\) is in the span of the five restricted rows \(b,Cb,C^2b,C^3b,d\); this is exactly (1), by real finite-dimensional orthogonal-complement duality. Restrict further to any numerical clock: the four ordinary restrictions there are all constant scalar multiples of the corresponding restricted \(b\). This gives the stated local span of just \(b,d\), including clocks where ordinary weights vanish.

One useful chronological choice of \(r\) is obtained by using the canonical earliest-pivot clock-local projection and replacing \(q\) by \(E\pi q\), which differs from it by a vector of \(U\) and has zero at each omitted pivot. This change preserves every band and top coefficient. Take the monic \(R\) whose roots are the first \(3-k\) distinct numerical labels with nonzero retained head in true reverse chronology. They exist by the head support of (2), and the product vanishes at every earlier head entry at those labels. Then the first nonzero reverse entry of the actual \(r\) is the first head occurrence at a *new* numerical label. Thus (1) becomes a concrete rank condition on the original reverse chronological prefix through that first remaining head entry, including the physically omitted pivots. This choice needs no assumption about scalar base of a head entry. Other choices of \(r\) or adding a localized \(U\)-part give additional valid suffix restrictions.

This is an original-tableau obstruction, not a claim that the surviving nonzero reverse-core charts are empty. Its main role is to rule out a local rank direction that becomes sufficiently visible in a causal suffix while remaining orthogonal to the actual low adjoint context rows; no unexplained polynomial-model quotient or order-preserving stage merger is assumed.

## Replay

The mathematical transfer uses the true grade-eight annihilation, context-degree calculus, and earlier checked weighted primitive impossibilities. We pin the actual nonzero-core ingress, two-core chronology and affine-cubic signed-bank endpoint. No new arithmetic script, whole-tableau Lean proof or unrestricted stage lower bound is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
