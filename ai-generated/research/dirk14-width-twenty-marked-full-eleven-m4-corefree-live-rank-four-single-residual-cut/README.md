# M4-double live rank-four: arbitrary dead fourth and the single residual with refunded literal masks

**Scoped theorem.** In the original real ordinary width-twenty order-fourteen rank tuple
\[
                     (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
with zero reverse invariant core, \(C(2)\), live \(q\)-pools, forward invariant rank four, and three literal joint-zero axes, suppose the genuine invariant projection has a zero-base residual. If \(F_5\cap U_f=K\) (the three literal masks), this is impossible. In particular a surviving such rank-four residual must have the affine reflected cubic multiplier root at its actual residual clock, and must meet the narrower fourth/fifth rank conditions in §3. Other residual multiplicities and lower forward invariant ranks remain separate.

The new common-array ingredient is that a dead fourth proper base-live row is impossible with the exact quadratic scalar/marked bank even allowing arbitrary head-only interpositions after fourth. Earlier endpoints treated certain repeated labels; we exclude any potential common multiplier root for an arbitrary fourth diagonal.

## 1. Generic quadratic-bank dead-fourth obstruction with head-only rows

Consider a real lower triangular retained matrix \(T\), numerical diagonal clock \(C\), normalized scalar base \(\beta\) with each nonzero entry equal to one, and head \(g\). Assume the genuine first zero row/clock with base one and head zero, at least five distinct nonzero base-live clocks, and full local trace in the following sense: at most two rows at any one label, every zero-base row has nonzero head, and any two base-live peers have unequal heads. Suppose the exact primitive bank is
\[
              T(\beta p)-\beta Jp\in g\mathcal P_2\quad(\deg p\le6),
                    \qquad Tg,\ T(Cg)\in g\mathcal P_2 .
\tag{1}
\]
No degree-five affine refund is needed for this first ingredient.

Write \(t_1,\ldots,t_5\) for the first five distinct nonzero base-live clocks by actual retained chronology, \(V_a\) their initial monic hull. The rank-three primitive detector \(xV_3\mathcal P_2\) from the [complete C(2) zero-pool proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-eight-zero-c2-complete/README.md) applies to (1): its inputs vanish throughout the strict fourth proper prefix, the three primitive values are independent by four double roots in degree at most seven, and a zero-base residual or completed base-live repeat would force every quadratic multiplier to vanish at that label. Thus all first-three heads are nonzero and the strict fourth prefix is uninterrupted. This pays precisely the genuine first-three input assumptions of the [dead-fourth direct calculation](../dirk14-width-twenty-marked-c2-dead-fourth-direct-exclusion/README.md).

Suppose the actual fourth proper head is zero and normalize that clock to one. Write \(\eta\) for its actual normalized diagonal (not assumed zero). The cited dead-fourth derivation from (1) gives its three-donor hull \(U_3\) and barycentric numerator \(N\), with exact guard \(\eta\ne1/12,1/15\). In its normalization
\[
 \begin{split}
 U_3&=x^3+\frac{12-156\eta}{84\eta-7}x^2
                 +\frac{84\eta-6}{84\eta-7}x
                 +\frac{4-60\eta}{5(84\eta-7)},\\
 \mu_j&=1/(j+2)-\eta,\qquad
 N=\mu_0 x^2+(\mu_1+[x^2]U_3\,\mu_0)x+
              \mu_2+[x^2]U_3\,\mu_1+[x]U_3\,\mu_0 .
 \end{split}
\]
For \(V=(x-1)U_3,\ f=xV\), the exact primitive multipliers of \(f,xf\) on the live first three donors are \(R_f=\operatorname{rem}_{U_3}(NJf/x)\) and \(R_{xf}=\operatorname{rem}_{U_3}(NJ(xf)/x)\). Both are determined by their three earlier live-head reads. The earlier proof checks repeated-label guards. Here the new exact resultant is
\[
 \operatorname{Res}_x(R_f,R_{xf})
                 =-\frac{(15\eta-1)^2(20\eta-1)}
                         {416918643750000(12\eta-1)^5}.
\tag{2}
\]
For \(\eta\ne1/12,1/15,1/20\) this is nonzero; at the only additional potential value \(\eta=1/20\) the first multiplier specializes to the nonzero constant \(1/70560\). Thus these two actual multipliers have **no common finite root** at any paid real diagonal, including the degree-drop case.

Any first extra row between the fourth and the distinct fifth has zero scalar inputs and outputs of \(f,xf\) through it, since the inputs vanish on all earlier labels and either the extra repeats an earlier base-live label or has zero base. For a zero-base residual, its nonzero head forces both multipliers zero at its own clock. For a base-live repeat the equal scalar primitive values at the two peers and unequal heads again force both multipliers zero at their clock. This applies even to a repeated origin or dead fourth (independently of its diagonal). Equation (2) makes either type of extra impossible, irrespective of its label. With no extra, the exact uninterrupted fifth cross of the cited dead-fourth direct calculation applies: the scalar head interpolant matches the genuine head at the literal origin and first four, the true quadratic scalar and marked laws are exactly (1), and its polynomial cross \(x^3V(x)(x-1)^2/84\) is nonzero at the distinct nonzero fifth. This contradiction excludes the dead fourth in the whole bank (1).

We also use the explicit-fourth obstruction established in §2 of the [complete C(2) zero-pool proof](../dirk14-width-twenty-marked-full-eleven-m4-corefree-eight-zero-c2-complete/README.md). That section uses only the generic bank (1) and local rank/chronology just stated, not fixed numerical grid; its exact live explicit-fourth cross covers any interposed extra with simultaneous multiplier root (necessarily the fourth clock, with the adjusted mark vanishing there whether base-live or zero-base). Thus the true fourth proper row has both **nonzero head and nonzero diagonal** in this generic bank.

A useful consequence: if such a bank also has affine primitive error at scalar degree at most five on an evaluation cut \(p(\sigma)=0\), the fourth proper clock must be \(\sigma\). Otherwise \(p=xV_3(x-\sigma)\) passes the cut and is nonzero at the fourth, the quadratic commutator vanishes on the three earlier live heads and hence identically, and the fourth pivot forces its diagonal zero. This is impossible by the above explicit-fourth obstruction. Moreover when \(\sigma\) shares a base-live fourth row, that row must have live head. This conclusion spends only the actual evaluation cut and generic bank, not a fixed head profile.

## 2. The local indicator residual and its exact evaluation cut

Return to the theorem, using the [M4 common flag](../dirk14-width-twenty-marked-full-eleven-m4-corefree-low-products-nine-zero-regular-singleton/README.md), and the [rank-four projection theorem](../dirk14-width-twenty-marked-full-eleven-m4-corefree-live-rank-four-projected-nonzero-base/README.md). The latter closed every rank-four case with no zero base and every two-clean case. Here \(U=U_f\), \(K\) is the actual three-axis literal mask, and \(U/K\) has rank one. Every nonliteral local invariant direction is supported on ordinary-zero dirties and has local \(q\)-dot product zero. Thus the sole extra direction \(u\) is supported on exactly two ordinary-zero dirties at some clock \(\sigma\) (three would give at least two independent local directions). The earliest-pivot nonliteral projection has a zero-base residual exactly when their two entries of \(u\), after normalizing its earliest entry to one, are both one. Equivalently the two physical \(q\)-entries are opposite, and \(u\) is the full indicator of this supporting pair. The label's total dirty \(q\)-pool need not vanish if a further ordinary-weighted dirty is present.

Project along \(U=K+\mathbb Ru\) with chronological first pivots and normalize surviving nonzero scalar bases to one. By the actual local \(E_7\)-trace, the retained zero-base residual has nonzero head and all base-live peers differ in normalized head; the retained local span is precisely \(\beta,g\), dimension at most two. All the hypotheses of the general bank (1) now follow from \(F_6=U+h\mathcal P_1,\ F_7=U+h\mathcal P_2\), the actual omitted correction \(-\pi A Q\), and the retained scalar moments with origin zero. There are at least five distinct nonzero base-live clocks by positive ordinary moments through degree thirteen: otherwise the square of \(x\) times their at-most-four-label hull contradicts the positive integral. The literal terminal can be included as a last base-live clock; none of the generic proof requires a sixth proper row.

If any base-live peer shares the residual label \(\sigma\), its head is zero. Indeed a further ordinary-zero dirty at that label would give another independent invariant direction, contrary to \(\dim U/K=1\); literal joint-zero axes were eliminated. A retained row there outside the residual is therefore ordinary-weighted (possibly an actual clean or the terminal), with unaltered coordinate. The true \(b\odot h=qT_4(C)\) from \(h\in F_6\) has polynomial multiplier of degree at most four. On either of the two ordinary-zero supporting dirties it forces \(T_4(\sigma)=0\), hence the actual \(h\)-value at every ordinary-weighted row there is zero. Projection does not change a weighted row. This covers also the actual clean and terminal, already paid zero pure head. Thus a base-live row at \(\sigma\) cannot be the live fourth of the preceding ingredient.

Suppose \(F_5\cap U=K\). The actual omitted component of the scalar input on \(U\) is its literal mask values plus \(p(\sigma)u\), since \(u\) has two equal indicator entries and its earliest pivot is used. Consequently \(p(\sigma)=0\) pays omission in \(F_5\); the degree-five affine law on that cut follows from its genuine \(F_6\) advance. By §1 the fourth proper clock must equal \(\sigma\), but if it does its head is dead, contradiction. This excludes the whole stated refunded-literal-mask single-residual case, irrespective of sign of ordinary weights, repeated proper clocks, or numerical value of \(\sigma\) (including zero or one).

## 3. Exact remaining conditions for three literal masks and a residual pole

Let \(d=qL(C)\) be the actual nonzero cubic reflected defect, with \(\deg L\le1\). Since this rank-four residual has at most one nonterminal weighted clean by the earlier rank-four theorem, the true quartic contrast gives \(L(C)F_4=0\) on every dirty row. Therefore if \(L(\sigma)\ne0\), all \(F_4\) vectors have zero component on the sole nonliteral local direction, so \(F_4\subset K\).

The full affine law excludes \(U\subset F_5\), leaving \(f_5=3\) nonmoving, or \(f_5=4\) moving with actual invariant intersection rank three. For \(f_5=3\), \(f_4=2\) and \(F_4\) cannot be invariant at this unit gain; \(F_5=F_4+CF_4\). If \(F_4\subset K\), this gives \(F_5=K\), impossible by §2. Hence a surviving rank-three fifth needs \(L(\sigma)=0\) and a genuine nonliteral component in \(F_4\). In that case \(F_3\) must be clock-invariant (if not, \(F_4=F_3+CF_3\subset K\)); \(F_5\) cannot be invariant because projection along an invariant rank-three \(F_5\) kills the degree-four primitive discrepancy and has correction rank at most one (it kills \(AF_4\subset F_5\)), contradicting the degree-four two-debut primitive rank two. Thus \(F_5+CF_5=U\). Its complementary generator from \(F_4/F_3\) must have nonzero components on three distinct local clocks modulo \(F_3\), including the actual pole-pair direction. This is only a reduction.

For the moving rank-four fifth choose a genuine \(w_*\in F_5\) with nonzero exterior head, scaled to project to \(g=\pi h\). The two physical heads at the supporting pair differ by full local trace, so the local \(qh\)-pairing on that pair is nonzero (its \(q\)-entries are opposite). For any \(f\in F_4\subset U\) write \(f=f_K+c u\). Its true grade-nine product with \(w_*\) is annihilated by \(q\), so \(c=0\) by the nonzero local \(qh\)-pairing and the vanishing of \(q\) on the masks. Thus \(F_4\subset K\). If \(f_4=3\), then the invariant \(F_4=K\) demands \(f_5\ge5\), impossible here; therefore \(f_4=2\). If \(F_4\) is noninvariant, \(F_4+CF_4=K\subset F_5\) pays the excluded \(F_5\cap U=K\). Hence a surviving moving fifth requires invariant \(F_4\) of rank two. Moreover for any \(f\in F_5\cap U,\ f=f_K+c u\), the true grade-ten product with \(w_*\) is annihilated by \(d=qL\), giving \(L(\sigma)c=0\) after the same nonzero local pairing. Unless \(L(\sigma)=0\), this pays \(F_5\cap U=K\) and the evaluation-cut contradiction. So this surviving moving case also requires the genuine root of \(L\) at the residual, invariant rank-two \(F_4\subset K\), and an invariant fifth intersection different from \(K\). These residual-pole cases are not closed here.

## Replay

The new two-path exact arithmetic derives the primitive multipliers from the actual dead-fourth donor formulas, checks (2) independently by a resultant or its cleared leading-coefficient expression, and checks its specialization at the apparent degree drop. All other conclusions are exact low-grade/causal-repair scope deductions from the pinned direct endpoints. No new native whole-tableau proof or unrestricted width claim is made.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
