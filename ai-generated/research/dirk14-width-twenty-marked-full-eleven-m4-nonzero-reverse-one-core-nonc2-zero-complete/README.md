# Full-eleven M4-double: the one-axis non-C(2) zero reverse-pool chart is impossible

**Scoped theorem.** There is no original real ordinary lower-triangular order-fourteen width-twenty tableau in the rank tuple
\[
      (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20)
\]
with a one-dimensional reverse invariant core, failure of \(C(2)\), and all numerical-clock pools of the genuine reverse head \(q\) zero. The zero-pool census makes this the \((k,z,n)=(1,3,8)\) chart. The argument derives an actual two-mask forward pure space and reduces it to the earlier exact constant/affine cubic-line primitive obstruction, after earning both a numerical zero row and the fixed Lobatto mesh. It does not assume a literal original forward zero, add \(C(2)\) to the original tableau, or infer that a numerical quotient preserves nonlinear RK order. The one-axis \(C(2)\) and live-pool branches remain separate.

## 1. The genuine two-class third-grade space and single off-grid fibre

Use the [reverse ingress](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-ingress/README.md), [zero-pool census](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-zero-pool-census/README.md) and [additional zero-pool restrictions](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-early-zero-restrictions/README.md). Grades are tree order minus one. The actual non-C(2) tableau has \(f_3\ge2\). Write \(U\) for the maximal forward invariant core of \(F_6\), and \(U_r\) for its one-dimensional reverse counterpart. Here the true \(f_6=6,\ \dim U=3\) and the genuine forward strips are
\[
 F_6=U+h\mathcal P_2(C),\qquad G_7=F_6+CF_6=U+h\mathcal P_3(C).
\tag{1}
\]
The head \(h\) is chosen orthogonal to \(U\). The actual \(F_7\) is \(G_7\) or \(G_7+\mathbb R L_7(c)\), with the possible extra scalar line explicitly retained for now. The terminal is one, its column \(Ae_s=0\), and all of \(F_6\) is terminal-zero. We have \(q\in M_4=\operatorname{Ann}E_9\), every nonzero joint clock/grade-three-amplitude class has a genuine indicator in \(U\), and \(q\) vanishes at every physical row of those classes. The reverse core splits over these joint classes.

There are seven contributing ordinary nonterminal numerical labels (roots of the degree-seven \(H_s\) from \(e_s=H_s(c)+u_s,\ u_s\in U\)), and eight raw supported \(q\)-labels. Thus there is at least one off-grid raw \(q\)-supported label. Each such label's full nonterminal fibre indicator is in \(U\) and independent of the nonzero grade-three class indicators; the latter are zero on every raw \(q\)-active row. The rank \(z=3\) and \(f_3\ge2\) therefore force exactly two nonzero joint grade-three classes \(H_1,H_2\) (we use the same letters for their indicators) and exactly one off-grid raw \(q\)-label \(\sigma\). Write \(I_\sigma\) for its full nonterminal fibre indicator. The classes \(H_1,H_2\) are disjoint, though they can share a clock or intersect the fibre \(I_\sigma\). We obtain the literal identities
\[
      F_3=\operatorname{span}(H_1,H_2),\qquad
      U=F_3+\mathbb R I_\sigma .
\tag{2}
\]
In particular \(F_3\) is clock-invariant, and all seven contributing grid labels carry raw \(q\). No ordinary weight is presumed pointwise positive.

In fact the head \(h\) vanishes pointwise on each \(H_i\). Its restriction to that one class is clock-local and terminal-zero. By the genuine \(b\odot h\in M_6=U_r+q\mathcal P_3\), that restricted ordinary product belongs to \(U_r\) (which splits on the joint classes, while \(q\) is zero here). Its \(q\)-pairing is zero, and its \(U_r\)-pairing is zero by the same localization since \(h\in F_6\). The true local equivalence of the reverse ingress places this restricted head in \(U\). Orthogonality of \(h\) to \(U\) then forces its squared norm zero. This establishes the asserted pointwise vanishing even for a mask contained in the exceptional clock's fibre.

All true \(E_7\)-vectors are consequently constant on each class \(H_i\) separately: their canonical generators are scalar clock polynomials, \(U\), and clock multiples of \(h\). On the unmasked complement the only possible nonterminal label outside the seven ordinary roots is \(\sigma\). Indeed every such full nonterminal fibre indicator belongs to \(U\) by the terminal identity and clock locality; at a label distinct from \(\sigma\) its value on the unmasked complement must be zero by (2). The literal terminal is never masked.

## 2. The only possible true fourth/fifth bands

By (1) and the earlier clock caps, \(F_4\subset U+\mathbb R h,\ F_5\subset U+h\mathcal P_1\). The previous additional zero-pool restriction excludes \(U\subset F_4\) when \(n=8\); this uses the off-grid full indicator and its nonzero local \(qh\)-pairing against the genuine grade-four or grade-five head. Since \(F_3\) is rank two and the pure ranks strictly grow, \(f_4=3\) and \(F_4\) has a genuine moving direction:
\[
                   F_4=F_3+\mathbb R v,\qquad v=h+u_0,\ u_0\in U .
\]
If \(f_5=5\), it fills \(U+h\mathcal P_1\). Then the genuine \(I_\sigma\in F_5\) multiplied by \(v\in F_4\) gives a grade-nine vector with \(q\)-pairing \([qh]_\sigma\ne0\); the local invariant part pairs zero. This contradicts \(q\perp E_9\). Hence \(f_5=4\), and since \(F_4+CF_4\) already has rank four, it equals \(F_5\). In particular
\[
             F_5=F_3+\operatorname{span}(v,Cv).
\tag{3}
\]

Clear the two actual mask classes \(H_1,H_2\) from every tested true vector by subtracting its constant value on that class times its genuine grade-three indicator. Its values on the unmasked complement are unchanged. Use the principal lower-triangular matrix \(T\) of the physical unmasked rows, with scalar base one at every retained row, actual clock \(x\), moving head \(g=v|_{\rm unmasked}\), and \(\eta=I_\sigma|_{\rm unmasked}\). The pure bands (2)–(3) restrict to
\[
     F_4|= \mathbb R g,\quad F_5|=g\mathcal P_1,\quad
     F_6|=\mathbb R\eta+g\mathcal P_2,\quad
     G_7|=\mathbb R\eta+g\mathcal P_3 .
\tag{4}
\]
Here \(h|=g-\alpha\eta\) for one scalar \(\alpha\); on the nonterminal complement \(\eta\) is a function of the clock; the literal terminal is always kept separately, even if \(\sigma=1\). The notation \(\mathcal P_j\) denotes polynomials of degree at most \(j\).

Since \(AH_i\in F_4\), clearing each scalar input \(p(c)\) has projected correction in \(\mathbb Rg\), regardless of the two mask clocks. The genuine primitive and marked laws are consequently, with \(Jp(x)=\int_0^x p(t)\,dt\),
\[
\begin{array}{c|cccc}
\deg p\le&3&4&5&6\\ \hline
T p-Jp\ \text{ lies in}&
\mathbb Rg&g\mathcal P_1&g\mathcal P_2+\mathbb R\eta&
g\mathcal P_3+\mathbb R\eta+\delta\mathbb RL_7(x)
\end{array}
\tag{5}
\]
where \(\delta=0\) or \(1\) according to the actual \(F_7\). Moreover \(Tg\in g\mathcal P_1,\ T(Cg)\in g\mathcal P_2+\mathbb R\eta\), from clearing the genuine grade-four and grade-five lifts. The latter corrections only cost grade four. On the **nonterminal** unmasked rows all these inputs and outputs are constant on identical profiles \((x,g)\), since \(\eta\) and the possible \(L_7\) are scalar functions of the clock there. Retain the earliest physical representative of every identical nonterminal profile, reconstructing subsequent equal values from that earlier row. Keep the literal terminal as its own last selected row, not subject to nonterminal profile merging (this matters if \(\sigma=1\)). The compressed numerical matrix is causal and lower triangular, and (5) and the indicated marked laws hold exactly. This is merely a correlated linear array, not an order-preserving deletion of original stages.

## 3. An actual numerical zero row restores the fixed mesh

There are at least six distinct nonzero **nonterminal** scalar labels in this numerical bank: the seven distinct ordinary nonterminal roots avoid clock one, at most one is zero, and each has a nonzero ordinary pool while every masked class has zero ordinary pool. Thus every contributing root has an unmasked nonterminal representative, and all first-three proper-debut prefixes below lie strictly before the separately retained literal terminal. Let \(a,b\) be the first two distinct proper nonzero labels in retained chronology. If no zero label occurred before the second, the two-dimensional family \((x-a)(x-b)\mathcal P_1\) of degree at most three would have input and actual output zero through the second proper debit. Its two primitive evaluations at \(a,b\) are independent: a kernel primitive, of degree at most four, would have its origin root and double roots at \(a,b\), impossible. But the first law in (5) puts their rank at most one. Therefore a zero label occurs strictly before the second proper debit.

Now take \(P_3=x(x-a)(x-b)\) through the same prefix. Its two primitive evaluations are \(a^3(2b-a)/12,\ b^3(2a-b)/12\); they cannot both vanish at distinct nonzero \(a,b\). Thus its constant multiplier of \(g\) in (5) is nonzero. Every earlier zero-clock row has \(g=0\), and every repeat of either proper label must have exactly the same \(g\) as its first representative. This follows from the same zero-input and zero-output relation. Consequently the compressed numerical prefix through the second proper debut has exactly one zero row, of head zero, and the two proper labels. At this zero-clock row the first law of (5) is exact for all scalar polynomials through degree three, and the primitive is zero. Besides that row itself, at most the first proper row precedes it. Their labels are distinct, so Vandermonde forces all its taps to them, including its diagonal, zero. Its entire compressed numerical row is zero.

We need also an **original** pure zero at that physical representative, not just a numerical scalar-line repair. Every actual \(E_6\)-vector is constant on the two masks and on identical nonterminal unmasked profiles, by (1)–(4), the established mask constancy, and the fact that \(\eta\) is constant on each numerical clock. At the found physical zero-clock unmasked representative, the true row's sum of taps to each previous unmasked profile is zero by the compressed zero row, and the tap sums to each masked class are zero because \(AH_i\in F_4\) and \(g=0\) there. Hence the actual \(A\)-row at this representative kills **all** of \(E_6\). In the original rooted recurrence, every positive-grade tree of grade at most seven has its stage value at that row a product of at least one such child advance, each on grade at most six; all these products vanish there. Their scalar models vanish there as well because the clock is zero. Thus every true \(F_7\)-vector, and in particular \(F_6\), is zero at this physical origin.

This earns three consequences. First \(I_\sigma\in U\subset F_6\) vanishes there, so \(\sigma\ne0\). Second \(e_s=H_s(c)+u_s\) gives \(H_s(0)=0\); the normalized degree-seven polynomial orthogonal to \(\mathcal P_5\) for \((1-x)dx\) is now exactly
\[
      H_s=xD,\qquad D=L_7'/56
       =1-27x+225x^2-825x^3+1485x^4-1287x^5+429x^6 .
\]
Indeed divide out \(x\) and use the positive \(x(1-x)\) Gram and \(H_s(1)=1\). Third the extra literal \(L_7(c)\) line of \(F_7\), if present, would be nonzero at this origin, contradiction. Thus \(\delta=0\) in (5) and **the true** \(F_7=G_7\). Move the numerical zero row to first by simultaneous permutation: the whole row is zero and its old column at preceding rows was zero by lower triangularity. This preserves lower triangularity and all numerical laws while leaving every proper-label chronological ordering unchanged.

## 4. The cubic third law without a single mask clock

The laws already paid give the exact commutator caps, for \(K=CT-TC-T^2\),
\[
         K(p)\in g\mathcal P_1\ (\deg p\le3),\qquad
         K(p)\in g\mathcal P_2+\mathbb R\eta\ (\deg p\le4).
\tag{6}
\]
Expand (5) using \(xJp-J(xp)=J^2p\) and the marked advances of \(g,Cg\). For the first cap a constant \(g\)-error needs only \(Tg\in g\mathcal P_1\); for the second its affine error needs both marked advances. Thus the same matrix and actual rooted budgets pay both caps.

At the first proper debit \(a\), its head \(g_a\ne0\): otherwise its exact \(x,x^2\) primitive would make its only proper tap (its diagonal) both \(a/2\) and \(a/3\). At \(b\), if its head were zero, the marked law \(Tg\in g\mathcal P_1\) would kill its sole prior proper tap to \(a\) (whose head is nonzero), and the same two exact primitives would give the same conflict. The earlier compressed origin has zero head. Thus both are live heads. The \(P_3=x(x-a)(x-b)\) constant multiplier from §3 is nonzero. Until the third distinct proper label \(c\), the whole anchored input is zero, so every active zero would force \(g=0\) and every same-clock proper repeat would have the same head. Such repeats have already been compressed. There is therefore no interruption before this third debit.

On \(P_3\), (6) gives an affine commutator polynomial, zero at the first two live heads. It is identically zero. Its first-current value at \(c\) is minus the squared diagonal times nonzero input \(P_3(c)\), so the third diagonal is zero. Consequently the two scalar inputs \(P_3,xP_3\) have zero advances at the first three rows. Their constant and affine errors in (5) make the three columns of values \(JP_3,xJP_3,J(xP_3)\) linearly dependent at those labels; no division by the third head is made. The exact determinant in [the earlier third-gate proof](../dirk14-m4-rank-three-fifth-ingress/README.md), §4, gives
\[
                c(a^2+b^2-4ab)+ab(a+b)=0 .
\tag{7}
\]
All nonzero/distinct factors there are earned. This deduction did not use its single-mask-clock formula for the low-degree primitive errors.

The exact [fixed third-label check](../dirk14-m4-zero-pooled-reverse-head/README.md), §5, excludes (7) on any triple of distinct nonzero labels from the fixed Lobatto set, **including one**. Thus one of these first three actual labels is the exceptional \(\sigma\), outside the entire Lobatto set (in particular \(\sigma\ne1\)). All other unmasked labels except \(\sigma\) are the fixed grid or literal terminal; the separately retained terminal is last and cannot be one of these three, since six other proper nonterminal ordinary labels occur. Therefore the first three consist of the one off-grid \(\sigma\) and two fixed interior \(D\)-roots. The exact [clean chronology gate](../dirk14-m4-zero-pool-clean-chronology/README.md), §4, checks the nonvanishing primitives and affine ratios on every assignment of this role to \(a,b,c\), including the allowed quadratic roots. In particular \(JP_3\) is nonzero at all three, hence all three heads are nonzero by the constant primitive relation. Its affine multiplier for \(P_4=x(x-a)(x-b)(x-c)\) is nonzero at these three and at zero, by that same replay. The genuine zero-prefix relation before the fourth distinct proper debit now prohibits any unequal repeat or active zero in that prefix. All these are scalar consequences of the paid laws, not of the earlier proof's physical \(C(2)\) assumptions.

## 5. Literal clean profiles and enough dirty distinct entries

We require precisely the scalar profile property that paid the old fourth/fifth chronology. This follows here from the true original square \(v^2\in F_8\), where the square is entrywise. The zero-pool census gives \(E_8=E_7+CE_7\). Multiplying the literal terminal representation by \(C-I\) reduces \( (C-I)H_s(c)\) to \(U\), so all degree-eight scalar polynomials reduce to degree at most seven modulo \(U\). By (1),
\[
                      E_8=\mathcal P_7(c)+U+h\mathcal P_4(C).
\]
Write \(v^2=P(c)+u+hR(C)\) in this span. Both endpoints of \(P\) vanish: at the repaired physical origin all \(F_7,h,U\) vanish, and at the literal terminal all \(F_6,h,U\) vanish. The actual ordinary pairing \(b\odot h\in M_6\) has zero pool at every clock since the \(U_r\)-vectors and all numerical \(q\)-pools have zero local sums. Thus \(b\) kills every local value of \(h\), including when multiplied by any polynomial in the clock. It also kills localized \(U\) by true purity. Pair the square with \(b p(c)\) for all \(\deg p\le5\); the actual pure square of grade eight gives zero and the exact scalar quadrature gives \(\int_0^1 P(x)p(x)dx=0\). Since \(P=x(1-x)Q\) with \(\deg Q\le5\), take \(p=Q\) to conclude \(P=0\). This argument uses the real positive scalar Gram, not individual weight signs.

At any ordinary nonterminal grid label on the unmasked complement, \(v=h=g\) and the square identity now says \(g^2=g R(x)\). The local \(qh\)-pairing is nonzero on each of these seven labels; \(q\) vanishes on the erased classes and has zero local sum. Hence there are exactly two unmasked amplitudes there, \(g=0\) and \(g=R(x)\ne0\), with a genuine clean zero-head profile and a dirty nonzero-head profile. Moreover \(b\)'s local \(h\)-pairing is zero as above, so the nonzero-head profile's pooled ordinary weight is zero. The literal clean receives the ordinary pool at that label. At the off-grid \(\sigma\), the square identity likewise gives a scalar monic quadratic in \(g\) (all \(U\)-directions reduce to constants on that fibre), so at most two unmasked amplitudes there; the nonzero \(qh\)-pairing gives exactly two. These profile claims include possible original repeated physical stages, which are already represented by the causal numerical compression. They do not assert equality of raw tap coefficients.

At each proper grid clean, (5) gives exact scalar primitives through degree six, since \(g=0,\eta=0,\delta=0\) there. The advance \(T\eta\) is also zero there: clear the actual grade-six \(I_\sigma\) on the two grade-three masks and use \(AF_6\subset F_7=U+h\mathcal P_3\). There is no nonterminal unmasked row at clock one, by the terminal representation and \(\sigma\ne1\). Thus the literal terminal is retained singly and \(T e_s=0\) persists. At any proper grid clean, the degree-six cardinals of the seven nonterminal fixed grid labels therefore have row tap sums exactly equal to their primitives, because taps to the off-grid fibre sum zero and the terminal column is zero. The [clean chronology replay](../dirk14-m4-zero-pool-clean-chronology/README.md), §4, checks that every such cardinal primitive from one interior \(D\)-root to another is nonzero. It follows by **actual chronology** that before the first proper clean, at least five other distinct interior fixed labels have already appeared, at their dirty profiles. The exceptional \(\sigma\) too appeared among the first three live heads. Thus the fourth and fifth distinct proper debuts are still before any clean, and are dirty \(D\)-roots. The compression has at most one dirty profile at each such fixed label; repetitions of that profile cause no new numerical row.

## 6. Transfer of the actual fifth-debut exclusion

We have now exactly the numerical hypotheses of the [earlier zero-pool fifth-debut exclusion](../dirk14-m4-rank-three-zero-pool-fifth-exclusion/README.md), §§1–4, with its \(h\)-line projection replaced by the present genuine two-mask clearing. Its \(\beta\) is one, the numerical origin is a true zero row, and \(\pi F_5,\pi F_6\) are respectively \(g\mathcal P_1,\ g\mathcal P_2+\mathbb R\eta\), with \(\eta\) the single exceptional clock indicator \(\sigma\). The scalar primitive laws through degrees three, four, five from (5) and commutators (6) are exactly its required budgets; no extra scalar grade-seven line appears. Its first three proper labels have nonzero head, satisfy (7), and include precisely one exceptional \(\sigma\) and two interior fixed roots. Its third actual numerical diagonal is zero, and we verified no unequal repeat or active zero before the fourth. The fourth and fifth distinct actual proper labels are dirty interior fixed roots by the paid clean cardinal taps, not presumed by scalar quadrature alone.

Normalize the nonzero cubic primitive coefficient by replacing the numerical head with \(r\) so that \(T P_3=JP_3-r\). This is the exact common scale at the first three, since their \(P_3\)-advances are zero. The earlier proof's true degree-four primitive affine multiplier then obeys its stated interpolation and fourth quadratic equation. Its degree-four commutator may have the local \(\eta\) term only at \(\sigma\), just as in (6); its fourth and fifth labels are outside \(\sigma\). The true degree-five primitive is \(JP_5+r L_5+\lambda\eta\) with \(L_5\) quadratic and \(P_5=x(x-a)(x-b)(x-c)(x-d)\), exactly as in its §2. Before the fifth, an extra row can only be an active zero or another unequal \(\sigma\)-profile: repeats of earlier dirty fixed profiles were compressed and no clean yet occurred. Its exact quadratic-norm guards exclude both interruptions. The two resulting numerical commutators at the fifth therefore give precisely the two quadratics in its §3, with true prefix tap sums, no pointwise tap replacement. Its resultant norm calculation tests every ordered role assignment \((a,b,c,d,e)\), including the actual quadratic exceptional roots and all required nonzero denominators. This is a transfer of its scalar calculation after re-earning the original hypotheses, not use of a width-nineteen conclusion at width twenty. The resulting contradiction proves the claimed one-axis non-C(2) zero-pool exclusion.

### Replay

Only the necessary direct original ingress, zero-pool rank restriction, and genuine old numerical endpoints are pinned. The new mathematical proof rebinds the actual pure ranks, origin, local masks and numerical causality; the exact third, clock cardinal, interruption and fifth norm arithmetic already resides in those pinned papers. No duplicated arithmetic script, new whole-tableau Lean-native theorem, or unrestricted stage-count improvement is asserted.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
