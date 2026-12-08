# Exact high-grade causal stage reduction

**Result.** A high-grade linear dependence of actual Runge--Kutta weight vectors can be turned into an exact stage deletion, provided that the necessary low-grade one-slot coefficient rows are also dependent on the actual causal suffix. This is a genuine order-preserving reduction of the ordinary tableau, not just a projection of a scalar or marked test system.

We give two general constructions and apply them to the real width-twenty order-fourteen full-\(E_{11}\), \(M_4\)-double rank tuple. They impose exact further physical rank restrictions, with no assertion that the remaining tuple or unrestricted width twenty is excluded.

## 1. High-grade changes invisible to the low-grade coefficient rows

Let \(\Phi_t(A)\) denote the Butcher weight vector for a rooted tree \(t\). We use grade \(|t|-1\) and let \(E_m\) be the span of all actual vectors of grades at most \(m\). A one-slot context is a fixed rooted expression built from an unspecified input by extensions and rooted sums with fixed original rooted trees. Evaluation of that expression on the input column is linear; after pairing with \(\mathbf b^{\mathsf T}\), the resulting row is its coefficient row. Its cost is the extra grade added to the input by the context. A context with no added grade is simply \(\mathbf b^{\mathsf T}\).

Suppose \(A\) and \(A+\Delta A\) are matrices of the same size, and let \(p\) be a positive integer. If
\[
 \Delta A\,E_m=0,\qquad 2(m+2)>p-1,
\tag{1}
\]
and every original one-slot coefficient row of cost at most \(p-m-3\) annihilates \(\operatorname{im}\Delta A\), then every elementary weight through order \(p\) is unchanged by \(A\mapsto A+\Delta A\).

To prove this, expand each extension of a rooted weight vector with \(A+\Delta A\) as its \(A\)-term plus its \(\Delta A\)-term, distributing the entrywise products. In any nonzero term containing an inserted \(\Delta A\), an innermost such insertion receives a wholly original rooted vector. Its input grade is at least \(m+1\) by (1), and its output grade is at least \(m+2\). Two insertions in separate branches would therefore cost at least \(2(m+2)>p-1\), impossible in a tree of order at most \(p\). All insertions in the term lie on one ancestry path. Choose its outermost insertion. Its output lies in \(\operatorname{im}\Delta A\); every extension and side branch outside it is original, and their total grade cost is at most \(p-1-(m+2)\). Pairing this term with the original \(\mathbf b\) therefore gives zero by the assumed context rows. The wholly original term is unchanged. This proves the assertion for every tree, including terms with several nested insertions.

The argument preserves the elementary weights themselves, not merely their linearized variations. It is valid over a commutative coefficient ring whenever the indicated annihilations hold; the reductions below use real coefficients and nonzero scalar divisions.

## 2. A linear relation and an unused low-context coordinate

Let \(\mathbf r^{\mathsf T}\) be any actual annihilator of \(E_m\), and choose a physical index \(j\) with \(r_j\ne0\). Assume \(2(m+2)>p-1\) and that every one-slot coefficient row of cost at most \(p-m-2\) annihilates the actual coordinate vector \(\mathbf e_j\), including \(\mathbf b^{\mathsf T}\). Set
\[
 \widetilde A\coloneqq A-\frac{(A\mathbf e_j)\mathbf r^{\mathsf T}}{r_j}.
\tag{2}
\]
If the perturbation in (2) is lower triangular, stage \(j\) can be removed preserving every elementary weight through order \(p\).

Indeed \(\Delta A\,E_m=0\). A context row of cost at most \(p-m-3\), when applied to \(A\mathbf e_j\), is the same original context with one extra extension, hence gives zero by the premise of cost at most \(p-m-2\). Section 1 proves exact preservation of all elementary weights for \((\widetilde A,\mathbf b)\). Since \(m\ge0\) in our applications, \(\mathbf r^{\mathsf T}\mathbf1=0\), so the actual clock remains unchanged. Column \(j\) of \(\widetilde A\) is identically zero, and \(b_j=0\). Removing this row, column and ordinary weight therefore preserves every elementary weight by the rooted recurrence on the retained coordinates.

The triangularity premise is automatic when \(j\) is the last index in the support of \(\mathbf r\): every nonzero row of \(A\mathbf e_j\) is at or after \(j\), and every nonzero column of \(\mathbf r^{\mathsf T}\) is at or before \(j\). More generally it holds whenever the first nonzero entry of \(A\mathbf e_j\) is at or after the last nonzero entry of \(\mathbf r\). If \(A\mathbf e_j=0\) initially, the stage with \(b_j=0\) is already unused. No coincidence of individual stage profiles or algebra-homomorphism property of the arbitrary relation is needed in (2).

## 3. A duplicate pair permits a compensating direction on the causal suffix

Suppose instead \(i<j\) are two physical stages whose actual weights agree through grade \(m\ge1\). Thus
\[
                       \mathbf r\coloneqq\mathbf e_j-\mathbf e_i,\qquad
                                \mathbf r^{\mathsf T}E_m=0 .
\tag{3}
\]
Assume \(2(m+1)>p-1\). Let \(P\) select all coordinates except \(j\), and let \(L\) insert the removed coordinate by duplicating the retained coordinate \(i\). Then \(PL=I\), \(LP\) fixes exactly \(\ker\mathbf r^{\mathsf T}\), and \(L\) preserves the unit and all entrywise products.

For any real column \(\mathbf u\) with \(\mathbf r^{\mathsf T}\mathbf u\ne0\), set
\[
 R\coloneqq I-\frac{\mathbf u\mathbf r^{\mathsf T}}{\mathbf r^{\mathsf T}\mathbf u},
 \qquad
 A'\coloneqq P R A L,\qquad
 \mathbf b'\coloneqq L^{\mathsf T}\mathbf b .
\tag{4}
\]
If every original one-slot coefficient row of cost at most \(p-m-2\) annihilates \(\mathbf u\), and \(A'\) is lower triangular in the retained ordering, (4) is an ordinary smaller tableau preserving all elementary weights through order \(p\).

In fact \((R-I)A\) annihilates \(E_{m-1}\) because \(AE_{m-1}\subset E_m\), and its range is contained in \(\mathbb R\mathbf u\). Section 1 with \(m-1\) applies to the modification \(A\mapsto R A\). Also \(LP R=R\), since the range of \(R\) is \(\ker\mathbf r^{\mathsf T}\). Consequently
\[
                   L A'=R A L .
\tag{5}
\]
Induction on rooted trees, using (5) for extension and the multiplicative property of \(L\) for rooted sums, gives \(\Phi_t(R A)=L\Phi_t(A')\) exactly for every tree. Pairing with \(\mathbf b\) gives
\[
 \mathbf b'^{\mathsf T}\Phi_t(A')=\mathbf b^{\mathsf T}\Phi_t(R A)
                                =\mathbf b^{\mathsf T}\Phi_t(A)
                         \qquad(|t|\le p).
\tag{6}
\]
The middle matrix \(RA\) need not itself be lower triangular; section 1 used only its elementary-weight expansion. The compressed matrix in (4) is the one for which lower triangularity is required.

There is a sharp useful causal sufficient condition here. The baseline \(P A L\) is lower triangular: all uses of the later column \(j\) are merged into the earlier retained column \(i\). If the retained row
\[
                         \mathbf a^{\mathsf T}\coloneqq\mathbf r^{\mathsf T}A L
\tag{7}
\]
is zero, there is already an exact merge, without any premise concerning low contexts. Indeed \(A\) then preserves \(\operatorname{im}L=\ker\mathbf r^{\mathsf T}\), so the same induction proves the assertion directly for \(P A L\). Otherwise let \(\ell\) be the last original retained index where (7) is nonzero. Since the original row difference \((\mathbf e_j-\mathbf e_i)^{\mathsf T}A\) is supported through \(j\) and \(L\) merges the \(j\)-column into \(i\), we have \(\ell<j\). The perturbation
\[
                A'-P A L=-\frac{(P\mathbf u)\mathbf a^{\mathsf T}}{\mathbf r^{\mathsf T}\mathbf u}
\tag{8}
\]
is lower triangular whenever \(\mathbf u\) is zero at every retained index strictly before \(\ell\). In particular we can allow a compensating direction on the entire actual physical suffix beginning at \(\ell\), not just strictly later than the removed stage.

This gives a necessary causal rank criterion whenever no smaller real tableau exists: the restriction of \(\mathbf r\) to the suffix beginning at \(\ell\) must lie in the span of the restricted original one-slot coefficient rows of cost at most \(p-m-2\). Otherwise real finite-dimensional duality supplies a suffix-supported \(\mathbf u\) annihilating those rows but not \(\mathbf r\), and (4)--(8) give the forbidden smaller tableau. This is an exact rank criterion on the true physical rows, without a nonzero pooled-weight premise.

## 4. Application to the real full-eleven M4-double tuple

Use the original width-twenty order-fourteen ranks
\[
                    (e_6,e_7,e_8,e_9,e_{10},e_{11})=(13,15,16,17,19,20).
\tag{9}
\]
Here \(M_j=\operatorname{Ann}E_{13-j}\), so \(M_1=M_2=0\), and \(M_3=\mathbb R\mathbf d\) is the true reflected cubic defect. The [original causal perturbation proof](../dirk14-width-twenty-marked-full-eleven-m4-nonzero-reverse-causal-perturbation/README.md), §2, proves the low context-row caps directly from these original grade pairings:
\[
 \begin{array}{ll}
 \text{cost at most two}:& \mathbf b\mathcal P_2(C),\\
 \text{cost at most three}:& \mathbf b\mathcal P_3(C)+\mathbb R\mathbf d .
 \end{array}
\tag{10}
\]
The calculation of these caps does not require the reverse-core rank or the visible-cubic assumption of that proof's later slope-cancellation theorem. To recall why, an extension applies the genuine adjoint primitive of the scalar polynomial with the next deficit \(M_{a+1}\), while multiplying by a fixed rooted expression of grade \(g\) takes \(M_a\) into \(M_{a+g}\) by genuine pairing. The ordinary product of the pure part is also in \(M_{a+g}\). Starting at the ordinary weights gives the scalar polynomial of degree at most the context cost plus its actual \(M_a\)-deficit. This proves (10) for all one-slot contexts.

The [unrestricted real width-nineteen exclusion](../dirk14-width-nineteen-original-complete-audit/README.md) now converts the constructions into constraints on every surviving tableau in (9).

* If \(\mathbf r\in M_3=\operatorname{Ann}E_{10}\) is nonzero, its last physical nonzero coordinate \(j\) has \(b_j\ne0\). Indeed in §2, \(m=10,p=14\), all context costs through two vanish at \(\mathbf e_j\) if \(b_j=0\).
* If \(\mathbf r\in M_4=\operatorname{Ann}E_9\) is nonzero, its last physical nonzero coordinate \(j\) cannot satisfy both \(b_j=0\) and \(d_j=0\), by §2 with \(m=9\) and context cap three. This applies to arbitrary high-grade relations, not only duplicate pairs.
* If a genuine duplicate pair agrees through grade ten, (7) must be nonzero and on the suffix beginning at its actual last retained nonzero index \(\ell\), the restrictions satisfy
  \[
                \left.(\mathbf e_j-\mathbf e_i)\right|_{\{\ell,\ldots,s\}}
                    \in\left.\mathbf b\mathcal P_2(C)\right|_{\{\ell,\ldots,s\}} .
\tag{11}
  \]
  The two stages have the same clock \(\tau\) because their grade-one weights agree. If \(\ell>i\), (11) implies \(b_j\ne0\), no other ordinary-weighted row at \(\tau\) on this suffix, and at most two distinct other weighted clock labels on the suffix. If \(\ell\le i\), both members of the pair lie on the suffix, and (11) implies \(b_i=-b_j\ne0\), no other weighted row at \(\tau\), and again at most two distinct other weighted labels. These facts follow by reading the nonzero value of the degree-at-most-two polynomial at \(\tau\) and its zero at every other weighted clock. Thus, in particular, a pair with nonzero pooled ordinary weight and \(\ell\le i\) is impossible. The literal terminal is weighted at clock one and is separated from both members of the pair by its actual coordinate mark \(\mathbf e_s\in E_7\). Hence such a duplicate pair cannot have clock one. There is no assumption that intermediate repeated physical rows are unweighted.
* If a genuine duplicate pair agrees only through grade nine, the necessary suffix span is instead the restriction of \(\mathbf b\mathcal P_3(C)+\mathbb R\mathbf d\). In particular if the later member \(j\) has \(b_j=0\), then \(d_j\ne0\), and there is no other retained coordinate \(k\ge\ell,\ k\ne i\), with \(b_k=0,d_k\ne0\). Otherwise the direction \(\mathbf u=\mathbf e_j-(d_j/d_k)\mathbf e_k\) annihilates all rows in (10) of cost at most three and has \(\mathbf r^{\mathsf T}\mathbf u=1\). This gives (4)--(8), a contradiction. The condition includes, but is stronger than, excluding a later ordinary-zero reflected-defect-live row after the removed duplicate.

For the one-reverse-core live-pool charts, a clock-local duplicate relation in \(\operatorname{Ann}E_9\) lies in the actual invariant line: a nonzero degree-one head polynomial in \(M_4\) cannot be supported on one clock among the many distinct live signed labels. If \(\mathbf d\) spans that line, the genuine pair agrees through grade ten and (11) applies; otherwise the grade-nine criterion applies. This explicitly distinguishes an actual two-coordinate duplicate from a general clock-local annihilator; only the former uses the multiplicative insertion \(L\). The constructions do not imply that every reverse-core quotient or numerical class compression is a smaller order-fourteen tableau.

## Replay

This is a structural proof using the original low-grade context rows, exact high-grade expansion, and the previously completed real width-nineteen exclusion. No new arithmetic script, native whole-tableau Lean theorem, or change in the unrestricted real stage bound is claimed.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
