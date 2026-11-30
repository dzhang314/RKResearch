# Dense-five old heads: rank at least three, with only one quadratic defect label left

This extends the exact distinct-clock midpoint theorem and the first repeated-clock pruning. It excludes **every** dense-five augmentation of a real seven-stage strict ordinary-six bank having defect rank at most two, and **every** such augmentation with two or more distinct quadratic-defect clock labels. Repeated or zero raw clocks and signed or zero weights are allowed. The only unclosed old-bank geometry here has exactly three defect directions and one quadratic-defect label. No claim about a width-twenty order-twelve method follows.

## Ingredients and notation

Normalize the old interval to 1. Write \(\Phi_\tau\) for genuine normalized tree profiles, \(U_\tau=|\tau|A\Phi_\tau\), and \(D\) for their through-five differences from the pure clock powers. A putative dense B5 through the appended faithful endpoint gives actual \(V_5=P_{\le4}(C)\oplus D\), so \(r=\dim D\le3\). Every \(D\)-entry at origin and the appended faithful endpoint is zero. Let \(k\) count the clock labels of \(\delta_2=2AC-C^2\) on which at least one physical entry is nonzero. A nonzero quadrature needs some nonzero raw clock; the first such clock is quadratically rough, so \(k\ge1\). For each through-size-three actual stage defect \(\delta_3\), both \(\delta_3,C\delta_3\in D\). True ordinary six annihilates \(D\) by \(b,bC\), and pays the quadratic defect clock moments through degree three. The first pruning packet already excludes \(k\ge3\), \(k=2\) with independent square, and \(k=2,r=2\). It also excludes \(r=1\) and \(k=1,r=2\) with independent square. We address the two remaining assertions needed here.

We use two facts from the earlier complete distinct-clock proof which themselves do not need raw distinctness: positive scalar B6 needs three distinct nonzero live clock labels, and three distinct nonzero physical through-four truthful clocks are impossible in at most seven rows (true chain-four delays them to rows 5–7, and two different consecutive truthful B4 clocks at rows 5 and 6 are impossible). These facts do not assume the \(b_i\) are positive.

Whenever \(r=3\), the augmented V5 has full rank eight, hence original V5 rank seven. Consequently the actual old identity \(bA=b(1-C)\) follows: both sides agree on true V5 by ordinary six, using a unary and a leaf extension respectively. In particular the appended endpoint clock 1 is already the clock of the last output-live original row. Thus, if \(L\) is the number of distinct original scalar labels including 0, dense B5 requires \(L\ge5\) without the benefit of a new appended label. A pure clock-block indicator in \(D\) is fatal at \(L=5\); two such indicators at distinct labels are fatal at \(L\le6\) by the polynomial vanishing at the at most four other labels. If a singleton rough raw clock has zero ordinary weight and its label is otherwise unshared, its indicator is a pure clock block even after appending 1: the last live row already has clock 1, which cannot be this dead singleton.

## Two labels, rank three, dependent square

Let \(a,b\) be the two quadratic labels. The dependent square implies each nonzero \(\delta_2\) is constant within its rough subset of either clock block. Hence \(E=\operatorname{span}(\delta_2,C\delta_2)\) is the span of the two rough-subset indicators, is \(C\)-invariant, and \(b\) annihilates each such subset. (The \(b\) here in a row product denotes the ordinary output row, not the name of the second clock.)

Suppose some size-three defect leaves \(E\). Then \(D/E\) is one-dimensional and invariant under \(C\); we may take a complement \(g\in D\) supported at one label \(\ell\). Indeed \(Cg-\ell g\in E\); subtract the permitted rough-subset multiples at different labels to localize \(g\). All quadratically honest rows outside \(\ell\) are through-four truthful. Thus \(\ell\) must supply a nonzero live scalar label not borne by other truthful B4 rows; at least two **other** distinct nonzero live labels are ordinary truthful B4 rows. If \(\ell\) is different from \(a,b\), its grade defect \(g\) must have at least two nonzero physical coordinates there, since \(bg=0\), and otherwise any nonzero shifted mass at \(\ell\) is carried by a truthful B4 row. Counting the six original nonorigin slots leaves exactly two raw rows at \(\ell\), two truthful B4 rows, and a singleton rough row in each of \(a,b\). The raw scalar labels are among \(0,\ell,u,v,a,b\). If either rough singleton shares a label with origin or one of the other nonzero sites, there are at most five labels; the other is either an isolated pure mask, which is impossible, or there are at most four labels. If neither shares a label, both singleton rough masks are pure blocks, impossible at at most six labels.

If \(\ell=a\) (similarly \(b\)), its live aggregate must be from at least one quadratically honest row at \(a\), since the total rough-subset mass is zero. It cannot all be from physically B4-truthful rows. Thus \(g\) is nonzero with some output-live honest physical coordinate there. A two-row block (one rough, one honest) would have full two-dimensional defect space and both weights zero; therefore at least three raw rows at \(a\) are needed. Counting again gives exactly three at \(a\), one rough singleton at the other label and two further distinct truthful B4 labels \(u,v\). The singleton either adds a fifth label whose pure cardinal belongs to \(D\), impossible, or adds no label and there are only four. A zero-label \(\ell\) cannot supply a live nonzero clock, so all cases are included.

Now suppose all actual size-three defects lie in \(E\). Every quadratically honest row is then through-size-three truthful. Full original V5 rank rules out literal duplicate rows. Raw 2 must have nonzero clock \(a\); raw 3 must be the second rough prototype with clock \(x\ne a\) (where \(x=0\) is allowed). Indeed if its clock is a nonzero honest one, its chain-three read is impossible; if it is rough at \(a\), the common quadratic value \(-a^2\) forces \(A_{32}=0\) and duplication of raw 2; an honest zero is a duplicate of origin. Set \(h=U_2(3)\), \(\delta=h-x^2\ne0\).

For raw 4, a rough copy at either prototype label has the **same** size-two and both size-three states as that prototype (all these defects lie in \(E\)). Equality of its clock and its actual reads on \(C,C^2,U_2\) makes it a literal duplicate: the two columns at \(a,x\) are separated by \(C,C^2\) if \(x\ne0\), and by \(C,U_2\) if \(x=0\), since then \(h=\delta\ne0\). The same argument excludes a faithful zero at row 4. Thus raw 4 is honest through three at a nonzero clock \(y\), and \(h\ne0\) by its chain-three state. Its actual two- and three-state equations imply
\[
 A_{42}=A_{43}\delta/a^2,\quad
 A_{43}\lambda=y^2/2,\quad A_{43}h=y^3/3,\qquad
 \lambda=x+\delta/a .
\]
In particular \(h/\lambda=2y/3\). The three columns \(a,x,y\), read by \(C,C^2,U_2\), have determinant
\[
 \det\begin{pmatrix}a&x&y\\a^2&x^2&y^2\\0&h&y^2\end{pmatrix}
 =-a^2yh/2\ne0 .
\]
This excludes a rough prototype repeat or faithful zero at raw 5 by the same literal comparison, so raw 5 is honest through size three at a nonzero clock \(z\).

On the honest coordinates the remaining defect rank beyond \(E\) is at most one. The true size-four difference \(A(C\delta_2)\) at rows 4 and 5 is \(\delta(x-a)A_{i3}\), nonzero at 4. Thus the size-four chain defect restricted to those two rows is proportional to \(A_{i3}\) with multiplier \(-y^4/A_{43}=-2y^2\lambda\). The actual raw-5 equations with \(H=\lambda A_{53}\), \(J=A_{54}\) are
\[
 H+yJ=z^2/2,\quad (2y/3)H+y^2J=z^3/3,\quad
 4y^3J-z^4+2y^2H=0 .
\]
The first two give the last residual \(-z^2(z-y)^2\), forcing \(z=y\). But then the raw-4 and raw-5 rows have the same clock and true through-three stage states, and the same three-column determinant forces literal duplication. This completes the two-label case, allowing equality of the later labels in the polynomial calculation instead of dividing by it.

## One label, rank two, dependent square

Fold any literal duplicate rows first. This preserves dense B5, all true outputs and the dimension of \(D\), since repeated coordinates agree on every original profile. At least six original rows must remain because augmented rank is \(5+r=7\). Continue with no literal duplicates and at most seven rows. Raw 2 is now nonzero, at clock \(a\), and \(\delta_2=-a^2\) on its entire rough subset by the dependent square. Let \(E=\mathbb R\delta_2\); it is \(C\)-invariant and its total rough output mass is zero.

If all size-three defects lie in \(E\), raw 3 is a literal duplicate: a nonzero honest clock cannot be faithful through three by strictness; a rough clock \(a\) with the same quadratic defect forces \(A_{32}=0\); an honest zero duplicates origin. Therefore a size-three defect leaves \(E\), and \(D\) is \(C\)-invariant with an additional direction localized at one label \(\ell\), as above. The three-live-label and truthful B4 facts force \(\ell\) to be nonzero and live.

If \(\ell\ne a\), raw 3 must be the quadratically honest row at \(\ell=x\): an honest zero or a rough repeat would be literal duplicates, and any other nonzero row would require an impossible first chain-three truth. At \(x\), the genuine chain and bush three-defects are proportional as their restricted block is one-dimensional, and their difference is \(3a^2 A_{\cdot,2}\) on these early rows (the only preceding rough source is raw 2). Evaluating at raw 3, \(A_{32}=x^2/(2a)\) and the chain defect is \(-x^3\). Thus if raw 4 has clock \(x\) with chain defect \(v\), \(A_{42}=-v/(2ax)\), while \(aA_{42}+xA_{43}=x^2/2\) and \(3x^2A_{43}-x^3=v\). These give \(A_{43}=0\), \(A_{42}=A_{32}\), so raw 4 duplicates raw 3. A rough \(a\) at raw 4 would duplicate raw 2 by comparing \(C,C^2\) on the two distinct nonzero clocks; an honest zero duplicates origin by the same test; any other nonzero raw 4 needs a through-four truthful state, impossible. Hence this label choice fails.

If \(\ell=a\), \(D\) is supported at that sole label. All other physical rows are through-four truthful. The live \(a\)-block must have at least three raw sites (otherwise its two independent defect directions kill all its weights). There must also be two distinct nonzero further truthful live labels. All such further physical stages have indices at least five, so there cannot be three distinct labels among them. With six original rows, two distinct candidates at 5 and 6 already contradict the B4 lemma. With seven original rows, the last row must be one of these two labels and its label must occur only once: two candidates at 5/6 fail, and if all of 5,6,7 are truthful with only two distinct outside labels then 5 and 6 must have the same label. The singleton last label is live by the required three scalar labels. There are at most four original scalar labels including origin. The old \(\eta=bA-b(1-C)\) annihilates true V5 and therefore all its clock polynomials through degree four. The singleton's pure cardinal forces \(\eta_7=0\), so its live clock is 1. The appended faithful endpoint adds no label, contrary to dense B5 needing five.

This closes the last rank-two branch. The remaining rank-three, one-label possibilities are not asserted impossible here.

## Replay

    python3 -B check.py
    sha256sum -c MANIFEST.sha256

The checker reproduces the separated local identities; the genuine clock-block, rank and chronology arguments are proved above. No Lean source or shared build is used.
