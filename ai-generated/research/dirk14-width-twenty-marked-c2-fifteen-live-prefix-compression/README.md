# Causal deletion and the first actual ghost prefix in the marked fifteen-label DIRK14 chart

**Scope.** In the [marked \(C(2)\) fifteen-label width-20 DIRK14 candidate](../dirk14-width-twenty-marked-c2-fifteen-live-mesh/README.md), all fifteen dirty clocks are distinct, \(K\) consists of four literal joint-zero axes, \(F_4\subset F_5\subset K\), \(f_4=2\), and \(f_5=3\) or 4. We give a general causal deletion criterion, and show that at least three actual ghost rows precede the first proper dirty clock. This does not show that some remaining ghost satisfies the deletion criterion.

## 1. A pure axis can be deleted if its previous grade profile is already available

For any original ordinary lower triangular order-\(p\) tableau, write \(E_j,F_j\) for the genuine ordinary/pure spaces, grade one below rooted-tree order. Suppose \(b_i=0\) and the literal axis \(\mathbf e_i\in F_h\), with \(1\le h\le p-1\). If the evaluation at stage \(i\) on all of \(E_{h-1}\) is a linear combination \(\lambda^{\mathsf T}\) of **strictly earlier physical evaluations**, that stage can be removed without losing any order. Take
\[
                   P=I+\mathbf e_i(\lambda-\mathbf e_i)^{\mathsf T},
                           \qquad \widetilde A=A P .
\]
This is lower triangular because \(\lambda\) has only earlier support. Also \(P\mathbf 1=\mathbf1\) since the evaluation relation holds on the constant vector, and the new column \(i\) is exactly zero. The change acts only on inputs of grade at least \(h\); all genuine rooted vectors through grade \(h\) therefore agree literally. At each higher grade \(j\), the difference is a genuine member of the original \(F_j\): for a unary extension use \(AF_{j-1}\subset F_j\) and \(\operatorname{im}(P-I)\subset\mathbb R\mathbf e_i\subset F_h\), with \(A F_h\subset F_{h+1}\subset F_j\). For products use the genuine filtered product \(F_k E_\ell\subset F_{k+\ell}\), including the product of two pure errors. Thus the ordinary weights still annihilate each difference through grade \(p-1\). Literal deletion is now allowed because the new column is zero and \(b_i=0\).

In particular this applies to the later member of a pair with equal actual profiles through grade \(h-1\), provided its coordinate axis is genuinely pure at grade \(h\). It is a different operation from the [causal same-clock shear](../dirk14-degree-six-causal-same-clock-shear/README.md), and requires a true causal evaluation relation, not a numerical clock equality. In the fifteen-label chart every ghost must introduce a new evaluation row on \(E_5\) relative to its actual earlier prefix, since \(K\subset F_6\). If \(F_5=K\), every ghost must already introduce such a row on \(E_4\). All ranks here are of restrictions of the original stage input spaces.

## 2. No repeated raw zero or first proper clock in the initial two-clock prefix

Before the second distinct nonzero clock, all physical clocks belong to \(\{0,u\}\) with the first proper clock \(u\ne0\). For each row in this prefix, \(C(2)\) gives \(A c=c^{\odot2}/2\). Thus its total coefficient to the prefix \(u\)-rows through itself is zero for a \(0\)-row and \(u/2\) for a \(u\)-row. The row sum \(A\mathbf1=c\) then fixes its total coefficient to the \(0\)-rows as zero or \(u/2\), respectively. Therefore \(A\) maps the clock-constant vectors on this prefix to clock-constant vectors there; products obviously do too. Induction from the constant profile gives equality of **every** genuine rooted stage value at any two rows at a repeated clock in that prefix.

Such a later duplicate stage can be removed literally: redirect its column to the earlier equal-profile stage, transfer its weight to that earlier stage, and delete its row and column. The resulting matrix is lower triangular, and induction on rooted stage vectors gives identical values at every retained row, using the actual preceding equality at that clock. This does not depend on a pure-axis claim or require the stage weight to be zero. The [original nineteen-stage impossibility](../dirk14-width-nineteen-original-complete-audit/README.md) rules out that duplicate in a candidate. Thus the first actual row is the only zero clock in the prefix, and the first and second physical proper clocks are distinct.

## 3. At least three ghosts before the first proper dirty row

The first nonzero dirty row \(a\) has exact scalar primitization for polynomials through degree four since \(F_5\subset K\). Before that row there must be at least two distinct nonzero ghost clocks other than \(a\). Otherwise let \(P\) be the monic hull of the at most one such prior label and use \(p=x(x-a)P^2\), degree at most four. It vanishes at every input clock through that row, so its actual \(A\)-value is zero, but its primitive at \(a\) is nonzero by the constant strict sign of \(x(x-a)P(x)^2\) on the oriented interval. This contradicts the true grade-five clean primitive. Thus the first two actual proper clocks occur on actual ghosts, at distinct values \(u,v\) by §2.

Let \(h=A\mathbf c^{\odot2}-\mathbf c^{\odot3}/3\in F_3\). At the first such proper ghost \(u\), only the actual origin precedes, so its diagonal is \(u/2\) by \(C(2)\) and \(h_u=u^3/6\ne0\). If \(h_v\ne0\) then \(h,Ch\in F_4\) have independent evaluations at \(u,v\). If \(h_v=0\), write \(x\) for the row-\(v\) tap to the first proper stage and \(y\) for its diagonal. The only earlier nonzero clock is \(u\), so
\[
                u x+v y=v^2/2,\qquad
                   h_v=u(u-v)x+v^3/6 .
\]
It follows \(x\ne0\) and \((Ah)_v=xh_u\ne0\) (the origin has \(h=0\)), so \(h,Ah\in F_4\) instead have independent evaluations at the same two physical rows. This uses the original chronological inputs, not arbitrary clock sorting or same-clock pooling.

If exactly those two ghost rows preceded the first proper dirty row, its row restriction to those two columns would annihilate their rank-two \(F_4\) evaluations: \(AF_4\subset F_5\subset K\), and the actual dirty row is outside \(K\). Thus both ghost taps would vanish. Its only available input clocks would then be the physical origin and its own clock \(a\), contradicting its exact primitive for \(x(x-a)\). Therefore at least three physical ghost rows precede the first proper dirty row. The third need not have a distinct nonzero clock; that stronger claim has not been justified. In particular, when \(F_5=K\), the independently paid condition that all four ghosts precede the second proper dirty debut leaves only the patterns three-ghosts, first proper dirty, one-ghost, second proper dirty, or four-ghosts, first and second proper dirty, following the literal initial origin.

A compressible pair or dependent later ghost is excluded if found by §1 or §2, but **no such pair has been forced beyond the ruled-out initial repeats**. The actual surviving prefix and fifteen-label feasibility are still open.

## Replay

Both exact modes verify the two-clock transition formulas, the first two proper cubic evaluations, and their rank-two determinant cases. The graded deletion and actual chronological proof are mathematical, not a new native Lean theorem.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh        | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
