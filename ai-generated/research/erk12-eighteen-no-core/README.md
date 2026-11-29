# An eighteen-stage ERK12 equality tableau cannot have a living pure flag with no clock-invariant core

**Result.** For a strict eighteen-stage real explicit RK tableau of
rooted order at least twelve with **every output weight nonzero**, the
true pure space \(F_5\) has a nonzero subspace invariant under the physical
diagonal clock \(C\). In particular such a tableau with pairwise
distinct physical clocks is impossible. The distinct-clock exclusion
holds over **every characteristic-zero field**. The real ordering in the
more general no-core result is used only at the exceptional degree
profile below, via the displayed positive quartic. No numerical
stage bound is being claimed for tableaux with repeated signed score
fibres or zero output weights.

Write \(c=A1\), \(C=\operatorname{diag}(c)\), \(B=\operatorname{diag}(b)\),
and grade = tree size minus one. We use the actual numerical spaces
\(E_j\) and pure spaces \(F_j\) of the
[paid order-twelve proof](../../lower-bounds/paid-beta/05-PAID-ORDER-TWELVE.md).
A pure vector of grade \(i\) is annihilated by \(b C^k\)
for \(i+k\le11\); a pair product of total grade at most eleven
has its correct ordinary integral. Polynomial models separate through
grade six by the fixed anchored Gram.

## Exact real or characteristic-zero flags

Since \(F_5\) is orthogonal to \(E_6\) under the nondegenerate
pairing with \(B\), and \(E_6=P_6(c)\oplus F_6\) by anchored
separation,
\[
       f_5+f_6+7\le18 .
\]
The [universal pure surplus](../../lower-bounds/paid-beta/01-PAID-GRADE-FIVE-SURPLUS.md)
gives \(f_5\ge5\), and strict pure growth gives \(f_6\ge f_5+1\).
Consequently \(f_5=5,f_6=6\), and the **full** annihilator
\(\operatorname{Ann}(E_6)\) is \(BF_5\) under the usual row/column
identification. This uses no equality claim on the backward
\(L_5\) flag. The outgoing Hermite gain excludes clock
invariance of \(F_5\), so \(F_6=F_5+CF_5\).

Suppose its largest clock-invariant subspace is zero. The
[algebraic rank-one clock-extension lemma](../../lower-bounds/characteristic-zero/erk_field_independent_surgery_one_head_and_p12_baselines_20261123.md#2-rank-one-diagonal-escape-without-euclidean-projection)
then gives a genuine pure head \(w\) with
\[
                 F_5=wP_4(c),\qquad F_6=wP_5(c).
\]
In particular \(w\) is nonzero on at least six distinct physical
clock labels. The annihilator \(BwP_4(c)\) has **no nonzero
clock eigenrow**: a polynomial of degree at most four cannot
annihilate all but one of at least six supported labels, and
\(B\) is invertible on all physical rows. On one numerical
fibre \(E_6\) reads are spanned by \(1,w\). Consequently a fibre
has at most two physical rows, and two rows in it must have
different \(w\) (otherwise their difference is an eigenrow in
the annihilator). These are constraints on every physical
row in the actual tableau.

Set \(d=Ac-c^2/2\), a nonzero pure grade-two vector: physical
2 has nonzero clock, since a zero clock would duplicate the
physical origin and violate the eighteen-stage floor.
Successively comparing \(d,Cd,C^2d,C^3d\) in \(F_5\) gives
\(d=wP(c)\) with \(\deg P\le1\). Precisely, starting at the
degree-four representative for \(d\), each comparison is with
one shift and has degree at most **five**, hence is an
identity on at least six \(w\)-active labels; repeat to strip
all three highest coefficients. At least five different
labels therefore have nonzero \(d\).
A possibly exceptional label \(\theta\) is the unique root
of \(P\) when \(P\) is nonconstant; off it every
\(w\)-active stage is truly \(d\)-active.

## The quadratic model on the dirty support

There is a nonzero polynomial \(G\) of degree at most two with
\[
                d_i=G(c_i)\quad\text{whenever }d_i\ne0.
\]
If \(f_4=3\), the three independent \(d,Cd,C^2d\) span it.
Thus \(d^2\in F_4\) gives \(G\) immediately.
Otherwise \(f_4=4\). This implies the actual \(F_4=wP_3(c)\):
use \(CF_4\subset F_5\) and the same degree-five
comparison, then compare dimensions. Also there must be at least
**seven** distinct \(w\) labels in this case. At exactly six,
\(F_6=wP_5\) would contain all its own clock masks and be invariant;
the outgoing Hermite gain would give \(f_7\ge9\). But
\(\dim E_7\le18-f_4=14\) by paid nondegenerate duality.
The intersection \(F_7\cap P_6(c)\) has dimension at most one
(first anchor and the five moment tests through degree four,
with rational anchored Gram), so \(E_7\) would have dimension at
least \(9+7-1=15\). The polynomial evaluation \(P_6(c)\) is
independent by the already paid grade-six separation.

Since \(f_4=4\), write \(d^2=wS_3(c)\), \(d^3=wU_5(c)\).
At all \(w\)-active labels, including the possible zero of
\(P\), one has \(P U_5=S_3^2\). It is a polynomial identity:
the degree is at most six and there are at least seven labels.
If \(P\) is affine nonconstant, it divides \(S_3\), so
\(G=S_3/P\) is a polynomial of degree at most two.
If \(P\) is constant, the same identity gives
\(2\deg S_3\le5\) and again \(\deg G\le2\).
This handles every genuine \(f_4\).

## The sole possible exceptional clock

On every \(w\)-active row off \(\theta\) the model
\(G(c)-d\) is zero. The true numerical vector
\(dw-wG(c)\) is pure of grade at most seven and is supported
only on the \(w\)-active part of the possible fibre
\(\theta\). If this consists of one physical row, its
nonzero individual weight forces \(G(\theta)=0\).
In particular this holds when all physical clocks are
distinct, over characteristic zero.

If \(f_4=4\) one can make the same conclusion even with a
repeat. Now \(w\in F_4\), so
\(dw^2-w^2G(c)\) is genuinely paid through grade ten.
If \(G(\theta)\ne0\), the two ordinary tests give the
pooled first and square reads of \(w\) equal to zero at this
fibre. There are at most two active physical members and,
if two, their nonzero \(w\) are different. The two-by-two
matrix at those different values is invertible, contrary to
both individual weights being nonzero. Thus for \(f_4=4\)
the model \(G(c)-d\) is zero on **all** \(w\)-actives.

There has to be an actual \(w\)-dormant nonzero numerical
clock. Otherwise the paid identity from \(b(G(c)-d)P(c)\)
places the \(G\)-weighted rule through degree nine only
at zero and the possible exceptional \(\theta\). Testing
\(X(X-\theta)X^j\), \(0\le j\le3\), forces
\((X-\theta)G\) to be zero by the fixed four-by-four
\(X\)-weighted Gram. If there is no exceptional label use
\(X^{j+1}\), \(0\le j\le2\). In both instances this
contradicts \(G\ne0\); all moment degrees used are within
the ordinary rooted order-twelve budget.
Let \(u\ne0\) be the first such stage in actual chronology.
Every earlier \(w\)-dormant has numerical clock zero, and
at \(u\) every true pure through degree six vanishes.

If no nonzero discrepancy at \(\theta\) precedes \(u\),
use the true input \(C^k(G(c)-d)\) for \(k=1,2,3\).
It vanishes at all strict predecessors and costs at most
five. Its actual advance is exact at \(u\) through grade
six. Therefore
\[
                       \int_0^u X^kG(X)\,dX=0\quad(k=1,2,3).
\]
The three-by-three anchored Gram (rescale by the nonzero \(u\))
forces \(G=0\), a contradiction. No ordering is used here.
This finishes the distinct-clock result and the full \(f_4=4\)
case.

## The remaining real clock pole: two actual causal ends

It remains only \(f_4=3\), with a nonzero exceptional
\(\theta\) preceding \(u\) and \(G(\theta)\ne0\).
At its **earliest physical occurrence with nonzero discrepancy**,
the true degree-three input \(C(G(c)-d)\) is zero at all
predecessors: there is no earlier nonzero \(w\)-dormant,
and all other \(w\)-active clocks match. The receiving row
has \(d=0\) and hence is exact through grade four since
\(F_4=dP_2(c)\). Its advance forces
\(\int_0^\theta XG(X)\,dX=0\).
At \(u\) use the grade-four and grade-five inputs with
models \(X^k(X-\theta)G\), \(k=1,2\), and pure corrections
\(C^k(C-\theta)d\). They vanish at every predecessor,
including all physical \(\theta\) peers, and give
\(\int_0^u X^k(X-\theta)G(X)\,dX=0\) for both \(k\).

With \(a=\theta/u\), nonzero, rescale the three
unknown coefficients by substituting \(X=u x\).
The three moment rows on monomials \(x^j\), \(j=0,1,2\),
are
\[
 \left(\frac{a^{j+2}}{j+2}\right),\qquad
 \left(\frac1{j+3}-\frac{a}{j+2}\right),\qquad
 \left(\frac1{j+4}-\frac{a}{j+3}\right).
\]
Their determinant is \(a^2Q(a)/43200\), where
\[
                 Q=150a^4-420a^3+435a^2-200a+36 .
\]
It is nonzero over every ordered field. With \(Z=10a-7\),
\[
                1800 Q=27(Z^2-5)^2+2(9Z-13)^2+976>0 .
\]
Thus \(G=0\) again. This is the only use of ordering in
the no-core theorem; it places neither sign restrictions
on the physical weights nor range restrictions on the clocks.

If the physical clocks are pairwise distinct, every
nonzero clock-invariant pure subspace would contain a
coordinate axis by diagonal interpolation; no such axis
is pure since every \(b_i\ne0\). This shows precisely how
the algebraic part yields the distinct-clock corollary
without the positive quartic. Run `python3 replay.py` for
the two exact integer coefficient identities. The separate
portable Lean check proves the coefficient tables, not
the full graded tableau argument.
