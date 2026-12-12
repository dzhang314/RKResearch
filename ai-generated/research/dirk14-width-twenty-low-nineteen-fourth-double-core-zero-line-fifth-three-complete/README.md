# The dimension-one reflected-zero core is impossible at fifth pure rank three

**Exact scoped theorem.** No real ordinary lower triangular twenty-stage
Runge–Kutta tableau has order fourteen and actual ranks
\[
 (e_6,e_7,e_8,e_9,e_{10},e_{11},e_{12})
               =(12,14,15,16,18,19,20),\qquad f_5=3,
\]
with maximal clock-invariant \(\dim U=3\) in \(M_4\) and a
one-dimensional reflected-zero component \(U_0\) of \(U\).
Grade is rooted size minus one; \(M_j=\operatorname{Ann}E_{13-j}\),
\(K=M_3\). There is no assumption about containment in \(K\),
literal terminal clock, support size, pivot weight, or placement
of retained peers. This dispatch does not cover \(f_5=4\),
\(\dim U_0\ne1\), another rank tuple, or unrestricted width twenty.

## 1. Contained line

If \(U_0\subset K\), use
[the contained dimension-one theorem, §3](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-contained-fifth-three-complete/README.md#3-dispatch-of-the-stated-dimension-one-contained-scope),
which has exactly the present original ranks and no peer timing
or terminal-clock premise. Explicitly its branches are the
[actual two-raw contained theorem](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-in-third-fifth-three-complete/README.md)
with either pivot weight, the
[weighted theorem](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-weighted-contained-fifth-three-complete/README.md)
for support at least three with nonzero pivot weight, the
[unweighted three-raw theorem](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-three-raw-unweighted-fifth-three-complete/README.md)
for exactly three supporting raws, and the same contained
dimension-one proof's new wider unweighted case for at least
four raws. All those supports are actual, and neither the
weighted nor unweighted dispatch assumes that a second head
is live or that retained support rows precede a fixed witness.

## 2. Tilted line

Suppose \(U_0\not\subset K\). The
[actual support census](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-line-tilted-support-census/README.md)
uses just this dimension and true \(f_5=3\) to give two,
three, or four physical supporting raws, without containment
or timing. Three raws are excluded for both pivot weights
by the
[three-raw unweighted theorem and weighted join](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-three-raw-tilted-fifth-three-complete/README.md).
Four are excluded by the
[actual four-raw third-space test](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-four-raw-tilted-fifth-three-complete/README.md),
which does not use the pivot weight or chronology.

For precisely two raws, the
[literal terminal-one two-sink merge, §2](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-tilted-early-or-terminal-trim/README.md#2-literal-terminal-one-is-impossible-by-a-two-sink-merge)
excludes original terminal clock one without a \(q\)-guard.
Otherwise use the true \(q\) spanning \(M_2=\operatorname{Ann}E_{11}\);
it is a nonzero line since original \(e_{11}=19\).
The first retained zero \(o\) and removed original pivot \(p\)
are the same two physical rows in all the proofs, with \(o<p\)
forward and \(p<o\) reflected. If \(q_p=0\), the **first**
guard of the
[alternate-clock guarded theorem](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-alternate-clock-guarded-complete/README.md)
applies under its literal rank and support quantifiers. It does
not need the second guard's later unweighted receiver or
a same-clock anchor: the actual first forward row of clock
zero is a valid earlier anchor. Its transported \(q\)-read at
the grade-eleven mismatch is zero by \(q_o+q_p=0\) and
\(q_p=0\), and it separately recovers the true rank-nineteen
marked endpoint. This use is on the nonterminal original
case left by the terminal-one merge, although that guard
does not require a nonterminal clock.
If \(q_p\ne0\), the
[third-adjoint literal deletion](../dirk14-width-twenty-low-nineteen-fourth-double-core-zero-pair-tilted-third-adjoint-actual-trim/README.md)
has precisely the present nonterminal, tilted, nonzero
\(q_p\) and two-raw hypotheses. Its actual width-nineteen
contradiction does not inherit a post-repair \(M_2\) or
\(E_{11}\) assumption.

These cases exhaust the stated dimension-one ingress.
All ingredients are the original scoped proofs and their
pinned arithmetic where used; the dispatch adds no computation.
