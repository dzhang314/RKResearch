# The literal one-axis \(f_6=6\) core at two ERK12 zero weights

**Scope.** Consider a real strict eighteen-stage ordinary order-twelve
tableau with exactly two zero weights and \(f_6=6\). Suppose the maximal
clock-invariant core \(U\subset F_5\) is the line of one actual internal
ghost axis. This \(r=4\) chart is impossible in either of these cases:

* the head is zero at the other ghost (in particular when that ghost
  is the literal origin);
* the true backward rank \(\dim L_5\) is five, regardless of the other
  ghost's head read.

Mixed one-dimensional cores, larger cores, and a nonzero extra
ghost head with minimal backward rank are not excluded here.
This is a guarded transfer of the existing complete
[sole-internal literal-core proof](../erk12-eighteen-sole-ghost-r4-complete/README.md);
the unrestricted real lower bound stays eighteen.

## 1. Actual core and head; no weighted inversion at the extra ghost

Write \(U=\mathbb R e_j\), \(j\) internal and of zero weight,
and \(g\) for the other ghost. Use the
[global rank split](../erk12-eighteen-two-ghost-f6six-ingress/README.md):
\(\dim E_6=13,\ \dim E_5=11,\ W=\operatorname{Ann}(E_6)\)
has dimension five and is never clock invariant.
The true one-escape decomposition is
\[
                  F_5=U+wP_3(c),\qquad F_6=U+wP_4(c),
\]
with \(w_j=0\), \(w_1=0\). Let \(N_L\) count the distinct
actual labels with \(w\ne0\) on a nonzero-weight row.

In the ghost-free head case \(N_L\ge5\) by independence
of the five head powers in \(F_6\). If \(\dim L_5=5\),
the global split rules out invariant \(F_6\), so the
full effective head has at least six labels, at most
one of which can occur only at the other ghost.
Again \(N_L\ge5\). Set \(\lambda=Bw\).
The existing head moments are genuine
\(b C^k w=0\) through nine and
\(b C^k w^2=0\) through seven, using the actual
\(wP_3\) family. If \(N_L\le8\), all local first and
square pools vanish; every nonzero living piece of
\(\lambda\) at a head clock then annihilates the
full \(E_6\) (its scalar, head and \(e_j\) tests).
These physically disjoint rows would give at least
five independent invariant rows in rank-five \(W\).
This contradicts its established noninvariance.
Thus \(N_L\ge9\) in both covered cases, regardless of
collisions with an unweighted coordinate.

As in the [first literal-core reduction](../erk12-eighteen-sole-internal-ghost-r4/README.md#1-the-actual-ghost-correction-excludes-a-quadratic-head),
the genuine \(d,Cd,C^2d,C^3d\in F_5\), where
\(d=Ac-c^2/2\), give \(d\in U+\mathbb R w\).
If its head coefficient were nonzero, the actual
\(d^2,Cd^2\) in \(F_5\) give a nonzero scalar fit
\(P\) of degree at most two at **every** actual
\(d\)-active row off \(j\).
This is a numerical identity from the full one-head
bank (and coefficient comparison on \(N_L\) marks),
not a fit only at nonzero weights. Clear \(j\) by
the genuine \(e_j\) in each of
\(X^k(P(c)-d)\), \(k=1,2,3\).
The first such input has nonzero model and hence
nonzero numerical vector. Its first nonzero read
is at a nonzero clock, off \(j\) and off the head.
The receiver may be the extra unweighted row if
its head read is zero; every \(F_6\) pure still
vanishes there. The three anchored primitives
are paid through grade six and would all vanish
at that clock by strictness. The nonsingular fixed
three-by-three Gram after scaling the nonzero clock
contradicts \(P\ne0\). Thus \(d\in U\), and the
true \(d_2\ne0\) forces \(j=2\).

The actual cubic \(v=Ae_2\) has \(v_3\ne0\) from
\(A_{32}c_2=c_3^2/2\); a zero \(c_3\) would duplicate
the physical origin. The head and square identities
are numerical on the entire tableau:
\[
               v=wR(c),\quad v^2=wK_4(c),\quad
               0\ne R\in P_1,\quad K_4\in P_4 .
\]
At physical 2 both left reads are zero, eliminating
the \(U\) coefficient. In particular if \(g\) is
ghost-free for the head, it is ghost-free for \(v\)
as well. Nothing is inferred about its taps.

## 2. Full true backward rank, even with an extra ghost head

If \(bA=bY\) and \(\dim L_5=5\), then \(L_5=W\)
and \(e_{18}\in E_6\) by the true zero terminal reads.
The terminal shortcut of the sole-internal proof uses
only this actual marker, \(c_{18}=1\), and \(b_{18}\ne0\).
Its paired product makes \(F_5,F_6\) terminal-zero,
and its anchored model is \(XD\). The moment argument
raising \(N_L\) to at least eleven uses only scored
head marks and \(\lambda=Bw\); the terminal identity
\(XD=wq\) is genuine at every other head, including
an unweighted one. The true square \(wR^2=K_4\)
is likewise numerical at every head. Its factor split
therefore supplies an exact fit on the extra ghost
if it has a head read; there is no division at a
possible effective root not justified by those two
actual relations. If the extra ghost has zero head,
it is a possible first dormant receiver and its
\(F_6\) values are all zero. The fixed omitted-factor
test uses only the first numerical mismatch, not its
weight. Thus the complete terminal shortcut applies.

If \(\ell_1=bA-bY\ne0\), the inherited exact
\(L_j\) ranks are \(j\) up to five, and the true
\(C\)-generated comparison rooms at grades seven,
eight and nine have ranks \(14,15,16\) as in
[the first-residual part of the complete proof](../erk12-eighteen-sole-ghost-r4-complete/README.md#nonzero-first-backward-residual).
The outgoing backward Hermite proof supplying these
ranks is numerical and does not require a weight
on a particular nonterminal stage.
The scalar leakage calculation there using the genuine
four products \(v w C^k\), \(0\le k\le3\), has its
hypotheses unchanged. Comparisons of coefficients are
already forced by \(N_L\ge9\) distinct living marks,
but the resulting equality \(v w=wQ_0(c)\) is
numerical on **all** rows. Thus its cubic fit
\(v=Q_0(c)\) holds at an effective extra ghost as well.
The actual first clock relation \(F=wQ\) off the
core gives the same polynomial factor split; at
a pole where the fit is switched to \(w\), its
numerical equality \(F=wQ\) pays the fit on every
head. The two genuine first-mismatch primitive
tests clear only the literal \(e_2\); an extra
unweighted mismatch off head has zero \(F_6\)
just as a weighted one. Consequently the previously
checked exact two-primitive Jacobi-pencil exit applies.

These two branches exhaust \(\dim L_5=5\), without using
a nonzero weight at the other ghost or any global distinctness.

## 3. Minimal true backward rank when the extra head is zero

Suppose \(w_g=0\). The original
[distinct-orbit and equal-orbit parts](../erk12-eighteen-sole-ghost-r4-complete/README.md#2-minimal-backward-rank-with-distinct-visible-and-backward-orbits)
of the sole-internal proof, for \(\ell_1=0,\ \dim L_5=4\),
transport with the following exact interpretation.

* Keep the seventeen **numerical** coordinates other than
  the literal \(e_2\). Their restriction of \(E_6\) is
  \(P_6(c)+wP_4(c)\) of rank twelve: a vector in \(E_6\)
  supported only at the deleted slot lies in the actual
  line of \(e_2\). The remaining zero-weight row \(g\) is
  kept in this restriction, not projected out as a
  second numerical coordinate. Its head and cubic reads
  are both zero. Every actual head weight is nonzero.
* Head moment counts, within-fibre tests, and the
  identification of intersection coefficient pairs
  use only the actual nonzero head reads of \(Bw\),
  or the true full annihilator and backward rows.
  They therefore give exactly the same distinct-orbit
  comparisons. If a cubic first-mask fit has a true
  mismatch at unweighted \(g\), it is off head and
  \(F_6\) vanishes there. All paid strict first
  primitives and masks still hold at that row.
* In the equal-orbit branch, the endpoint witnesses
  \(e_1,e_{18}\) and their linear combination are
  **numerical** vectors. Their actual scalar endpoints
  use their literal coordinates. The proof uses a
  living terminal weight, but not a nonzero \(b_1\);
  the scalar moments of any pair involving \(e_1\)
  are simply whatever its actual weighted read gives.
  In particular an unweighted origin is not dropped
  from the head-restriction comparison.
* The rank proof of at least four nonzero model
  mismatches in the retained block is on these
  seventeen numerical coordinates. The upper count
  of at most five dormant rows and the exact first
  and second physical mismatches use the same block.
  A mismatch at \(g\) may have scalar weight zero.
  The paid density rule remains exact with that genuine
  zero coefficient, and the hull still annihilates all
  mismatch reads. The two first and one next marked
  primitive are purely numerical at their respective
  receivers; they never use a nonzero receiver weight.
  Thus the degree-two and degree-three checks of the
  source remain applicable with exactly their stated
  scalar hypotheses.

This accounts for every use of a living head, the one
deleted numerical pure axis, and the physical origin
in the minimal-rank source. It covers both backward
orbits without substituting an order statement for
a weighted transpose on zero weights. In particular
when one of the two ghosts is the origin, a literal
one-direction core has this condition automatically
because every true pure is zero there.

No new scalar arithmetic is invoked beyond the exact
checks in the linked proofs. This is a written
transfer, not a new native Lean tableau theorem.
