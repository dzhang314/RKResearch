# A six-dimensional quintic pure room forces fixed Lobatto scores

**Result.** A strict real eighteen-stage ordinary order-twelve ERK
tableau with \(f_5=6\) has either five, six, or eleven zero output
weights. In particular this pure-rank branch is impossible with
exactly **three** zero weights (also with exactly four).
Every living row has a clock on the fixed seven-node Lobatto grid,
whose pooled scalar weights are the ordinary Lobatto weights.
With nonzero living pure reads the one-escape head has length two,
there are five or six zero weights, and the first backward defect
sees at least one raw ghost. Otherwise all living pure reads
through grade six vanish and there are exactly seven living
singleton clocks. This is a structural exclusion, not an assertion
that any of the three remaining ghost counts is attained.

Use grade equal to rooted size minus one, \(C=\operatorname{diag}(c)\),
\(Y=I-C,\ B=\operatorname{diag}(b)\), \(G=\ker B\), and the actual
genuine numerical and pure banks \(E_j,F_j\). All subspaces below
are actual spaces; \(P_j\) denotes scalar polynomials through degree
\(j\). The [six-pure surplus and head reduction](../erk12-eighteen-six-pure-surplus/README.md)
gives \(f_6=7,\ E_6=P_6(c)\oplus F_6,\ \dim E_6=14\), and
\[
 \begin{gathered}
 bA=bY,\quad h=2bYA-bY^2,\quad
 W=\operatorname{Ann}(E_6)=L_5=hP_3(c),\quad \dim W=4,\\
 F_5=U+wP_{r-1}(c),\quad F_6=F_5+CF_5=U+wP_r(c),\\
                  r\in\{2,3\},\qquad \dim U=6-r ,
 \end{gathered}
\]
where \(U\) is the maximal \(C\)-invariant core in \(F_5\).
These premises use no assumption about zero-weight locations.
The [lagged backward exit](../erk12-eighteen-invariant-backward-lagged-exit/README.md)
gives \(W\) noninvariant at \(f_6=7\). In particular \(h\)
has at least five distinct active numerical labels, counting
possible ghost reads. No nonzero row of \(W\) is supported
at just one numerical clock.

The width floor makes the last physical weight nonzero.
Thus \(c_{18}=1,\ h_{18}=0\), so \(e_{18}\in E_6\).
Its product with \(F_5\) is paid and forces \(F_5\)
terminal-zero; hence also \(F_6\) is terminal-zero. The
literal terminal model is \(F_T=XD\) with
\[
 D=132X^5-330X^4+300X^3-120X^2+20X-1 .
\]
This is the ordinary grade-six model, not an independently
normalized row: its scalar value at one is one because
\(F_6\) is terminal-zero, and its five paid \(Y P_4\) tests
give the fixed \(X(1-X)\) Jacobi factor. Write its actual
relation
\[
                 XD(c)=e_{18}+u_0+wQ(c),\qquad
                         u_0\in U,\quad Q\in P_r .            \tag{1}
\]

## 1. Purely ghost core and exact chronological ingress

By paid products \(BF_5\subset W\), and \(BU\) is
\(C\)-invariant since \(U\) is. A nonzero vector in
\(BU\) would have a nonzero localized spectral component
in \(W\), impossible. Thus \(U\subset G\).
Every vector of \(U\) also has zero literal origin read,
regardless of whether that output coefficient is zero.

In this chart \(Q\ne0\) is impossible by the released
fixed terminal forward comparison, at
[head length two](../erk12-eighteen-two-ghost-f6six-aligned-r2-forward-quotient/README.md#2-nonzero-q-the-fixed-central-rule-with-an-arbitrary-core)
and
[head length three](../erk12-eighteen-two-ghost-f6six-aligned-r3-full-complete/README.md#2-the-fixed-central-proof-also-works-for-three-common-roots).
The exact transplantation guards are these:

* The physical terminal is the true literal \(e_{18}\), and
  its \(A\)-advance is zero. All true grade-six pure perturbations
  are terminal-zero. This pays the common-root transversality
  at \(\gamma\) and, if there is no second effective reveal,
  at literal terminal; there is no new late spill.
* Use actual grade-five input \(f(c)+wv(c)+u\) with
  \(f(0)=0,\deg f\le5,\ v\in P_{r-1},\ u\in U\).
  Its strict grade-six primitive has model \(Jf\) and a
  head coefficient through degree \(r\). The genuine
  \(C\)-invariant \(U\) lets one choose local core corrections
  independently at each numerical clock. This uses the
  comparison's general local quotient detector. It does not
  replace \(U\) by all individual ghost axes or impose clock
  distinctness. Foreign poles and zero-clock peers use the
  same local tests; simultaneous correction of earlier
  physical rows is exactly the invariant-core condition.
* The anchored part of the actual \(E_6\) has rank 13.
  Restricting it to nonterminal rows has the single
  kernel line \(e_{18}\), and then quotienting by the actual
  core costs \(6-r\) dimensions. Therefore the detectors
  give at least \(13-1-(6-r)=6+r\) effective nonorigin
  reveals, the exact lower bounds eight and nine for the
  two fixed comparisons. Indeed each newly measured
  physical row can add at most one local condition, and
  when all conditions hold the nonterminal prefix is
  clearable by \(U\). No assumption about the ranks of
  unmeasured physical prefixes is made.

Thus the existing degree-six cuts and their checked
fixed integrals apply for both possible \(r\).
The small differences in original global numerical ranks
are accounted for by the preceding quotient calculation.
Only the nonzero-\(Q\) parts of the cited comparisons are used.

## 2. Zero numerator forces exactly seven ordinary scores

With \(Q=0\), (1) and \(U\subset G\) force all living
nonterminal clocks to lie in the six roots \(0,Z(D)\).
There is no other living peer at clock one. If the ordinary
scalar quadrature had at most six scored labels, including
the actual scored 1, the polynomial
\[
            (1-X)\prod_{\xi\ne1,\ {\rm scored}}(X-\xi)^2
\]
would have degree at most eleven, nonzero positive integral,
and zero quadrature value. Hence all seven fixed labels
score. Their distinctness and ordinary Vandermonde moments
give exactly the ordinary Lobatto masses. Their positivity
is not needed for the signed individual head-pool tests below.

If the physical origin is a ghost, then \(h_1\ne0\).
Otherwise \(W\) would vanish there, so the actual literal
\(e_1\) would belong to \(E_6\). Its scalar model is the
shifted Legendre \(L_6\), since its six ordinary moments
are zero and the actual origin read is one. At terminal
the genuine relation \(e_1=L_6(c)+F_6\) would give
\(0=L_6(1)=1\), since the full \(F_6\) is terminal-zero.
Thus an actual scored clock zero can be a later row;
neither its presence nor the release count silently
assumes the physical origin living.

## 3. True head tests, independently of raw ghost clocks

Put \(\lambda=Bw\) and let \(N\) count the distinct
living labels where \(w\) is nonzero on at least one
physical row. Here \(N\le6\) since \(w\) vanishes at
the literal terminal. If \(\lambda=0\) then \(BF_6=0\)
from the displayed flag and \(BU=0\). On two living
rows at the same clock every actual \(E_6\) read
would agree, giving their localized numerical contrast
in \(W\). This is forbidden, so each of the seven fixed
scores is one living singleton. There are exactly
eleven zero weights.

If \(r=3\), the true \(w,Cw,C^2w\in F_5\) pay
\(bwP_8\) and \(bw^2P_5\) (split the square marks
as two head marks, two on the other factor, and one
exterior mark). Since \(N\le6\), both pools at each
actual living head label are zero. A corresponding
localized row \(\lambda\) then annihilates every actual
\(E_6\) column: it kills \(P_6(c)\) by the first local
pool, the entire ghost core, and \(wP_3(c)\) by the
square pool. Nonzero \(\lambda\) would therefore give
a nonzero localized row in \(W\), contradiction.
Thus when \(r=3\) only the just described entirely
living-honest, eleven-zero case can remain.

Suppose \(r=2\) and \(\lambda\ne0\). The true
\(w,Cw\in F_5\) give first moments through degree
seven and square moments through degree three.
If \(N\le4\), both pools would again vanish on
each label and a localized row would kill
\(E_6=P_6+U+wP_2\), contradiction. Therefore
\(5\le N\le6\). Each head label needs at least
two living rows, since its first pool vanishes.
Together with the seven scored labels this gives
at least twelve living rows, or at most six zeros.

Finally in this case \(h\) cannot vanish at all ghosts.
If it did, it would be supported on the living grid,
still zero at clock one (whose only living row is
physical terminal). Thus it would have at most six
active labels. The paid \(hC^j1=0,\ j\le9\), and the
genuine \(hC^i\) paired against \(wC^j\) with
\(i\le3, j\le2\), respectively kill every first pool
of \(h\) and every pool of \(h_iw_i\) separately.
Each localized \(h\) row would annihilate all true
\(E_6\), impossible. Hence the rank-four ghost core
\(U\) lies in the kernel of a nonzero linear \(h\)-read
on the actual ghost space \(G\), so \(\dim G\ge5\).
Together the bounds give exactly five or six zeros
as the only possibilities in this visible length-two
case.

Thus \(f_5=6\) is wholly excluded at both three and
four zero weights. This proof never divided by an
output weight or identified ghost peers at coincident
clocks. The real step is the positive scalar hull
excluding at most six scores; it also holds over
ordered fields. The forward integral gates are the
same fixed characteristic-zero checks as before.

The portable module LobattoBudget.lean checks the
protected rank and support counts. No new finite
arithmetic replay is needed: the two fixed-model
comparisons retain their published split-root checks.
The full structural reduction is written, not asserted
as a new native tableau theorem.
