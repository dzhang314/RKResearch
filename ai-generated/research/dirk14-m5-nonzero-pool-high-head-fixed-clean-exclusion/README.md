# Real original DIRK14 M5 nonzero pools: exact eleven-head saturation and the terminal-only disjoint exclusion

**Scope.** Consider an original real ordinary order-14
DIRK width-19 tableau in the full-\(E_{11}\) true
\(M_5\) double gain, with \((k,z)=(2,2)\),
nonzero numerical \(q\)-pools and saturated
\(f_5=4\). Use the actual constant
\(bw\equiv\gamma q\pmod {U_r}\) of the
[support and residue reduction](../dirk14-m5-two-two-nonzero-pool-support-and-residues/README.md).
Assume \(\gamma\ne0\) and \(F_4\ne U_f\).
Then exactly eleven numerical \(Q\)-pools, eleven
\(V\)-pools and eleven true head labels are
forced. The terminal multiplier \(S\) is a fixed
cubic divisor of \(G\) up to scale, including the
literal origin root. All four complementary
\(G\)-knot ordinary pools vanish.

If in addition \(w\) is pointwise disjoint
from \(U_f\), **no such tableau exists**.
In particular the \(f_4=3\) case is excluded
in this high-\(\gamma\) branch, because
pointwise disjointness follows there.
The actual \(f_4=2\) escaping overlap remains
open in this packet. The invariant fourth
\(F_4=U_f\) with \(\gamma\ne0\), the
\(\gamma=0\) fork, all unsaturated \(f_5=3\)
cases, and the unrestricted stage interval
are outside the exclusion.

## 1. Exactly four independent scalar axes, without assuming disjointness

Use the same actual bands and numerical
\(D_\infty=\operatorname{Ann}U_r\) of dimension
17. From the high-head part of the support
reduction there is a genuine \(v=w+u\in F_4\),
\(u\in U_f\), and a terminal-zero actual square
\(v^2=wP(c)+u_8\in F_8\), with \(u_8\in U_f\),
\(\deg P\le4\), and exact \(G+SP=0\).
In particular \(S\) is cubic and squarefree,
\(P\) is the complementary quartic, and they
are coprime. All \(P\)-roots are fixed \(G\)
roots with \(S\ne0\) and actual \(w=0\);
the genuine identity \(B^w_r=\gamma Q_r\)
gives \(Q_r=0\) there.
The precise measured-pole and ordinary identities
are
\[
                  \mathcal C_V=P\,\mathcal C_Q,\qquad
              \mathcal C_B=\mathcal C_L+\gamma\,\mathcal C_Q/P .
\]
They imply \(n_V=n_Q\ge11\), since no
nonzero \(Q\)-pole can cancel when multiplied
by \(P\). The terminal literal axis remains
separate, and \(P(1)S(1)\ne0\).

For every clock \(r\), the actual pooled value
of \(b w^2\) is
\[
                         (bw^2)_r=P(r) (bw)_r .
 \tag{1}
\]
Indeed expand \(v^2=w^2+2wu+u^2\) and pair
locally with \(b\). The \(u_8\) term
has zero ordinary read, and \(wu,u^2\) have
zero read because \(b(u|_r)\in U_r\)
annihilates the numerical local \(w,u\)
directions. This is a genuine raw pairwise
weighted identity, even on actual overlap;
it does not assert \(w^2=P(c)w\) on raw
coordinates or a positive individual \(b_i\).

At each of the three distinct roots \(r\) of
\(S\), \(P(r)\ne0\). Taking the actual residue
there gives
\(B_r=L_r+\gamma Q_r/P(r)\),
also when \(Q_r=0\).
Define the localized covector
\[
                  \lambda_r=b|_r\odot (P(r)\mathbf1-w).
\]
It annihilates the entire \(U_f\) part on that
clock: both \(b|_r\) on core vectors and
\(b|_r\odot w\) on them vanish by \(bU_f\subset U_r\).
It annihilates \(w|_r\) by (1).
But it sees the local unit by
\[
                 P(r)B_r-(bw)_r=P(r)L_r\ne0.
\]
Here \(L_r>0\) is the **fixed scalar** Lobatto
mass, not a sign claim for \(B_r\) or \(b_i\).
This proves an independent scalar axis at
each \(S\)-root even if its entire numerical
ordinary pool cancels or its head overlaps a mask.
The three are independent of each other and
of the pure/head space because they are on
different clock blocks and separated by their
local covectors. The actual literal terminal
contributes a fourth axis in a different block,
since \(S(1)\ne0\) and all pure values vanish at
the terminal. Thus
\[
                17=2+n_w+a_{\rm sc},\qquad a_{\rm sc}\ge4 .
\]
As \(n_w\ge n_V=n_Q\ge11\), equality is forced:
\[
                       n_Q=n_V=n_w=11,\qquad a_{\rm sc}=4 .
\]
The literal origin always supplies an independent
scalar axis at clock zero (its unit value is
one and all pure values zero), without requiring
any sign or magnitude of the first raw weight.
If zero were not an \(S\)-root it would be an
extra fifth scalar block, impossible.
Thus \(S\) has roots \(0,a_*,b_*\) with two distinct
proper fixed knots. There are exactly fifteen
choices for its root set before any further
conditions (the timing orders of \(a_*,b_*\)
are separate).

The four complementary fixed \(P\)-roots
are not scalar-axis clocks; \(w=0\) there.
If such a raw clock occurs, its local unit
must lie in the corresponding \(U_f\), so
its ordinary numerical mass is zero.
This includes missing raw clocks and does
not mean all raw weights with that label vanish.
At \(n_Q=11\), the actual
\(\mathcal C_Q=\alpha/K_Q\) with nonzero
\(\alpha\) and simple eleven-label hull.
Therefore \(\mathcal C_B-\mathcal C_L=
\gamma\alpha/(P K_Q)\) has exactly fifteen
simple poles, because \(P\) and \(K_Q\) are
coprime and the numerator is nonzero.
It is a genuine null ordinary quadrature
through degree thirteen, not a claim that a
tableau realizing it has been constructed.

## 2. Actual causal clean/head calibration in the disjoint fork

Now assume \(w\) is pointwise disjoint from \(U_f\).
At every head coordinate the genuine square
gives \(w=P(c)\ne0\), since there \(u=u_8=0\).
Every physical head read at the same clock
therefore evaluates unit to one, \(w\) to
\(P(r)\), kills \(U_f\), and evaluates
\(v=w+u\) to \(P(r)\).
Use that actual head evaluation \(t_H\)
at its first forward carrier.

At a root \(r\) of \(S\) the actual normalized
clean functional \(t_C=\lambda_r/[P(r)L_r]\)
kills \(w,U_f\), evaluates the unit to one,
and is spanned by the **head-zero** physical
evaluations: \(\lambda_r\) is zero at every
raw nonzero head, since \(w=P(r)\) there.
At a clock with a head, no head-only evaluation
can advance the first chronological span of
\(t_C\), as all those head evaluations are
the same and have nonzero \(w\)-read, while
the other evaluations kill \(w\).
Thus the minimal carrier of \(t_C\) is distinct
from that of \(t_H\), exactly as in the causal
calibration of the
[disjoint separation lemma](../dirk14-m5-two-two-zero-pool-escaping-disjoint-exclusion/README.md)
§2. At the literal terminal \(t_C\) is
its own actual evaluation, with \(e_s=1\)
there and zero on all other physical reads.
At zero \(t_C\) starts at the literal first row.
No scalar clock apart from the three \(S\)-roots
and this terminal is added.

Greedily choose earliest independent numerical
trace evaluations and put \(t_C\) at its first
possible carrier by a triangular replacement.
Then \(R\) extracts these calibrated evaluations
and \(E\) reconstructs the physical columns
in \(D_\infty\), with \(RE=1\), and \(RAE\)
is a true causal matrix, not an asserted RK
tableau. At every raw input row reconstruction
uses only retained carriers no later; a retained
receiver uses only raw output rows at or before
its carrier. There are eleven active head
functionals and four active clean ones.
Their joint kernel in \(D_\infty\) is exactly
\(U_f\): they are independent, kill \(U_f\),
and their common kernel has dimension two.
Let \(L_0\) zero the other retained coordinates
and reconstruct. Thus \(L_0-I\) takes values in
\(U_f\), commutes with \(C\), and fixes the literal
\(e_s\) (which is already zero on every other
greedy coordinate). These claims need only
the numerical trace, not \(E_9=D_\infty\).

Take the real contrast
\[
                         \Theta=L_0(P(c)-v).
\]
It has zero active head and silent values,
and clean value \(P(r)\) at the four scalar
receivers. Even if the cleanup costs \(F_5\),
the true anchored shifts are
\(C^j\Theta\in E_{4+j}\) for \(j=1,2,3\);
their correction stays in the invariant
\(U_f\subset F_5\).
Do not assume \(\Theta\in E_4\) if the correction
was not paid at that grade.

## 3. The sixth contact is literal terminal input, in grade seven

Let \(a,b_*\) be the two proper clean
receivers in actual calibrated forward
chronology. They are the two proper roots
of \(S\), distinct, nonzero, and \(P\ne0\) there.

The actual commutator on \(C\Theta\in E_5\)
has pure grade-seven error, so its clean
read at the first pivot \(a\) is zero.
Its true first pivot value is the negative
square of the calibrated diagonal times
\(aP(a)\ne0\). Therefore the first calibrated
diagonal is zero. At the second clean,
use the true \(C(C-a)\Theta\in E_6\).
Its degree-eight commutator has zero
actual output at \(a\) by causality and
has only the possible clean scalar line
\(H_8=L_6+L_7\).
Since \(H_8(a)\ne0\) (fixed replay), the
whole such scalar leakage is zero.
The commutator now gives the zero
second calibrated diagonal at \(b_*\).
The first- and second-step intertwining
through these grades uses only genuine
\(E_8\subset D_\infty\), so it never
uses an unmatched true grade-nine read.

At \(a,b_*\) the corresponding scalar
primitives now have actual zero outputs
by those refunded diagonals. The three
highest monic cubic multipliers of
\(\Theta\) are \(C^3\), \(C^2(C-a)\)
and \(C(C-a)(C-b_*)\).
Their pairwise differences have degree
at most two and are anchored. Consequently
their genuine \(E_8\) outputs have the
same pure scalar leakage coefficient \(\lambda H_8\):
the differences are already advances of
true \(E_6\) inputs, with no grade-eight
scalar part.

The last of these inputs is **literally**
\[
 C(C-a)(C-b_*)\Theta
         =P(1)(1-a)(1-b_*)e_s                   \tag{2}
\]
as an original physical stage vector.
To verify (2), on every retained active head
or silent coordinate the contrast is zero.
Its clean values at 0, \(a,b_*\) are killed
by their clock factors. The sole remaining
retained coordinate is the actual literal
terminal with the displayed value, and
\(E\) reconstructs that retained terminal
unit exactly as \(e_s\), by genuine
\(e_s\in D_\infty\).
The input is in actual \(E_7\) from the
anchored shifts above (also from (2)).
The original \(Ae_s=0\) therefore gives a
zero advance without a third commutator
or any grade-nine model.

The six genuine equations are
\[
 \begin{aligned}
  J[xP](a)&=0,&
  J[x^2P](a)&=0,&
  J[x^3P](a)+\lambda H_8(a)&=0,\\
  J[x(x-a)P](b_*)&=0,&
  J[x^2(x-a)P](b_*)+\lambda H_8(b_*)&=0,&
  J[x(x-a)(x-b_*)P](1)+\lambda H_8(1)&=0 .
 \end{aligned}
\]
The coefficient matrix for five coefficients
of \(P\) and \(\lambda\) is the fixed scalar
matrix of the
[three-clean leakage calculation](../dirk14-m4-forces-quartic-rank-two/README.md)
with literal terminal center 1, but here
earned by (2) rather than a third diagonal
refund. The independent replay finds it
nonsingular for every ordered proper pair,
contradicting \(P\ne0\).

Finally if \(f_4=3\), the true cap is filled:
\(F_4=U_f+\mathbb Rw\). For a local
\(u'\in U_f\), \(u' w\) and each local
\(u'u''\) are genuine terminal-zero
\(F_8\) products; their local support and
at least eleven head labels force their
degree-four head term zero after killing
the scalar leakage at the terminal.
They lie in \(U_f\), and
\(\langle u'w,u''\rangle=\langle w,u'u''\rangle=0\)
over the reals. Thus \(u'w=0\).
This is precisely pointwise disjointness,
so that entire \(f_4=3\) high-\(\gamma\)
case is excluded.

## 4. Reproduce

```sh
bash replay.sh
lean -j1 M5HighHeadTerminalOnly.lean
sha256sum -c SHA256SUMS
```

The replay independently verifies the
literal-terminal \(30\)-pair matrix at
four split places, exact integer
common-denominator Horner/Bareiss with
optional FLINT. It also verifies the H8
nonzero guards. Only fixed roots and
primitive denominators are specialized;
no stage or free parameter is reduced.
The module checks the cleared scalar
rank count, weighted-square identity,
and terminal-collapse/difference algebra.
The true causal calibration and stage
binding are mathematical.
