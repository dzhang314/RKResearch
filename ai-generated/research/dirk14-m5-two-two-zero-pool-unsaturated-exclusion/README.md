# Original real DIRK14 M5 (2,2) zero pools: exactly seven heads, and no unsaturated fifth

**Result.** Assume a real ordinary order-14 width-19 tableau in
the original full-E11 M5 gain (E8 to E9), with (k,z)=(2,2),
and all **numerical** pools of the chosen reverse head q zero.
There are exactly seven numerical forward head labels. They
are exactly the raw q-supported labels, and the sharp pooled
qw covector on them is barycentric. This conclusion holds
regardless of the smaller pure rank. If f5=3, the original
tableau is impossible. The f5=4 zero-pool case and the entire
nonzero-pool case are not decided here. The total stage interval
is unchanged.

Use the [original four-rank binding](../dirk14-width-nineteen-full-eleven-dispatch/README.md).
Let \(G(x)=xD(x)\), where \(D=L_7'/56\), and let
\(\Lambda=\{0,1\}\cup D^{-1}(0)\). The dispatcher gives
\(\operatorname{Ann}(E_8)=M_5=U_r+qP_1(c)\), with \(q\) orthogonal
to \(U_r\) separately at each clock. The \(q\)-band has at least
five distinct supported clocks. If a row in \(M_5\) and its first
two \(C\)-multiples all belong to \(M_5\), write the row as
\(u+qP(c)\). As \(U_r\) is invariant, the linear polynomial \(P\)
and both its first two \(x\)-multiples must agree there with
polynomials of degree at most one. Comparing on the five clocks
forces \(P=0\). Conversely, every row in \(U_r\) passes these tests.
Thus
\[
  D_\infty=\operatorname{Ann}(U_r)=E_8+CE_8+C^2E_8.
\]
This space has dimension 17. It is invariant, and its local traces
are spanned by the unit, \(w\), and the localized \(U_f\): the
canonical \(E_8=P_7(c)+U_f+wP_4(c)\) has exactly these generators
under closure by \(C\). It contains \(E_8\).
We do **not** assume E9 is contained in this space: the
argument also applies when actual M4 differs from U_r.

## 1. Count the trace dimension at the literal terminal as well

The genuine grade bands at k=z=2 give \(q\mathcal P_3\)
in the terminal-zero \(M_7^0\) and \(w\mathcal P_2\)
in \(F_6\). Thus the numeric qw row kills powers through
degree five. At each nonzero raw q label its qw pool
is nonzero, since numerical q pool zero and local Uf
annihilation otherwise give a local member of U_r,
contradicting the choice of q Euclidean-orthogonal to
that true local space. Consequently at least seven
distinct labels have nonzero qw pool and have a
genuine nonzero forward w profile.

In the original terminal relation \(e_s=G(c)+u_s+wS(c)\),
the polynomial \(S\) has degree at most three. Pair this relation
with the restriction of \(q\) to a single supported clock \(r\).
The terminal term contributes zero because \(q_s=0\), the scalar
term because the \(q\) pool is zero, and the \(U_f\) term
because its restriction to \(r\) belongs to \(U_f\subset E_8\).
What remains is \(S(r)(qw)_r=0\) on at least seven clocks, so \(S=0\).
Outside \(\Lambda\) the full clock indicator is a multiple of the
corresponding restriction of \(u_s\), and thus belongs to \(U_f\).
Its ordinary mass is zero by the order identities. Degree-seven
cardinal interpolation now gives precisely the eight Lobatto
pooled weights on \(\Lambda\). They are strictly positive: for an
interior node \(r\) use the nonnegative polynomial
\(x(1-x)(D(x)/(x-r))^2\), and for the endpoints use
\((1-x)D(x)^2\) and \(xD(x)^2\), respectively. Each polynomial is
nonzero only at its indicated node within \(\Lambda\), and the
ordinary rule integrates it exactly through degree thirteen.
For any actual localized \(u\in U_f\),
\(b\odot u\in U_r\): its true M6 multiplier
\(q\mathcal P_2\) would vanish on at least six
other supported labels, so vanishes entirely.
The actual \(b\odot w\in M_6=U_r+q\mathcal P_2\)
also has **zero numerical pools** because both
terms do, even without yet putting it in U_r.

At each fixed root of G, the positive pooled
ordinary functional distinguishes the local unit
from both w and the local Uf. At clock 1 the literal
terminal separately supplies one such scalar
direction: the other part of that clock's unit
is \(-u_s\) there, and both w and Uf vanish at the
literal terminal, by its genuine E7 pairing. At
all remaining clocks the unit is already in Uf.
The clock-local orthogonality of w to Uf says
there is one extra dimension precisely on each
nonzero w label. Consequently, counting local
traces exactly, for m distinct true w labels
\[
             17=\dim D_\infty = 8 +2 +m.
\]
Thus m=7. Since every q-supported raw label was
among these m and there are at least seven, the
two sets are the same. On the seven-head hull K,
\((qw)_r=\eta/K'(r)\), nonzero scale \(\eta\), by
the sharp six-row Vandermonde kernel.
This proof does not need either smaller rank saturation
or literal class structure beforehand.

## 2. At f5=3, the lower clocks and two true indicators

Assume now f5=3, so f4=2. Its true cap is
\(F_4\subset U_f+\mathbb Rw\).
Since it has a single outgoing gain it cannot itself
be invariant (the two-debut proof uses precisely the
genuine F4/F5 grades). Thus F5=F4+CF4.
The actual cubic \(h=Ac^2-c^3/3\) lies in \(U_f\)
by the exact forward lower cap; if h and Ch were
independent, their span would exhaust the two
core axes. The F4 head and its shift supply two
more directions modulo U_f, because w has seven
distinct labels. This would give f5 at least four.
Thus h is supported on one actual clock t.
It is nonzero at the first nonzero forward clock
because C(2) makes that row's diagonal t/2 and
its cubic t³/6. Thus t is nonzero.

The [low cubic-line ingress](../dirk14-m4-rank-three-fifth-ingress/README.md)
now applies on its exact low premises. It does not use
the differing M4-versus-M5 high rank once h is local,
F4 noninvariant and F5=F4+CF4 are paid. In the
chronological h-line quotient, its projected \(Ah\)
is nonzero by the incompatible first proper scalar
primitive diagonals. The first three distinct proper
scalar-base clocks \(a,b,c\) obey
\[
               c(a^2+b^2-4ab)+ab(a+b)=0 ,
\]
and have the refunded third diagonal zero, with all
silent and repeated prefix guards from that proof.
It is a homogeneous law in the real physical clocks.
The [exact third-label gate](../dirk14-m4-zero-pooled-reverse-head/README.md),
§5, excludes every triple from \(\{1\}\cup D^{-1}(0)\);
it includes the possibly repeated numerical terminal
clock. A proper retained base label \(\xi\) outside
\(\Lambda\) is therefore necessary.

The literal indicator \(I_\xi\) of that whole
off-grid block is in Uf and is not proportional
to h (otherwise that local base was erased).
They span Uf. If \(t\ne\xi\), the localized
\(h^2\in F_6=U_f+w\mathcal P_2\) has polynomial
head contribution zero on at least six other heads,
so is in Uf. Its localization makes it a multiple
of h. Therefore h is a nonzero constant on one
literal support indicator at t. If \(t=\xi\), that
same square condition makes h take at most two
values on the full block, and both occur because
it is independent of \(I_\xi\). These two amplitude
indicators span the local Uf. This proves the two
literal disjoint mask indicators in either case.

All other off-grid indicators have to be in Uf.
If t is another off-grid clock, its whole indicator
is proportional to h and is erased. Similarly any
preterminal part at numerical clock 1, if present,
is an indicator in Uf by \(e_s=G(c)+u_s\); it can
only be at t and is fully erased by h. Thus there is
exactly one off-Lobatto retained proper clock \(\xi\)
in the h-line quotient. No unproven numerical
ordering of proper clocks is imposed.

## 3. Pay disjointness at grade seven rather than grade nine

The genuine \(v=Ah\in F_4\) has nonzero head
component (the quotient just proved it is not
proportional to h, and otherwise F4=Uf would be
invariant). Rescale w to make \(v=w+u\) with
\(u\in U_f\). This does not change any rank, head
label or nonzero kernel.

The true product \(h\odot v\in F_7\) is supported
only at t. In \(F_7=U_f+w\mathcal P_3\) its
polynomial head part has at least six other zeros,
hence vanishes. Multiplication by h preserves the
two actual indicator lines just established, so
\(h\odot w=h\odot v-h\odot u\) belongs to Uf.
But it is also orthogonal to Uf: multiplication
by a real coordinate vector h is symmetric and
preserves Uf, and \(w\perp U_f\).
Thus \(h\odot w=0\) physically.
**This is the grade-seven replacement for the
grade-nine refund in the M4 paper.**

The genuine terminal-zero pure square \(v^2\in F_8\)
has zero H8 scalar coefficient by its literal
terminal value. Indeed the canonical E8 strip is
\(P_7(c)+U_f+w\mathcal P_4\), and its pure scalar
line H8=L6+L7 is the one obtained by the true
ordinary moments through degree five and origin
anchor, in the fixed positive pooled rule. One can
see this directly without class constancy by subtracting
the pure \(U_f+w\mathcal P_4\), then using the positive
polynomial Gram of degree at most seven. At the terminal
H8(1)=2 while both pure bands vanish. Consequently
\(v^2=wP(c)+u_8\), \(\deg P\le4\), \(u_8\in U_f\).
On every unmasked row this says \(w=0\) or \(w=P(c)\).
Only the other possible \(\xi\)-mask on which h is zero
can carry w. On it the same equality is a monic
quadratic in the actual w ordinates, and a nonzero
mean-zero w profile there has exactly two distinct
opposite-sign nonzero values. This is the usual
unmasked/head and exceptional two-amplitude layout,
derived before assuming a class algebra.

These states are actual numerical classes: class
indicators at each label are generated from the
local unit, w and the two true masks (if the
second mask is active, split it into the two
distinct w values). Thus \(D_\infty\) is the literal
class-constant space, and \(U_r\) is its local
class-sum kernel. This uses only the genuine numerical
closure, not E9. At each q-active G-root (there are
at least six), its w=0 and w=P nonmasked classes
both occur and carry opposite nonzero q pools:
q kills the pure masks and the whole numeric unit,
but its qw pool is nonzero. The true \(b\odot v\in M_4\)
lies in \(U_r+\mathbb Rq\) by its actual M5 lower cap;
subtract the true \(b\odot u\in U_r\).
On one of those w-zero classes the sum of \(bw\)
and the Ur part are zero while the q class pool is
nonzero. Thus its constant q multiplier is zero.
This proves \(bw\in U_r\), allowing either actual
M4 roof. The ordinary mass of every dirty or mask
class is therefore zero, and each of the eight
actual w=0 clean classes carries its positive
fixed Lobatto mass, even at signed raw repeats.

## 4. The actual fourth/fifth gates transfer on low data only

The inputs to the
[clean chronology](../dirk14-m4-zero-pool-clean-chronology/README.md),
§§2–4 after its layout, and
[fifth-debut exclusion](../dirk14-m4-rank-three-zero-pool-fifth-exclusion/README.md)
now match literally, not by analogy of ranks. Here is the
grade audit.

* In the h-line quotient \(\pi F_5=r\mathcal P_1\) and
  \(\pi F_6=r\mathcal P_2+\mathbb R(\beta\mathbf1_\xi)\).
  They follow from \(F_5=F_4+C F_4\), \(v=w+u\),
  and the exact local indicators. The one erased cubic
  advances to the paid r direction, and C commutes with
  its local projection. The commutator corrections are
  only its three low advances as in the earlier proof.
* At the h-pivot amplitude, \(\beta\) and r vanish
  together when that class is erased: genuine \(Ah\)
  is class-constant already in E4 inside \(D_\infty\).
  All repeat/normalized-state tests and their first
  advances used in the fixed fourth/fifth bank are
  below E9. Neither higher numerical-identification
  nor multiplication of arbitrary compressed vectors
  is used. The third gate has exactly one off-grid
  proper label, the \(\xi\) above, and two fixed
  derivative roots.
* On a literal proper clean, scalar primitives
  through degree six are exact because the genuine
  \(F_7=U_f+w\mathcal P_3\) vanishes there. For any
  off-grid indicator or preterminal clock-one mask
  its true \(A\)-advance is F7 and therefore zero
  there. The literal terminal increment also vanishes,
  \(Ae_s=0\). Thus the seven \(G\)-root degree-six
  cardinal contacts are the actual class tap sums
  on those labels. Their fixed nonzero tests force
  at least five preceding dirty proper labels at
  the first clean (at most one of the five other
  fixed labels can be given solely by the erased
  cubic clock; the genuine off-grid label is present
  too). This is exactly the fifth-debut physical
  existence argument, with no sign assertion on
  an individual raw ordinary weight.
* The fourth and fifth equations use only the
  paid scalar P3,P4,P5 primitive errors and the
  degree-three/four commutators in the quotient.
  Those use F5,F6 and the indicator correction
  just stated, not actual E9 or signed pairings
  of grade nine. The checked nonzero quadratic
  norms forbid an intervening active zero or an
  unequal repeat of the off-grid class; the actual
  fifth then has the forbidden two quadratic
  equations on its head amplitude. The same fixed
  150 third assignments, 600 fourth assignments
  and 1800 fifth assignments apply.

By that exact fixed gate the required actual fifth
debut is impossible. This proves the unsaturated
f5=3 result. For f5=4 this reasoning gives only
the exact seven-head cardinal/weights in §1; no
invariant-fourth or saturated M4 assertion is
imported into M5.

## Reproduce

```sh
python3 -B verify_inputs.py
bash replay.sh
lean -j1 M5ZeroPoolSeven.lean
sha256sum -c SHA256SUMS
```

All dependencies are adjacent research packets.
The replay reruns the original publicly pinned fixed
low gates, including the entire finite fifth-debut norm
check. Arithmetic output from the old program's other
rank scope is not invoked here. The new module checks
the head/support arithmetic and grade-seven mask
substitution; the actual rank, positivity, and physical
transfer remain mathematical.
