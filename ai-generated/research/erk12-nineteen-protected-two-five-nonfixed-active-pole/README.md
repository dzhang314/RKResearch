# An active nonfixed marker pole has one early pure dirty pair

**Result.** Retain a real strict nineteen-stage ordinary rooted
ERK12 tableau with original protected flags
\[
 bA=bY,\quad(bA)_{18}\ne0,\quad(f_5,f_6)=(5,7),\quad
 F_6=F_5+CF_5,\quad
           (\dim L_4,\dim L_5;r,q)=(4,5;2,5).
\]
Here \(c=A\mathbf1\), \(C=\operatorname{diag}(c)\), \(Y=I-C\),
\(U,K\) are the maximal clock-invariant parts of \(F_6,L_5\),
and \(r,q\) are their quotient lengths. Suppose the original
nonzero \(Q\in P_1\) has an occupied simple root \(\xi\) with
\(F(\xi)\ne0\), \(F=XD_5\), and the original head is active
there (\(w^\xi\notin U^\xi\)). The unit \(\xi=1\) is allowed.
Then:

* The three-layer core is impossible. There is exactly one
  varying two-peer block, a genuine \(v=Ad\) block at \(\xi\),
  with both actual \(b\)'s zero. Its clock is not that of rows
  4 and 5. All other core blocks are singleton axes.
* The third adjoint rank is exactly two,
  \(h=2bYA-bY^2=\kappa sQ(C)\) with \(\kappa\ne0\),
  \(\dim E_8=17\), \(E_9=\ker h\), and both actual dirty
  axes of the sole pair belong to \(F_8\).
* Its later physical member is at most 15.
  At 15 there is a further signed affine condition on the
  genuine three subsequent clean marked scores, below.
* In the nonneutral case the genuine coupling \(Bw=sT(C)\)
  has \(T(\xi)=0\); the shared fixed-root count is at most
  three and there are at least ten effective head labels.

Both true neutrality and true nonneutrality are permitted,
and no positive ordinary weights are inferred in the latter.
This does not exclude all placements of the active pole,
the separate shared fixed pole, an ineffective pole, or
width nineteen. The real interval remains **19–20**.

Use grade equal to rooted size minus one. The original
[fixed-fibre/terminal ledger](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md)
and [Cauchy classification](../erk12-nineteen-nonneutral-cauchy-fixed-roots/README.md)
give the literal unit terminal, \(b_{19}=1/42\),
\(F(c)=e_{19}+U_0+wQ(c)\), and
\[
       K=0,\qquad W=\operatorname{Ann}E_6=sP_4(C),
       \qquad L_4=\operatorname{Ann}E_7=sP_3(C).
\]
Use the [neutral head census](../erk12-nineteen-full-spread-neutral-head-census/README.md)
when \(BF_6=0\); use the Cauchy classification when \(BF_6\ne0\).
In either case the whole local feature carrier is the
original \(\mathbb R^{19}\), with actual features \(1,U,w\)
on each fibre. Also \(BU=0\), \(sU=0\), and \(s_{19}=0\).
The number of effective heads is seven in the neutral case
and \(13-g\ge9\) in the nonneutral case: there
\(g=\deg G\le4\) for the shared roots of \(F,TQ\),
because \(Q\)'s only root is not fixed and \(\deg T\le4\).
Thus the [actual lower-core indicator theorem](../erk12-nineteen-full-spread-r2-lower-core/README.md)
gives all five original disjoint core blocks, including
its six-head premise for the two-layer case.

## 1. Literal groups, not a compressed tableau

At any clock other than \(\xi\), the marker with nonzero
\(Q\) makes \(w\) constant on each dirty indicator block
and the remaining clean nonterminal group; the literal
terminal is separate. The full local feature carrier
then makes each such group a singleton. This allows
several different groups at one clock; it does not count
them as different numerical labels.
At \(\xi\) the marker instead places the nonterminal
constant in \(U^\xi\) (subtract the literal terminal
axis if \(\xi=1\)). Thus every nonterminal there is dirty.
On this fibre the actual block indicators, and terminal
if present, span the local room without \(w\).
Exactly one additional actual independent feature comes
from \(w^\xi\), so exactly one block has two peers;
on those peers \(w\) differs. This dimension argument
also rules out a third peer or two varying blocks.
The corresponding \(s\)-reads are a nonzero opposite
pair: the indicator has zero \(s\)-read, the other
dirty blocks here are singleton \(s=0\), and
\(M_\xi=s w^\xi\ne0\) by the appropriate head census.
Since \(BU=0\), every actual dirty weight is zero.
No row has been moved, combined or omitted.

There are twelve distinct clean nonterminal axes,
including the original physical origin, and each has
a nonzero \(s\)-read. To check the latter assertion
from the original Cauchy rows, in the nonneutral case
the regular summands are the \(N-1\) effective labels
other than \(\xi\) and the \(g\) shared fixed labels.
The two lists are disjoint: an effective label at a
fixed root of \(F\) with \(Q\ne0\) would have
\(w^a\in U^a\) by the marker. At each regular
effective label its nonzero \(M\)-pool and
\(F(a) S_a=Q(a)M_a\) give \(S_a\ne0\); at a shared root
this follows from the nonzero residue of
\(S=\nu Q/(G B_N)\). In the neutral case the
same argument uses six regular effective labels
and all six fixed nonterminal labels, the latter
from \(S=\nu Q/(F B_7)\). Since each regular
pool is at its lone clean nonterminal stage and
the dirty/terminal reads are zero, these are
individual \(s\)-reads. The counts
\(N-1+g=12\) or \(6+6=12\) indeed exhaust
the twelve clean nonterminal axes. The pole
itself contributes a thirteenth signed label
through its actual pair, even if it is unit.

In the nonneutral case \(Bw=sT\) holds with no
\(K\)-correction; both reads at the varying
pair are zero on the left and nonzero in \(s\).
Thus \(T(\xi)=0\). Since \(\xi\notin Z(F)\),
at most three further distinct roots of \(T\)
can be shared fixed roots, giving \(g\le3\),
\(N=13-g\ge10\). The coupling relation has
not been used for neutral tableaux.

## 2. Actual pure axes and adjoint flags

The genuine product \(d w\) has grade seven,
where \(d=Ac-c^2/2\). Its \(s\)-read would be the
nonzero \(M_\xi\) times the nonzero \(d\)-amplitude
of the paired block, if the varying block were a
\(d\)-block: at every other dirty read \(s=0\)
and \(d\) is zero on clean rows. But \(s\in L_4\)
annihilates grade seven. Thus the three-layer
core (all blocks are \(d\)-blocks) and the
\(d\)-block of the two-layer core are impossible.
The pair is in the two-layer \(v=Ad\) support.
Its clock cannot be the physical 4/5 clock
because physical 5 is a genuine clean
nonterminal by the lower-core theorem.

The actual \(h_{18}=-b_{18}Y_{18}^2\ne0\)
by strictness and the literal unit endpoint.
The first two paid clock marks on \(h\in L_2\)
still lie in \(L_4=sP_3(C)\), so \(h=sH(C)\)
with \(H\in P_1\) by the thirteen distinct
signed labels. Thus \(h,hC\) are independent.
Also the true \(L_3\) and its clock marks lie
in \(sP_3\), so \(L_3\subseteq sP_2\).
The true product \(vw\) has grade eight, with
\(s(vw)=v_\xi M_\xi\ne0\).
Consequently \(L_3\ne sP_2\), since it kills
\(E_8\). Thus \(L_3=hP_1\), of rank two.
The actual equation \(h(vw)=0\) gives \(H(\xi)=0\);
as \(H\ne0\) this forces \(H=\kappa Q\) with
\(\kappa\ne0\). In particular \(h\) is nonzero
on each of the twelve separate regular clean axes,
including any nonterminal unit not at the pole.

The clock spread \(E_6+CE_6+C^2E_6\) has annihilator
\(sP_2\): it is exactly the part of \(sP_4\) whose
first two marks stay in the same room,
as seen on the thirteen signed labels.
Its rank is sixteen. Since \(vw\in E_8\) has
nonzero \(s\)-read, \(E_8\) has rank at least
seventeen. The two independent \(L_3\) rows
give equality, and \(\operatorname{Ann}E_8=hP_1\).
Another clock spread has annihilator \(\mathbb R h\)
by the twelve regular clean labels. Since \(hE_9=0\),
this gives \(E_9=\ker h\).

Each literal pole peer axis \(e_i,e_j\) is now in \(E_8\)
because its \(h\)-read vanishes. A genuine grade-eight
model of it is in \(XP_7\) by the actual origin
anchor, and has zero ordinary moments through
three, since its physical \(b\) is zero and \(8+3\le11\).
These four linear conditions have rank four,
as seen by testing the positive \(X\)-Gram on \(P_3\).
The [terminal alias theorem](../erk12-nineteen-aligned-five-seven-terminal-alias-ranks/README.md#1-two-genuine-zero-numerical-profiles-at-every-new-grade)
gives four independent grade-eight zero-numerical
models, all satisfying those same four moments.
They can therefore clear the model of either axis,
proving \(e_i,e_j\in F_8\).

## 3. A literal cutoff on the dirty pair and its last allowed tail

The [true first-three clean cut](../erk12-nineteen-full-spread-r2-last-core-reveal/README.md#2-three-actual-clean-cuts-separate-the-whole-rank-three-quotient)
puts all first core representatives before the third
distinct nonzero clean clock. Its relevant prefix
contains at most five first core representatives,
one extra dirty peer, the single clean origin and
two nonzero clean rows. Thus all five first core
representatives are already present by stage nine.
Only the later peer \(j\) can be a dirty row later
than that. In particular if \(j\ge16\),
\(A e_j\) is supported on a subset of the clean
nonterminal rows 17,18 and the terminal.
It really belongs to \(F_9\), so \(b,bC,bC^2\)
annihilate it, as does \(h\).

If row 17 is in that support and has nonzero \(b_{17}\)
and a nonunit clock, these three ordinary rows kill
all three coordinates by Vandermonde (stage 18
and the terminal already have nonzero scores).
If \(b_{17}=0\), two moments first clear 18 and 19,
and the individual nonzero \(h_{17}\) clears 17.
If row 17 is unit and weighted, the two distinct
ordinary clock pools give a zero at 18 and a
balanced unit pair at 17 and 19; the nonzero
\(h_{17}\) and \(h_{19}=0\) clear that pair.
With row 17 absent the same two distinct ordinary
moments suffice. Hence \(Ae_j=0\) in every case.
Since \(b_j=0\), deleting literal coordinate \(j\)
is then an inert deletion: no surviving row reads
it in an extension or in its row sum, and all
remaining products restrict coordinatewise.
It would give an ordinary order-twelve strict
eighteen-stage tableau, contradicting the
[real width-eighteen theorem](../erk12-eighteen-real-coverage-join/PROOF.md).
Thus \(j\le15\).

If \(j=15\), put \(y_\ell=Y_\ell\),
\(\beta_\ell=b_\ell y_\ell\), and
\(z_\ell=\beta_\ell/h_\ell\) for the three original
nonterminal successors \(\ell=16,17,18\).
All three are regular clean with individually
nonzero \(h_\ell\) and distinct \(y_\ell\).
Set \(U_\ell=h_\ell A_{\ell j}\).
The paid rows \(h,bY,bY^2\) give
\[
     \sum_\ell U_\ell=0,\qquad
     \sum_\ell z_\ell U_\ell=0,\qquad
     \sum_\ell y_\ell z_\ell U_\ell=0 ;
\]
the terminal contributes zero to all three.
The vector \((U_{16},U_{17},U_{18})\) cannot be zero,
or \(b_{19}\ne0\) would clear the last remaining
possible \(Ae_j\) read and again permit inert deletion.
Thus the displayed three-row determinant vanishes.
Protection gives \(z_{18}\ne0\).
If exactly one of \(z_{16},z_{17}\) vanishes,
the determinant is a product of two nonzero ratios
and a distinct clock difference, impossible.
If neither vanishes, the three values
\(h_\ell/(b_\ell y_\ell)\) interpolate in
degree one at their actual \(y_\ell\)'s.
In that case the last two moment rows find
a one-dimensional Vandermonde kernel on the
three nonzero marked weights, so all three
actual taps \(A_{\ell j}\) are nonzero.
If both early \(z_{16},z_{17}\) are zero, then
\(A_{18,j}=0\) and both taps at 16 and 17 are
nonzero with opposite \(h\)-weighted values.
This includes a potential nonterminal unit in
that zero-mark option; no zero terminal tap
is asserted from its zero reflected score.

These are original written structural/cutoff deductions.
No new arithmetic, native theorem, or general width
exclusion is asserted.
