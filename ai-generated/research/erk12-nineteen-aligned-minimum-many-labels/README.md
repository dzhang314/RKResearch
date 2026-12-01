# The first aligned ERK12 shift cannot have a many-label minimum fifth adjoint

**Result.** In real strict ordinary rooted order twelve, suppose
\(bA=b(I-C)\) and the genuine fifth adjoint has its minimum
rank four. Then \(h=2b(I-C)A-b(I-C)^2
e0\) cannot be active
at four or more distinct numerical clocks. This excludes the
many-label minimum aligned cases at width nineteen, both
\((f_5,f_6)=(5,6)\) and \((5,7)\), including arbitrary original
unit peers, zero weights and signed pools. Cases with at most
three labels, or a higher fifth adjoint rank, are separate.
The unrestricted real interval is **19–21**.

Use grade equal to rooted size minus one, \(Y=I-C\).
The general minimum weighted band argument below uses
only paid words, not a rooted order assertion on a shortened
comparison. Its advantage over the unweighted argument is
that the original shifted output is automatically zero
at every reflected clock zero.

## 1. A reusable four-cost weighted comparison with no score at unit

Let an actual strict paid row \(\beta\) have reflected
density \(Y^m/m!\), \(m\ge0\), or simply retain the genuine
word identities and three moments needed here. Put
\(h=(m+1)\beta A-\beta Y\), assume \(h\ne0\), and suppose
every zero-density word difference on \(\beta\) at positive
cost \(d\le4\) is in \(hP_{d-1}\). Equivalently each word
state has the form
\[
                 \kappa\beta Y^d+h\,p(Y),\qquad
                   \deg p\le d-1 ,
\]
where \(\kappa\) is the model coefficient: a right \(Y\)
multiplies the scalar density by \(Y\), and a right \(A\)
takes its primitive from reflected zero. On \(hY^j\) the
same genuine word forms hold up to their remaining cost,
by expanding \(h=(m+1)\beta A-\beta Y\).
Assume the three original moments
\[
                    \beta Y\mathbf1\ne0,\qquad
                    \beta Y^2\mathbf1\ne0,\qquad
                    hY\mathbf1=0,
\]
and that \(\beta_i=0\) at **every** \(Y_i=0\) physical
position. We prove that at most three distinct \(h\)-active
labels can occur.

Remove coordinates with \(\beta=h=0\) for these linear
words only. The original initial \(\beta,h\) and every
intermediate tested state have zero reads there, so each
next \(A\) or \(Y\) acts exactly on the strict restriction.
Unlike deleting an ordinary living unit row for unweighted
words, this does not require a separately corrected first
advance: the original \(\beta\) is already zero at every
removed coordinate. Any retained quiet living position
(\(h_i=0,\beta_i\ne0\)) is nonunit by premise.

We will work also with normalized reverse coordinates.
Conjugate the actual strict reverse transpose by the
diagonal that divides by \(h_i\) on active positions, and
by \(\beta_i\) on each quiet living position. In this
comparison the generator has value one at each active
site, zero at each quiet site. The normalized ordinary
read on an active site is \(\beta_i/h_i\).
The scalar moment functional is transported separately:
initially its coefficient vector \(\omega\) has the
original normalizing amplitudes, so it evaluates every
normalized word to the corresponding original scalar sum.
All three required moments remain exactly true.

An elementary suffix implication will be used repeatedly.
If a subspace column \(z\) is supported at a single
nonzero reflected clock \(t\), has \(hz=0\),
\(\beta z\ne0\), and all physical successors of its
earliest **primal** support coordinate are active at
individually distinct clocks, it is impossible:
* If there are at least four such successors, the final
  four positions in this strict comparison are active
  and distinct. The
  [weighted three-cost terminal veto](../erk12-nineteen-five-pure-distinct-active-exit/README.md#1-the-weighted-three-cost-obstruction)
  applies, because the needed zero-density word rooms
  through three and the three nonzero/zero moments were
  retained.
* If there are at most three, strictness makes
  \(A^4z=0\); all support coordinates of \(z\) are at or
  after the earliest one. But \(hP_3 z=0\) and the true
  fourth-cost primitive word give
  \[
            \beta A^4 z=
            \frac{(\beta z)t^4}{(m+1)(m+2)(m+3)(m+4)}
                  \ne0 .
  \]
These conclusions do not use the value of the transported
constant at any position.

## 2. Fold repeats without ever making a new quiet score

If there is a repeat of an active clock, inspect the first
such active repeat in current **reverse** order. Before
that second appearance, all active clocks are distinct.
If a quiet living row precedes it in reverse order, take
the earliest such quiet row. Its strict successors in
primal order are active and distinct, and it is nonunit.
Its literal axis contradicts the suffix implication of §1.
Thus no quiet living row occurs there.

At the two actual active peers of this first reverse
repeat, the nonunit ratios \(\beta_i/h_i\) must agree.
Otherwise the two-site normalized contrast \(e_i-e_j\)
in the dual primal comparison is a clock eigenvector,
kills every \(h\)-mark, and has nonzero \(\beta\)-read.
All strict successors of its earliest primal support
(same as the second reverse appearance) are distinct
active by the choice just made. This is again §1.
At reflected clock zero the ratios already agree, both
being zero by the premise on \(\beta\).

Consequently both initial normalized rows \(\beta,h\)
and **all** the positive-cost word states above copy
on this pair, including all needed marked \(h\)-advances.
Retain the earlier reverse representative via \(\pi\)
and let \(S\) copy its read to the later peer. The induced
\(N_*=\pi N S\) remains strict in reverse order: each
pre-fold donor copied from a representative is at or
after that representative, and every donor of a
retained receiver was strictly earlier than that receiver.
Thus all required actual advances still agree with the
restricted states (\(S\pi=I\) on them); the clock marks
commute. The moment vector changes to \(S^{\mathsf T}\omega\).
For every one of these copying states its evaluation is
unchanged, since \(\omega^{\mathsf T}S\pi\) extends its
restriction back to the same state. In particular a zero
pooled moment coefficient does **not** make the retained
\(h\)-read zero: that normalized read is still one.
This is the same direct state/moment separation as in the
[positive-state fold](../erk12-nineteen-minimum-fifth-general-exit/README.md#2-fold-even-balanced-active-fibres-without-introducing-new-weights).
There is no division by a pooled coefficient or any
synthetic replacement of weights. Quiet states retain
their nonunit guard.

The procedure decreases active multiplicity without
changing the set of active numerical labels. At the end
these labels are individually distinct. If a quiet living
stage remains, take the earliest in reverse; again its
actual later suffix contradicts §1. If there is none
and at least four active labels, the last four are active
and distinct, contradicting the three-cost veto directly.
This proves the weighted statement.

## 3. Ordinary aligned ERK12 application

Now let \(bA=bY\) and \(\beta=bY=bA\).
This is the actual first Beta row for \(\int(1-X)P(X)\,dX\),
obtained by one genuine outer extension. Hence its three
required weighted moments in §1 are exactly paid, with
\(\beta Y\mathbf1=1/3,\ \beta Y^2\mathbf1=1/4,\
hY\mathbf1=0\). It vanishes identically at \(Y=0\).
Also \(h\ne0\): otherwise \(2\beta A=\beta Y\), and a
last nonzero \(\beta\)-coordinate has \(Y=0\) by
strictness, contrary to its \(Y\)-factor and its
nonzero ordinary moment.

The
[true adjoint recurrence and strict growth](../erk12-nineteen-high-pure-rank/README.md#1-adjoints-and-exact-degree-caps)
give \(L_2=\mathbb Rh\) and \(\dim L_j=j-1\) for
\(2\le j\le5\) if \(\dim L_5=4\).
If \(h\) has at least four active labels then
\(L_j=hP_{j-2}\) for \(j\le5\), since the genuine
consecutive marks already have those dimensions.
Every weighted cost \(d\le4\) difference of §1
belongs to \(L_{d+1}=hP_{d-1}\), by the true
original weight recurrence from \(\beta=bY\).
The weighted theorem excludes this entire case.
In particular it does not need a prospective
terminal \(E_6\) marker or any premise on
\(W=\operatorname{Ann}(E_6)\).

[AlignedMinimumBudget.lean](AlignedMinimumBudget.lean)
checks the finite support, derivative, and paid
degree arithmetic over stock Lean. These are
written actual weighted word and tableau proofs,
not a native all-tableau lower theorem.
