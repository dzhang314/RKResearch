# Two exact late adjacent transfers and the degree-two redundancy debit

**Result.** Retain real strict ordinary rooted ERK12 at width
nineteen with the protected full-spread solitary noninvariant
flags
\[
 (f_5,f_6;r,q)=(5,7;5,3),\quad F_6=F_5+CF_5,\quad d\in U,
 \quad bA=bY,\quad (bA)_{18}\ne0,\quad
 \dim L_4=4,\quad\dim L_5=5,\quad
 \dim E_8=17,\quad E_8\ne\mathcal H=K^\perp .
\]
In the late chart of the
[literal-prefix theorem](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-literal-prefix/README.md),
the local redundancy \(j\) and fifth fixed failure \(m\)
occupy \(16,17\). The following are genuine transfers of
tableaux or original degree necessities.

1. Seven heads visible at the fourth failure may be treated
   as the eight-visible new-head-at-14 chart when \(A_{15,14}=0\).
   Otherwise the five original consecutive edges from 14
   through 19 are all nonzero.
2. For eight heads and \(j=16\), if \(A_{16,15}=0\) and the
   normalized local redundancy row has zero literal 15-read,
   the tableau is in the earlier-redundancy chart after a
   strict adjacent permutation. In particular the zero
   15-read is automatic if \(c_{16}\ne c_{15}\).
3. For the genuine \(r_jA\in L_5=K+gP_2(Y)\), its head
   polynomial has degree exactly two unless \(c_j=p=c_4=c_5\)
   is a fixed positive interior clock with \(r_j((Ad)\odot
   A(CAd))\ne0\). This degree necessity uses no swap.
   In particular, in the degree-two case with \(j=16\),
   \(A_{16,15}=A_{15,14}=0\) forces \(A_{16,14}\ne0\).

No exclusion of the distinct new-head or actual third-at-14
chart is asserted. The original real ERK12 interval remains
**19–21**.

Use true rooted grade (size minus one), \(Y=I-C\),
\(h=2bYA-bY^2\), \(g=hA\), and the actual normalized
same-clock row \(r_j\in K\) of the local redundancy \(j\).
In particular its support is through \(j\) and its own
coefficient is one. Use the
[late timing](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-late-head-timing/README.md),
[latest repetitions](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-latest-shadow-repeats/README.md),
and
[penultimate repetitions](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-penultimate-shadow-repeats/README.md)
for the literal chronology and distinct new-head clocks.

## 1. Strictness of both actual adjacent permutations

Suppose \(A_{k+1,k}=0\). Let \(S\) exchange actual
coordinates \(k,k+1\), and set \(A'=SAS^{-1}, b'=bS^{-1}\).
An adjacent transposition reverses only one pair in the
ordering. Both original off-diagonal entries on that pair
are zero, the upper one by explicitness and the lower
one by the hypothesis. Thus \(A'\) is also strict.
The permutation fixes \(\mathbf1\) and commutes with the
entrywise product after transporting both factors.
Consequently \(c'=Sc\) and every actual Butcher weight
vector is \(S\) times its old value, by induction over
unary extensions and rooted products. In particular
every elementary weight is unchanged, not just the
lower actual feature grades. The pure rooms and the
clock-invariant carriers transport exactly; the true
dual flags transport by inverse permutation. Original
alignment also transports. Neither swap below touches
18 or 19, so both protected physical reads at those
positions keep their original values.

For seven heads the fourth failure is 14, the new head
is 15, and their clocks are different by the proved
nearby exclusions. If \(A_{15,14}=0\), apply the adjacent
permutation there. The genuinely localized new feature
that was first seen at 15 was zero on all prior coordinates;
it is therefore still a new head when moved to 14.
The former fixed failure moves to 15. On its own clock
the earlier list of reads is unchanged by moving the
different-clock new head, so its first-failure property
is unchanged. All eight heads are now visible before
the fourth failure. Both local redundancies and the
fifth failure keep their physical numbers; no new earlier
redundancy is introduced since the moved new-head read
is independent, and the latter prefix is unchanged as a
set. Thus this is exactly the eight-visible newest-head
case. Otherwise use the nonzero four consecutive taps
15 through 19 already proved in the late timing theorem;
adjoining the nonzero 14-to-15 tap gives the asserted
genuine five-edge chain. Its coefficient \(\tau\) in
equation (1) of the literal-prefix theorem is then nonzero.

For the eight-visible case with \(j=16\), 15 is the fourth
failure. Assume \(A_{16,15}=0\) and \((r_j)_{15}=0\), and
perform the adjacent swap 15,16. The transported \(r_j\)
now has leading coefficient one at physical 15 and only
earlier same-clock entries, hence it is still a local
redundancy. All the first 14 reads and their independence
are unchanged. The old fourth failure, now 16, remains
the first failure on its clock. If the two clocks differ,
nothing on its preceding fibre has changed. Even if they
coincide, the inserted redundant read of the constant
and of every pure local input is implied by its actual
earlier proxy row, so cannot produce an earlier failure,
and cannot remove the old failure. This verifies the
true local chronology in either case and transfers
to the [early physical-15 chart](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-row-fifteen/README.md).
The same-clock exception without the stated proxy guard
is not transferred.

## 2. The actual quadratic debit and its physical consequence

Independently of these permutations \(r_j\notin
\operatorname{Ann}(E_8)\): the intersection of that true
annihilator with \(K\) is only \(\mathbb Rh\), whereas
\(h_{18}\ne0=(r_j)_{18}\). Its true advance belongs to
\(L_5\). If it has no degree-two head coefficient, then
\(r_jA\in L_4=\operatorname{Ann}(E_7)\), so \(r_j\)
kills every unary extension of a grade-seven input.

For branching grade-eight rooted vectors, use the true
solitary flags \(F_3=\mathbb Rd+\mathbb Rv\),
\(F_4=\mathbb Rd+vP_1(C)\), \(F_5=\mathbb Rd+
vP_2(C)+\mathbb Rm_0\), \(F_6\subset\mathcal G\),
where \(v=Ad,\ m_0=A(Cv)\). The polynomial model
components are scalar marks on a fixed fibre.
The split \(1+7\) is such a mark on true \(E_7\).
In \(2+6\) the other possible factor \(d\) is the
local separate \(d\)-indicator times its nonzero
constant, and \(E_6\) restricts to constant reads
there. In \(4+4\) and \(3+5\), \(v^2\) is in true \(F_6\),
the \(d\)-parts are likewise local, and the only
remaining product is \(v\odot m_0\) in \(3+5\).
The constant factor and lower grades are already
covered by \(r_j E_7=0\).

Off \(p\), \(v=wR(c),m_0=wM(c)\) on the actual
nondirty reads. At a root of \(R\) their mixed product
is zero; at any other clock, the true local square
fit for \(v^2\) makes all nonzero \(w\)-amplitudes equal,
so the mixed product is a multiple of that localized
head and is killed by \(r_j\). At \(p\) with \(F(p)\ne0\),
the [actual two-class calculation](../erk12-nineteen-five-head-three-adjoint-noninvariant-eighth-row-fifteen/README.md#2-stationarity-must-be-detected-by-a-true-branch-at-a-fixed-p)
gives the same conclusion: the nonterminal nondirty
indicator is in the genuine \((v,m_0)\) plane, and its
two actual \(v\)-classes are separated by the true square.
The terminal, if \(p=1\), is distinct and the local
redundancy has no terminal read. Hence if the quadratic
coefficient were zero, a nonzero read of
\(v\odot m_0\) at the \(p\)-fibre with \(F(p)=0\)
is necessary to keep \(r_j\) nonzero on \(E_8\).
Since \(p\ne0\), this is a fixed interior clock.

Finally suppose \(j=16,\ A_{16,15}=0\) and the quadratic
coefficient is nonzero. The literal \((r_jA)_{15}=A_{16,15}\)
and strict support imply it is supported through 14.
The true unique annihilator at that prefix is \(\alpha\)
of the literal-prefix theorem, with \(\alpha_{14}\ne0\).
Thus \(r_jA\) is a nonzero multiple of \(\alpha\). Its
original 14-read is \(A_{16,14}+(r_j)_{15}A_{15,14}\),
so when \(A_{15,14}=0\) the direct tap \(A_{16,14}\)
is nonzero. This does not presume the adjacent swap is
available on a coincident fibre.

All statements use exact written grade and original
tableau algebra. There is no new arithmetic replay,
Lean result, or unrestricted real lower-bound increase.
