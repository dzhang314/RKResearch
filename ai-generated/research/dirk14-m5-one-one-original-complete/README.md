# Original real DIRK14 width 19: the M5 cell (k,z)=(1,1) is impossible

**Exact scope.** No real ordinary order-14 lower triangular
RK tableau on 19 physical stages with full E11 and its
double gain E8→E9 has one-dimensional actual reverse and
forward clock-invariant cores. This closes the original
M5 rank cell (1,1), including the earlier polynomial
identity alternatives. It is not a proof about different
gain placements, a new unrestricted stage bound, or a
claim about arbitrary coefficient fields.

## 1. Original bands and the only entering cubic

From §§1–2 of the
[original full-E11 dispatcher](../dirk14-width-nineteen-full-eleven-dispatch/README.md)
the true ranks e7,e8,e9,e10,e11 are 14,15,17,18,19 and
the original tableau has C(2), literal first zero row,
c_s=1, Ae_s=0, e_s∈E7 and b_s!=0. Work with the
actual M_j=Ann E_(13−j) and terminal-zero M7^0.
At k=z=1 the true bands are

    F6=Uf+w P3, F7=Uf+w P4, E8=P7(c)+Uf+w P5,
    M5=Ur+q P2, M6=Ur+q P3, M7^0=Ur+q P4;
    M3⊂Ur+Rq, M4⊂Ur+q P1.

The numerical clock closure D∞=Ann Ur has dimension 18,
with local traces (1,w,Uf); no E9/E10 equality is
claimed at this point. The literal terminal representation
is e_s=G(c)+u_s+w S(c), G=xD, deg S<=4. Its distinct
physical endpoint is never identified with a repeat
at numerical clock 1. These are the matching hypotheses
of §1 of the
[reverse/forward reduction](../dirk14-m5-reverse-core-zero-pools/README.md),
not of a two-reverse-axis upper or lower rank.

If q has all numerical pools zero, every raw supported
q-clock must have nonzero pooled qw by the exact local
trace and q orthogonal to Ur. The true M7^0 and F6 bands
kill its first eight moments, so at least nine such
labels are required. The literal terminal imposes S=0
using those nonzero qw pools. Only seven G roots and
at most one extra core clock from u_s can then support
such a label; 9<=8 is impossible. This argument also
allows a preterminal clock-1 block to be the one extra.

Thus q's numerical pool is nonzero and the ordinary
scalar pairings q P3 against P7(c) force at least twelve
nonzero pools. The clock closure gives at least nine
actual head labels for w (the numerical strip contains
its shifts through degree eight). If h=Ac²−c³/3 has nonzero head component, the
original backward cap F3⊂Uf+Rw permits rescaling w
to write h=w+γu for a generator u of Uf at its single
clock τ. Its true square h²∈F6 has form wP3(c)+νu,
deg P3<=3. At each active head outside τ, h=w and
the square gives w=P3(c) pointwise. At least eight
distinct off-τ head labels follow. The literal
terminal on them gives G+SP3=0, an identity by
degree at most seven. Degrees force P3 to be a fixed
cubic divisor of G up to scale. The genuine grade-four
contrast (C−τ)(P3(c)−h) kills the entire τ block;
off τ it is zero on heads and equals its scalar
model (x−τ)P3 on clean rows. It has at most five
supported fixed classes and meets the
[paid clean-class gate](../dirk14-m5-clean-class-zero-forward-core/README.md)
§1. No k=2 eight-label continuation is needed.

Hence h∈Uf. Its square in F6 localizes to Uf, so
h=μH for a single actual literal mask H of one clock,
μ!=0, by the real quadratic amplitude relation.
Use §§1–3 of the
[one-forward local fourth proof](../dirk14-m5-one-forward-local-fourth-reduction/README.md),
which permits k=1. It excludes f4=3 and gives actual
f4=2 and v=w L(c)∈F4, with L a nonzero constant or
affine polynomial. The precursor is the true Ah
after subtracting its mask component. Its true v²
has no scalar L6+L7 leak (it is terminal-zero), and
the mask coefficient vanishes (either w=0 on H or
the head factor vanishes at its clock and w varies).
Thus v²=w P(c), deg P<=5.

## 2. Both terminal identity cases before a literal duplicate

Put Δ=L²G+SP; deg Δ<=9. On every head label Δ
vanishes by the physical square and terminal, including
a head at a zero of L without division by its value.

* If Δ=0 identically with no active affine pole, the
  [one-reverse, one-forward no-active-pole proof](../dirk14-m5-one-one-local-identity-no-active-pole/README.md)
  excludes it. It permits both fifth ranks and a genuine
  ordinary multiplier mismatch; it does not presuppose
  ordinary head invariance, a literal class duplicate or a reverse flag
  match. Its two-cut product uses the actual quartic reverse
  cap M7^0, not the cubic cap from k=2.
* If Δ=0 identically with an active affine pole, the
  [one-reverse, one-forward active-pole proof](../dirk14-m5-one-one-local-identity-active-pole/README.md)
  excludes it, allowing physical mask overlap and both
  ordinary head-multiplier possibilities. The active pole
  normalizations are literal same-clock causal trace
  operations, not equivalence between two tableaux.

If Δ!=0, apply
[the local nonidentity proof](../dirk14-m5-one-one-local-nonidentity-chronology/README.md)
§§1–2 with the already established identities excluded.
For clarity, its use of saturation is not needed here:
write bw=u+qB(c) in true M6, and use bv∈M4 on at least
six different raw q-labels to get deg(LB)<=1. If B
is nonzero, at least eleven of the twelve nonzero
numerical q-pools would be head labels, forcing Δ=0.
Thus bw∈Ur. Also bH∈Ur by its true grade-three cap
and locality. If Hw!=0, the actual square and terminal on
the two varying mask amplitudes give L=x−τ, P=L P0,
S=L S0. Then G+S0 P0 vanishes at the at least eight
off-pole heads, exceeding degree seven; this again is
the excluded Δ=0. The remaining cell is pointwise
disjoint, not necessarily numerically disjoint.

The exact ordinary pools are now positive eight-node
Lobatto pools, by the local weighted terminal equation
and true scalar moments. The independent scalar traces
at its eight clocks, the one actual mask and one
head direction per head clock give exactly nine
head labels in the 18-dimensional numerical trace.
Hence Δ=tK, t!=0, where K is their monic hull.
There is one nonzero head amplitude at each label;
off a zero of L it is P/L². The active nonidentity
pole, if present, has one nonzero amplitude from
the terminal read, not a divided square. In
particular P and G have no common root. The numerical
trace is the actual algebra of 18 classes (8 cleans,
9 heads, 1 mask), so precisely one class has two
physical members. The ordinary b-masses of that class
may have opposite signs. The true signed qw
pools have the sharp weights η/K', η!=0, and class
signed weights at the cleans are obtained by the
Cauchy residues in the cited packet. Positivity is
used on *pooled ordinary* classes only.

## 3. Genuine E10 and the exhaustive chronological exits

The
[literal suffix proof](../dirk14-m5-one-one-invisible-literal-suffix/README.md)
first rules out a visible actual reflected cubic d by
paying the grade-ten product v times w P3 and testing
its sharp signed moments. Thus M3=Ur=R d, and only
**now** E10=D∞ really is the class-constant space.
The physical pair of copies i<j need not be consecutive.
The original reflectively first weighted nonzero tap
forces j=18, with i<17, and literal rows 15–17 proper
clean and row 19 terminal. The class sums used in
the remaining arguments retain earliest forward
representatives. They do not claim that deleting
row 18 preserves the original order. The
[exact raw cubic suffix](../dirk14-m5-one-one-raw-cubic-suffix/README.md)
supplies two genuinely live class taps, including the
case where the earlier member is physical row 16.

Let a,b be the first two proper clean representatives
in actual forward chronological order. Both exist
because there are six positive proper clean masses.
A head representative cannot equal either physical
index: head and clean are disjoint classes. A head
at that numeric clock may still precede or follow it;
all comparisons below are of physical indices.

1. The [second-clean cut](../dirk14-m5-one-one-invisible-late-head-exclusion/README.md)
   excludes any head first representative after b.
2. The [first-clean gap proof](../dirk14-m5-one-one-invisible-first-clean-gap-exclusion/README.md)
   excludes every head first representative strictly
   between a and b, with the first result as premise.
3. The [all-heads-early proof](../dirk14-m5-one-one-invisible-all-heads-early-exclusion/README.md)
   excludes the remaining chronology in which all nine
   head first representatives precede a, using separate
   zero and nonzero first-clean diagonals.

Therefore no (1,1) cell remains. These are paid original
full-tableau statements; neither the exact-order-13
deflation nor its grade-nine contraction obstruction
is required or used. The scope does not include M3,
M4, M6, or any real stage-bound strengthening.

## Replay

~~~sh
RK_M5_INPUT_ROOTS=PUBLIC:PRIVATE bash replay.sh
sha256sum -c SHA256SUMS
~~~

The replay checks each direct input manifest and all
its entries. PUBLICATION.tsv separates still-private
essential proofs and their executable dependencies
from public chronology. The endpoint packets have
their own exact Python and stock Lean receipts; this
is a proof join with no new scalar arithmetic or Lean
build. The optional cold-run argument executes the
identity parents and all three true chronology leaves
from public inputs and the named additions only:

~~~sh
bash replay.sh --cold
~~~

At the first identity parent the fixed no-pole input
uses the published module-first manifest. Its README
and replay arithmetic are unchanged from the earlier
private freeze. The second identity parent and this
join pin the refreshed first one.
