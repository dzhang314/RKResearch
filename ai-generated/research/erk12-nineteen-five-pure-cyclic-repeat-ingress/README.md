# Repeated active clocks in the cyclic ERK12 \((5,7)\) chart

**Result.** For real strict width nineteen with ordinary rooted order
twelve and \(f_5=5,f_6=7\), assume exact nonaligned cyclic
\(W=\ell P_4,\ \ell=bA-b(I-C)\).
Allow arbitrary repetitions among physical \(\ell\)-active sites.
There are at most fifteen such sites. The number of their distinct
labels is either seven (all \(\ell\)-pools zero, seven pairs or six
pairs and one triple), or at least twelve. In the former case a
genuine grade-five pure is detected by every separate pool, and
the joint pool image of \(F_5\) has rank one.
If instead every \(\ell\)-pool is nonzero and all the active
same-clock peers coincide on actual grade-five profiles, an exact
order-preserving affine normalization reduces the tableau to the
[distinct active chart](../erk12-nineteen-five-pure-distinct-active-reduction/README.md)
(with exactly fourteen active labels, the one-spill remainder).
No general repeated-clock exclusion or width improvement follows.
The real interval remains **19–21**.

Use grades equal to rooted size minus one, \(C\) the physical clock
diagonal, and \(P_j\) scalar polynomials through degree \(j\).
The true ranks are \(L_j=\ell P_{j-1}\) for \(1\le j\le5\).
There are at least six active labels: fewer could not support rank
five or would make \(L_5=W\) invariant. In the latter case the true
recurrence would give \(\dim(L_6/L_5)\le2\), since \(L_4 A\subset L_5\).
This contradicts the
[lagged invariant three-fold gain](../erk12-nineteen-minimal-sixth-backward-dispatch/README.md#2-invariance-at-genuine-minimum-grade-five-is-impossible),
which uses only the ordinary moments and minimum backward ranks
for this exclusion, not any particular forward pure rank.

## 1. Paid quiet quartics and the active census

The
[minimum-fifth quiet theorem](../erk12-nineteen-minimal-fifth-repeat-quiet/README.md)
applies with these ranks even when active clocks repeat:
all quiet living stages have clock one.
The argument of §1 in the distinct-active proof that
no nonzero grade-five scalar model can be supported on
quiet coordinates uses only this statement: pair against
\((1-C)p(c)\) and use the real positive integral
\(\int_0^1(1-X)p(X)^2\,dX\).
No existence of a quiet living site is needed here.

For any \(u\in F_4\), the true \(\ell\odot u\in W\)
fits a numerical polynomial of degree at most four
on the active physical sites. Subtracting \(u\) from
that scalar polynomial gives the quiet scalar test,
so the fit is zero. Thus \(F_4\) is supported only
on quiet sites, and \(b\odot F_4\subset W\) makes it
zero on quiet living as well. Hence \(F_4\) is on
usable quiet raw **nonorigin** axes.
Its rank is at least three by the low pure floor
and true Hermite growth. If there are only three
such axes, it is their coordinate plane, contradicted
by the
[actual two-row opening gate](../erk12-nineteen-five-pure-distinct-active-reduction/README.md#3-a-literal-quartic-coordinate-three-plane-is-impossible).
That gate did not use distinct active labels.
Thus there are at least four usable quiet raw
axes, leaving at most fifteen active sites.

Let \(m\) count active numerical labels, and
\(\ell_\gamma\) be the actual row supported
at an individual such label.
The true \(\ell P_{10}\boldsymbol1=0\) moments
imply either all separate pools \(\ell_\gamma1=0\),
or at least twelve of them are nonzero.
In the all-zero case each active label uses at least
two physical reads, so \(6\le m\le7\).
We next exclude the entire six-label case.

## 2. Six balanced labels are impossible; seven are all seen by the quintic flag

For any true \(v\in F_5\), the eleven-grade payment
\(1+5+j\le11\) for \(j\le5\) gives
\[
             \sum_\gamma \gamma^j\ell_\gamma v=0.
\]
If \(m=6\), all six \(\ell_\gamma v\) vanish.
Each local row then separately annihilates the genuine
room
\[
          E_6^0=P_6(c)+F_5+CF_5 .
\]
Indeed \(P_6(c)\) is clock-constant and the local
\(\ell\)-pool is zero; the \(CF_5\) read is just its
clock times the \(F_5\) read.
There are six independent localized rows.
If \(F_6=F_5+CF_5\), they would belong to
\(W\) or exceed its rank, impossible. Otherwise
\(V=F_5+CF_5\) has rank six: \(F_5\) cannot be
invariant by the true gain \(f_6-f_5=2<3\),
and the full spread has at most rank seven.
The genuine scalar separation through grade six
gives \(E_6^0\) rank thirteen, so the six local
rows are its **whole** annihilator, which is invariant.
Therefore \(E_6^0\) is clock invariant.

For \(v\in V\), each physical single-clock projection
of \(v\) is now true \(E_6^0\).
Its origin anchor is zero (localization at any
clock preserves the original pure origin read).
Its ordinary pool at its clock is zero:
\(b\odot F_5\subset W=\ell P_4\) gives zero
pooled \(b\)-read at each label of an actual
\(F_5\) vector, using the balanced local \(\ell\) pools.
The same holds for \(CF_5\), or at any label
outside support of \(\ell\).
Hence this localized vector is truly pure, by
its origin and six exact ordinary moments.
Since \(E_6^0=P_6(c)\oplus V\) by the true
separation, the localized vector is in \(V\).
Thus \(V\) is a genuine invariant intermediate
between \(F_5,F_6\), contradicting the same
forward gain-three lower bound. This excludes
\(m=6\) in either clock-growth case.

If \(m=7\), the map \(F_5\to\mathbb R^7\),
\(v\mapsto(\ell_\gamma v)_\gamma\), lands in the
one-dimensional annihilator of the six Vandermonde
rows \(P_5\). It cannot be zero: otherwise the same
seven independent local rows would annihilate
\(E_6^0\) whose annihilator has rank at most six.
An element of that one-dimensional Vandermonde
kernel other than zero has all seven entries nonzero
(delete one label and the remaining six columns
are independent). Thus a single genuine grade-five
pure has a nonzero pooled read at **every** active
label, which forces a difference of genuine
grade-five profiles on each repeated active fibre.
With fourteen or fifteen physical active sites,
the stated pair/triple multiplicity census follows.

## 3. Passive repeated fibres with nonzero pools can be normalized exactly

Suppose all \(\ell\)-pools are nonzero and the
actual active same-clock peers agree on \(E_5\).
For any two active peers \(i<j\) at one of these
clocks with \(\ell_i+\ell_j\ne0\), set
\(a=\ell_j/(\ell_i+\ell_j)\ne0\).
Replace only row \(j\) of the identity by
\((1-a)e_i^*+a e_j^*\), calling the lower-triangular
matrix \(M\). It fixes the constant and commutes
with \(C\). Transform \(A'=MAM^{-1}, b'=bM^{-1}\).
This preserves exact ordinary rooted order
through twelve, not just the scalar tests.
In the true rooted induction each child advance
transforms by \(M\); among factors in any root
product of total grade at most eleven, at most one
has grade greater than five. The others agree
on the two physical peers, so the affine row
commutes with their product even when the
remaining factor has a high arbitrary value.
All other rows are unchanged. Thus the true rooted
vectors are their \(M\)-images and the new elementary
weights exactly equal the old ones.

Since \(M\) commutes with clocks, its exact
reflected residual is \(\ell'=\ell M^{-1}\).
It has \(\ell_i'=0,\ \ell_j'=\ell_i+\ell_j\).
Likewise the true flags are transported, including
\(W'=W M^{-1}\) and all genuine \(F_j,L_j\).
The active peers still agree on \(E_5\) because
\(M\) fixes all its vectors. On each active fibre
with nonzero total, a pair with nonzero sum
exists whenever more than one peer remains:
if at least three nonzero entries had all
pair sums zero, the last two of three would be
equal and sum nonzero over the reals.
So the actual transformation can be repeated
until each label has exactly one active stage,
without changing its nonzero total. Interleaving
with other clocks causes no new nonstrict tap
because every row change is lower triangular.
The distinct-active proof now applies to this
normalized actual tableau, not to a formal
pooled chart. It is not a normalization for
pairs that disagree at grade five or for zero
pooled fibres.

[RepeatIngressBudget.lean](RepeatIngressBudget.lean)
checks the finite label and rooted grade counts
on stock Lean; the invariance and exact rooted
normalization are written.
