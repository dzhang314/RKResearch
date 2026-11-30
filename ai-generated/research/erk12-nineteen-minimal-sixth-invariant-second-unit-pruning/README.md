# A late equal-phase donor releases the first-residual coordinate of an ERK12 unit cohort

**Result.** Consider the entirely-unit \(K=L_2\) branch of
the real strict width-nineteen ERK12 minimum invariant-second
chart with \(f_5=5,f_6=6,\ r=2,f_4=4\). Let
\(\ell=bA-b(I-C)\ne0\), and let \(j\) be its last physical
support coordinate. This branch is impossible if \(b_j=0\),
or if any later original unit stage \(s\) has \(b_s\ne0\)
and agrees numerically with \(j\) on genuine \(E_5\).
The second case includes the literal terminal when it
shares that phase. No other late-peer equality is assumed.
This gives a genuine width-eighteen pruning, not a complete
nonstationary exit or a change of the **19–21** interval.

Use grade equal to rooted size minus one. The
[entirely-unit reduction](../erk12-nineteen-minimal-sixth-invariant-second-stationary-complete/README.md#3-the-remaining-entirely-unit-case-must-have-a-genuine-new-advance)
shows that \(K^\perp\) is a coordinate algebra with either
one unit triple or two unit pairs as its only nontrivial
classes. Their members have equal genuine \(E_9\) reads
within each class. In particular a class containing \(j\)
has another original member \(k<j\) with
\(\ell_k\ne0\), since \(\ell\) kills that class's indicator
and \(j\) is the last support coordinate. Thus \(j,k\)
agree through actual grade five, and both are unit.

## 1. A rank-one first-residual reconstruction only needs grade ten

The actual row \(\ell\) kills \(E_{10}\) by its genuine
grade one. Its kernel is clock invariant, and its original
coordinate relation solves the \(j\)-th read in terms
of earlier reads at the same clock. Retain all other
coordinates with restriction \(\pi\) and reconstruction
\(S\), so \(S\pi\) is the identity on \(\ker\ell\) and
\(S\pi\mathbf1=\mathbf1\). Then \(\pi A S\) is strict.
For every rooted tree through grade eleven, its new
retained numerical read equals \(\pi\) of the actual
old read: each child used in a root factor has grade at
most ten and therefore reconstructs exactly; restriction
preserves componentwise products of those factors.
This does not assume that \(E_{11}\) is in the kernel.
If \(b_j=0\), the retained ordinary output weights
evaluate every such vector exactly, giving order twelve
in width eighteen and contradicting the real floor.

## 2. One true rooted shear can make that deleted ordinary weight zero

Suppose \(s>j\) is an original unit stage with \(b_s\ne0\)
and genuine \(E_5\) equality with \(j\). Change only
row \(s\) of an identity change-of-coordinates matrix
to
\[
             e_s^{\mathsf T}
                 +(b_j/b_s)(e_j^{\mathsf T}-e_k^{\mathsf T}).
\]
Call the resulting unit lower-triangular matrix \(M\).
It fixes the constant, commutes with the clock diagonal,
and preserves strictness of \(A'=MAM^{-1}\).
The ordinary weight row becomes \(b'=bM^{-1}\), with
\(b'_j=0\). The true first residual is unchanged:
\(\ell'=\ell M^{-1}=\ell\) since \(\ell_s=0\).

This conjugation preserves every genuine rooted numerical
vector through grade eleven, transformed by \(M\).
Induct on the tree. The transformed child factors after
an \(A'\)-advance are exactly \(M\) applied to the
original child factors. Off \(s\), products commute with
\(M\) identically. At \(s\), any factor of grade at most
five has equal actual numerical values on \(s,j,k\),
by the two genuine equalities; the linear combination
of its three copies is unchanged.
At total root grade at most eleven there can be at most
one factor of grade greater than five. Thus for the whole
product, the common lower factors pull out of row \(s\)'s
linear combination, proving exact equality. The leaf's
constant is preserved. It follows that
\(b'\Phi'(t)=b\Phi(t)\) for every order-twelve tree.
This is an actual strict ordinary width-nineteen
conjugation; it is not a resemblance of linear moments.
Since \(b'_j=0\) and \(\ell'=\ell\), apply §1 to obtain
the impossible width-eighteen ordinary order.

As one explicit subcase, if the entirely-unit comparison
has just one retained unit cohort representative and the
literal unit terminal, and the compressed \(W/K\) has a
localized row there, that row is a nonzero contrast of
the two retained unit reads (it kills constants and has
nonzero terminal coefficient). Thus their original \(E_6\)
reads agree after reconstruction, and all members of the
cohort have the same \(E_5\) read as terminal.
The shear applies with literal terminal \(s=19\).
Other additional retained unit phases and nonlocalized
accessory charts are not asserted to satisfy this guard.

[UnitPhasePruning.lean](UnitPhasePruning.lean) checks the
grade budget and exact scalar product identities using
stock Lean. The rooted transfer is written.
