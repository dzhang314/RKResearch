# Seven literal old rows with two genuinely nonflat proper repeats

This is a new exact real **old bank**, not a 20-stage
DIRK14 upper. Its two repeated dirty clocks differ physically,
and its clean singleton has a distinct clock. It has a genuine
degree-four decoder, exact through rooted size five, and two
literal integrated evaluations whose physical old profiles
are pure through size seven. The actual pure residual ranks
through sizes 5, 6, 7 are **0, 3, 5**, so ordinary clean
completion has a three-mode restoration burden and does not
gain the hoped-for rank slack.

Let \(l,r=(5\mp\sqrt{15})/10\), \(s=1/2\).
The exact chronological clocks are
\[
                        0,l,r,s,l,r,1 .
\]
The two old integrated copies are 0 and 1. The nonzero
dirty heights \(h=A c^2-c^3/3\) on the two physical copies
of \(l\) and \(r\) differ by exactly a factor of two.
The singleton at \(s\) is clean at the cubic primitive.

The first proper \(l\) is trapezoidal. Its height and the
height of the first \(r\) determine the usual two affine
ratios for the physical scalar cubic read and for \(Ah\).
At \(s\) its pure scalar row on \(0,l,r,s\) fixes the
first \(r\) height from the actual marked read \(Ah=0\).
The first nonflat repeat splits its total scalar tap at
\(l\) to pay the true marked \(h\) read. At the next
repeat, the two split taps at \(l,r\) have separate
live differences; use them to pay that same marked
read and a specified \(A(ch)\) value.

The final old row is Gauss-3 (exact through scalar degree
five) on \(l,s,r\), with aggregate taps
\(5/18,4/9,5/18\); both endpoint taps are zero. At the
repeated groups split these totals to give zero weighted
height, hence to kill \(h,ch,c^2h\) exactly. The spare
\(A(ch)\) value on the last repeat is chosen to make
its comparison at the final old row exact.
The replay checks the actual independent features
\(P_4,h,ch\), both old evaluation/primitive row identities
on all seven old input coordinates, and all 85 original
old rooted profiles through size seven. It uses exact
arithmetic in \(\mathbb Q(\sqrt{15})\).

In addition the two low size-six restore modes from
\(D(Ac^4-c^5/5)\) and \(D(A(ch))\) are independent.
Their primitives span \(B^2P_1\) for \(B=X(X-1)\);
the exact pair determinant is a live constant times
\(B^4\). Thus a plain first-forward new row with just
its own diagonal cannot make both reads pure at an
abscissa different from the old copies. This obstruction
motivates **physical zero-mass helpers** rather than an
unverified one-row restoration.

The [verified width-21 method](../dirk14-twenty-one-restored/README.md)
uses eight old rows and one size-six restore; this bank
frees one old slot while introducing two additional real
restoration directions. It is not a deletion from that
method.

    python3 -B replay.py
    sha256sum -c SHA256SUMS
