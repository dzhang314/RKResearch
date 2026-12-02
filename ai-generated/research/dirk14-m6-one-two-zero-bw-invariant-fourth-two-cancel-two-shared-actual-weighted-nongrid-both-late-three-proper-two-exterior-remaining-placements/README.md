# Real DIRK14 M6 (1,2): remaining two-exterior placements with three proper predecessors

This is a scoped dispatcher, not a stage-count theorem.
Use the original real 19-stage order-14 chart in
[the two-exterior ingress](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-two-exterior-ingress/README.md):
full \(E_{11}\), original M6 \((1,2)\), nonzero numerical
\(q\)-pools, nonlocal \(d\), zero numerical \(bw\)-pools,
true \(F_4=U_f\), and two genuinely mismatched proper
shared heads. Both opposite nonzero ordinary signed
copies are forward later than \(i_3\), at an actual
genuinely nongrid reverse-core clock. There are
exactly three proper predecessors of the second copy
\(p\) and precisely two exterior heads in reverse
before \(i_3\). Write \(R,S\) for the third and
fourth distinct nonzero weighted debuts in true
reverse order; the earlier signed copy \(j\) is
one of the first four such debuts.

The ingress proves no exterior before \(R\), and
the finite cubic restriction on the actual core
clock. If both exteriors were after \(p\), the
earlier signed copy \(j\) could be the first,
second, third or fourth distinct nonzero weighted
debut. These positions are respectively excluded by
[the first-position paper](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-two-exterior-first-copy-first/README.md),
[the two middle positions](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-two-exterior-first-copy-middle/README.md),
and [the fourth-position paper](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-two-exterior-first-copy-fourth/README.md).
They share only the physical absence of an exterior
through the repeat; their actual other low equations
are distinct and respect all signed weights.
The separate
[two-before-fourth paper](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-two-exterior-both-early/README.md)
excludes both exteriors before \(S\), either by the
two genuine primitive polynomials or the exact
degree-four \(N\ell\) obstruction when \(j=S\).

Consequently at least one exterior occurs before \(p\)
and at most one before \(S\), and no exterior occurs
before \(R\). These claims enumerate every excluded
timing, retaining the literal third and fourth
weighted debuts, without any numeric ordering of
their abscissae. The survivors are:
1. Exactly one exterior between \(R,S\), with the other
   later than \(S\), either before or after \(p\).
2. Both exteriors after \(S\), with at least one
   between \(S,p\).

In survivor 2 the
[fourth-contact and pure-opening paper](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-two-exterior-fourth-pivot-and-pure/README.md)
gives two further limited facts: the actual affine
signed equation for the fourth ratio has a nonzero
linear coefficient, and the four literal pure opening
ratios cannot feed the first exterior. These are not
a contradiction for the general two remaining types.
Nothing in this join handles \(\eta=0,1\), other signed
pair arrangements, rank cells, or the unrestricted
real stage question.

The replay pins the exact six source/receipt inputs.
Each arithmetic child supports its own independent
standard and direct checks.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

