# Real DIRK14 M6 (1,2): both late genuinely nongrid signed copies require three preceding propers

**Scope.** Real ordinary lower-triangular order-14 Runge–Kutta
with 19 physical rows, full \(E_{11}\), original \(E_7\to E_8\)
M6 gain, \((k,z_{\rm rank})=(1,2)\), nonzero numerical \(q\)
pools, nonlocal cubic \(d\), zero numerical \(bw\) pools,
true \(F_4=U_f\), and \(h=e=2\) with two genuinely mismatched
proper shared heads. At the actual distinct genuinely nongrid
reverse-core clock \(\theta\), suppose the signed ordinary
copies \(p<j\) have both nonzero opposite ordinary weights
and both are forward later than \(i_3\), the third proper
weighted forward row. The genuine reverse chronology then
requires **exactly three proper weighted rows before
its second signed copy \(p\)**.

The [original tail and short prefix](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-short/README.md)
proves that there are four proper ordinary weighted rows
through the end of this reverse tail at \(i_3\), all
distinct, with \(i_3=13-\eta,\ 0\le\eta\le2\);
the other raws are the terminal, the two signed copies,
and the \(\eta\) off-clock ordinary-zero \(d\)-live exteriors.
In particular \(p\) comes strictly before the fourth
proper weighted row \(i_3\) in reverse, so there are at
most three proper predecessors. The same proof excludes
zero or one, by the two paid low scalar primitives at the
actual signed pair, even with intervening exteriors.

With exactly two preceding propers, write their actual
clocks \(a,b\), let \(c\) be the next proper after \(p\),
and keep the order of \(j,a,b\) literal. There are three
mutually disjoint cases:
1. \(\eta=0\). The
   [no-exterior result](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-two-proper-no-exterior/README.md)
   treats all three orders of \(j,a,b\) and the true original
   two proper rows after \(p\).
2. \(\eta>0\) and some exterior precedes \(p\) in reverse.
   The [interposed result](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-two-proper-interposed/README.md)
   treats the first such raw, with either position relative
   to the third distinct weighted debut.
3. \(\eta>0\) and no exterior precedes \(p\) in reverse.
   The [after-repeat result](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-two-proper-exterior-after-p/README.md)
   treats the first exterior on either side of \(c\).
   The first exterior cannot be the proper row or the
   signed repeat itself, by individual weight support.

Thus exactly two proper predecessors are impossible.
No physical row is projected, reordered, or removed in
this dispatch; even the scalar same-clock grouping leaves
both actual signed reads in their respective proofs.
The three-proper remainder, one-late or earlier signed
pair geometries, numeric endpoints, and other charts
remain outside this result. No new unrestricted stage
bound follows.

The dispatcher replay verifies the precise source and
receipt bytes for all four mathematical inputs.
Replaying each child separately with either standard or
direct arithmetic is supported by those inputs' own scripts.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

