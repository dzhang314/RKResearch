# Real DIRK14 M6 (1,2): no guarded both-late opposite-weight nongrid pair

**Scope.** Original real ordinary lower triangular RK of order
14 on 19 physical rows, full \(E_{11}\), actual M6 gain
\(E_7\to E_8\), \((k,z_{\rm rank})=(1,2)\), nonzero numerical
\(q\)-pools, genuine nonlocal original cubic \(d\), zero numerical
\(bw\)-pools, and actual \(F_4=U_f\). Assume \(h=e=2\) with
both fixed proper shared heads genuinely mismatched. At the
distinct genuinely nongrid reverse-core clock assume there
are two actual nonzero opposite ordinary weights and both
physical rows occur forward later than \(i_3\), the third
actual fixed proper weighted row. This excludes the whole
specified **both-late** chart. It does not exclude a signed
pair with at least one physical copy forward earlier than
\(i_3\), a different rank or head geometry, or a width-19
ordinary DIRK tableau in general.

The
[original physical tail](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-short/README.md)
gives \(i_3=13-\eta\), \(0\le\eta\le2\), where \(\eta\)
counts the actual off-pair ordinary-zero signed-live
exteriors forward later than \(i_3\). Its reverse
prefix consists exactly of the literal terminal, four
proper ordinary raws including \(i_3\), the two distinct
raw copies and the \(\eta\) ordinary-zero exteriors.
The
[short-pair dispatcher](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-two-proper-complete/README.md)
excludes fewer than three proper weighted predecessors
of the second actual copy. The fourth proper is
\(i_3\), which follows both copies in reverse. Hence
exactly three are before the second copy. This does
not constrain whether the first copy is first, second,
third, or fourth among the four distinct nonzero
weighted debuts. Nothing is inferred from numerically
ordering the abscissae.

* \(\eta=2\) is excluded by the
  [actual two-exterior chronology and primitive comparisons](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-two-exterior-complete/README.md).
* \(\eta=1\) is excluded by the
  [original four-proper rank obstruction](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-one-exterior-four-proper-rank/README.md),
  regardless of the exterior's placement or whether its
  reflected clock is zero.
* \(\eta=0\) is excluded by the
  [original five-proper and through-repeat rank proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-nongrid-both-late-three-proper-zero-exterior-projective-complete/README.md).
  Its true higher local shift is used only in the
  grade-seven band, and the individual pure-copy read
  comes only from the distinct grade-five band with
  no local term. Its synthetic boundary rank accounts
  for every homogeneous coordinate direction needed
  for the characteristic-zero obstruction.

The pins identify the direct join. Its replay verifies
the exact input manifests and reports this scope; the
individual arithmetic packets have their own complete
standard and direct replays. The historical withdrawn
fourth-copy-only argument is not a dependency, and no
stage bound is changed here.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
