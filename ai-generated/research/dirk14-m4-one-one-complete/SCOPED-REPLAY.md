# Reading and replaying the one-axis-per-side proof

Start with the [case proof](README.md). Two previously published results
give the needed local ingress without using the stronger historical
dispatcher branches:

* [Fifth-rank four forces a two-dimensional forward core](../dirk14-m4-fifth-rank-four-no-escape/README.md).
  Thus it cannot occur in this one-forward-axis case.
* The [zero-pooled reverse-head argument](../dirk14-m4-zero-pooled-reverse-head/README.md)
  in §3 excludes zero pools with one forward axis.

For the high-head reduction, run `bash replay.sh` in the
[one-core high-head directory](../dirk14-m4-rank-three-one-core-high-head-exclusion/README.md).
It replays the five fixed interpolation, rank, factor, and resultant
inputs. This route uses only §1 of the [low reverse-trace proof](../dirk14-m4-rank-three-one-core-low-reverse-traces/README.md)
for its Cauchy residue. The literal tail proof establishes the needed
chronology and the nonzero weight at original stage 18 directly; it does
not require the unrelated two-read folding application.

The older source map also lists other surplus branches and applications
outside this case. Their proofs are not dependencies of this exclusion
and are not part of this release. The case replay and the high-head
arithmetic replay were independently run. The five stock Lean modules
used by the case replay passed 4.34.1, 4.35.0, 4.36.0, and 4.37.0-rc1.
They verify local arithmetic, not the full case theorem.

Eight older arithmetic files in the supporting packets now use Lean's
module syntax. Their theorem statements are unchanged; the manifests
pin the modular sources.
