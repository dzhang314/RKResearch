# Unrun independent reconstruction of the five weighted-coordinate polynomials

This is a separate source packet from the [fixed evaluation source](../dirk14-width-twenty-low-fifteen-nineteen-eight-weight-literal-origin-one-exterior-all-live-weighted-fourth-guarded-norm-p19-weighted-coordinate-evaluation/README.md).
It imports only that packet's exact common input validator, never its value
evaluation modes. No reconstruction can start without an exact complete,
ordered paired ledger for the unchanged evaluation manifest; a successful
slice-0 pair alone is insufficient. No authority to run this phase is
conferred by an evaluation request.

## B. Separate global reconstruction and pointwise validation

The reconstruction ignores loose value files. It needs a
paired ledger of all 24 complete slices:
~~~text
PAIRS.json
slice-00-values.stdout
slice-00-values.stderr
slice-00-direct.stdout
slice-00-direct.stderr
...
slice-23-values.stdout
slice-23-values.stderr
slice-23-direct.stdout
slice-23-direct.stderr
~~~
The JSON top-level fields are the **unchanged source manifest
SHA-256** and the ordered \(\texttt{slices}\) array. Each
entry has \(\texttt{slice}\), \(\texttt{exit_codes}=[0,0]\),
\(\texttt{stdout_sha256}\) (the common literal hash) and
\(\texttt{stderr_sha256}\) (the two empty-stream hashes).
Require full positional coverage, both complete matched
stdout bytes, independent identifier checks, canonical
row serialization/hashes, all pinned imports, and the scalar
product identities at every parameter. The actual source
manifest in this ledger is immutable; a new receipt should
pin it instead of changing it.

One separately approved **reconstruct** invocation under
the same 60-second cap verifies the ledger, fills the five
grids with \((T^{19}-T)\bar S_g\), and uses both pinned
finite transforms (Bluestein convolution and mixed-radix)
with the fixed 6858-point multiplicative domain. The 19
prime-field values of this product are prescribed zeros,
even at clock-bad fibers: no quotient is evaluated there.
The 2280 exact cubic representatives and their two
conjugates fill the other points independently for each
coordinate; require every argument present once.
All five priorities have product degree at most 6380,
below the transform period. Check coefficient equality,
base-field descent, no above-cap terms, the prime-field
zeros, and exact monic division by \(T^{19}-T\).
Independently re-evaluate each quotient at all 2280
parameter representatives and compare the supplied values.
Conjugation then covers the nonprime grid. No value
evaluator runs during reconstruction.

The result is a bank header with the original evaluation
manifest hash, the independent reconstruction manifest hash, the ordered full paired-stdout ledger hash,
the five explicitly ordered names, degrees and each
coefficient-array hash, plus a digest of the ordered
five-polynomial bank including their names and degrees.
The five full coefficient rows follow. The full receipt
must preserve these bank rows and both streams. No CRT,
K, or residue exclusion is performed in either value or
reconstruction mode.

## C. Separate future CRT phase

The [CRT handoff](CRT-HANDOFF.md) is a source-only contract for a separate
projective screen *after* a sealed reconstruction. It prescribes unit,
descent and exact-rank stop conditions that do not silently drop factors.
No CRT or K implementation is executed or authorized by this package.

~~~sh
sha256sum -c SHA256SUMS
# Only after separate approval and complete dual exact ledgers:
bash reconstruct.sh /path/to/paired-ledger
~~~
