# Excluding exactly eight internal zero weights on the actual real width-18 minimum-axis chart

Consider the original strictly lower triangular order-12 tableau with 18 stages over the reals. Assume the pure rank at grade six is six, the coordinate of the last nonzero weight lies in the grade-six tree space, and the entire grade-six zero space is killed coordinatewise by the weights. Then there are at least nine zero weights after omitting index zero.

## Exact scope and indexing

Write the original vector of output weights as b, with Lean stage indices 0,...,17. Precisely, the theorem counts the set {j in {1,...,17} : b j = 0}. Index 0 is deliberately removed, no matter whether b 0 vanishes. Our previously proved original-tableau last-active theorem gives t = 17, and LastActive includes b t ≠ 0. Consequently the nine vanishing entries are actually among zero-based indices 1,...,16, or conventional stages 2,...,17. These are zeros of individual original output weights, not zeros of block sums and not coordinates of any transformed method.

In addition to strict lower triangularity and the rooted-tree order-12 equations, all three hypotheses below are essential parts of the statement as formalized:

1. The real dimension of zeroSpace A 6 is six (WidthPureRank A 6 = 6).
2. If t is the last nonzero original output weight, the stage coordinate vector e_t belongs to treeSpace A 6.
3. zeroSpace A 6 is contained in ker(diag b): for each v in that subspace and every original index j, b j * v j = 0.

No claim here removes any of these hypotheses; none asserts a minimum number of stages above eighteen.

The new branch of the proof is the possible third living donor at index 11 (zero-based). Its first three distinct interior scores label three ordinary quadratic corrections. All three leading coefficients have the same scalar multiple of the fixed Lobatto primitive. This cancels the quadratic term in a suitable difference. A cleared divided-difference identity for three still-unopened scores gives two constraints after the second donor and one after the third. Their coefficient matrix is exactly one of the sixty certified real matrices. Its kernel cannot contain the actual first quadratic, whose diagonal cardinal primitive is nonzero. All column selections and omissions are checked on the actual original stage ordering.

The public exclusions at the other candidate cuts complete the exact-eight exclusion. The separate public lower bound of eight then yields at least nine. This result is not an 18-stage impossibility in general: it does not rule out other rank/axis strata, raw counts above eight, or partially raw pure spaces.

All five printed scalar, physical, and cardinality endpoints use only propext, Classical.choice, Quot.sound. The final dispatcher required the explicit public Internal module; the log segments include only successful checks of the frozen exact sources. Use PUBLIC_DEPS.tsv as well as CHAIN.tsv.

Standalone Lean 4.36.0; bounded serial 30s per module, -j1 -M2200, default logical limits. For replay, supply the exact modules listed by CHAIN.tsv on LEAN_PATH, then compile ORDER.txt in sequence.

    sha256sum -c SHA256SUMS
    out=$(mktemp -d)
    export LEAN_PATH="$out:$LEAN_PATH"
    while read -r m; do
      timeout --kill-after=2s 30s "$LEAN" -j1 -M2200 --root=. -o "$out/$m.olean" "$m.lean" || exit
    done < ORDER.txt

## Full independent replay

From the repository root, use REPLAY_NEW.tsv in order for the 21
new modules, and REPLAY_PUBLIC.tsv to locate and check the 12 directly
imported prior sources. The three tab-separated columns are module,
SHA-256, and repository-relative file. Compile into an empty output
directory, with only that directory and the already compiled baseline
and pinned mathlib dependencies on the Lean import path. The baseline is
pinned in BASELINE.txt; the mathlib revision used for the real-valued
proof is fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
