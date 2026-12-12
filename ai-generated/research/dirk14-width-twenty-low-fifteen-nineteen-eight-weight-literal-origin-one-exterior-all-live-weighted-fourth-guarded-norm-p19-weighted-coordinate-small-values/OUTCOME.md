# Exact four-residue weighted-value receipt

The one authorized retry used manifest
`5deec0db43af1b0308a5873e2d735f2f31e0a2f7b0c5f1f73d286f375dc588c1`
and corrected only the old-value receipt hash in the
original draft. The five live mathematical inputs and all
their entries checked. The corrected source, launcher,
pin table, proof and plan are unchanged in this seal.
The failed original run is preserved separately; it
stopped at its misspelled checksum before role arithmetic.

In 2.011 s, both the grouped inverse-sum computation
and the direct prefix/suffix sum computed the same five
weighted values, in the fixed cubic field, at exactly
the old parameters \((0,0,2),(0,0,9),(0,0,14),(0,0,17)\).
Both old and structural norm values matched their
independent pinned receipts. The direct path checked
all 1680 listed roles; the grouped path represented the
same 1680 roles via 116 unordered group representatives
and 348 explicit third choices. The value-array digest is
`87355b2ffc46503c6b60667afeef3443a8b9918de5f358bf219cc4fa083dcc47`.

The exact common stdout digest is
`85118ee74a522ef1433e841dfcbb6c51c224b6d25e34d7cbc0172781dd6ee3b0`;
stderr is empty. The 25-second cap and sample set were
not expanded. No actual interpolation, new grid,
CRT coordinate recovery, rank arithmetic, fifth companion,
or residue exclusion was run or verified by this receipt.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash weights.sh | diff -u expected.txt -
~~~
