# Complete exclusion of the original saturated escaping nonzero-square local live (1,2) DIRK14 cell

**Exact theorem.** No original real ordinary lower triangular
19-stage order-14 Runge–Kutta tableau with full \(E_{11}\),
actual \(M_6\) double gain \(E_7\to E_8\), actual core ranks
\((k,z)=(1,2)\), both numerical \(q,bw\) pools nonzero,
actual local nonzero \(d=D_3\in U_r\), \(f_5=4\), an escaping
fourth, and nonzero second signed terminal quotient
\(\lambda_0\) exists. No unrestricted stage bound is
asserted.

The [original nonzero-square structure](../dirk14-m6-one-two-live-bw-local-saturated-nonzero-square-origin-and-amplitude-product/README.md)
puts the optional headless \(q\)-live label at the
literal origin, earns \(R\) proportional to \(c\),
and makes every factor of \(J=\gcd(G,S)\) a genuine
proper headed label with two distinct nonzero
ordinary-live amplitudes. The actual cubic has
two opposite raw carriers; precisely its original
one-pivot projection is used for all inverse
chronologies. There are at least ten distinct
nonzero retained weighted values before the far
literal origin, and at most one charged inverse
zero, so the relevant prefixes exist.

* \(h=0\) has no proper marked repeat and is
  excluded by the [original h=0 proof](../dirk14-m6-one-two-live-bw-local-saturated-nonzero-square-h0-complete/README.md),
  which uses its genuine high sextic-over-cubic
  ratio and actual charged-zero alternatives.
* \(h\ge1\) has a first proper marked repeat.
  If it is through the sixth actual inverse
  charge event, the
  [repeat-through-sixth theorem](../dirk14-m6-one-two-live-bw-local-saturated-nonzero-square-first-repeat-through-sixth-exclusion/README.md)
  excludes it, including either history for
  the charged zero.
* If it is at the seventh, the
  [repeat-seventh theorem](../dirk14-m6-one-two-live-bw-local-saturated-nonzero-square-first-repeat-seventh-exclusion/README.md)
  excludes every actual eighth type with both
  physical amplitudes and separate taps retained.
* If it is later than the seventh, the
  [unrepeated-seven theorem](../dirk14-m6-one-two-live-bw-local-saturated-nonzero-square-unrepeated-seven-exclusion/README.md)
  excludes the actual initial history; a propagated
  affine seed would contradict the two true marked
  amplitudes, rather than assume an h=0 sextic.

These alternatives exhaust the nonzero square quotient
under the fixed original saturating and escaping
hypotheses. The invariant-fourth and unsaturated
local live-pool cases are not affected.

## Replay

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~

Both exact modes verify all branch manifests and re-run
the separate original-type leaves. No Lean or new
unrestricted minimum is asserted.

