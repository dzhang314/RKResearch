# Real DIRK14 M6 (1,2): complete actual numeric-origin reverse-core exit in the guarded chart

**Exact scope.** Original real ordinary order-14 lower triangular
RK with 19 physical rows, full \(E_{11}\), original \(E_7\to E_8\)
M6 gain, \((k,z_{\rm rank})=(1,2)\), nonzero numerical \(q\) pools,
nonlocal actual cubic \(d\), zero numerical \(bw\) pools, and true
\(F_4=U_f\). Assume \(h=e=2\) with two distinct proper shared roots
and both actual shared heads mismatched. If the actual clock
supporting the reverse-core line is numeric forward zero
(\(\theta=0\)), this chart is impossible. No no-late or raw
degree-five weight support hypothesis is imposed.

The proper two-share condition makes the origin headless.
Neither of the two genuine grade-four cores is there.
Consequently the numerical trace on the origin block is
the unit line and its sole annihilator is the reverse
core, of dimension one. There are exactly two literal
zero-clock raw coordinates: the forward origin \(p=1\)
and a distinct raw \(j\). Both actual ordinary weights
are retained. In particular the second ordinary weight
need not vanish, be positive, or equal minus the first.

Let \(i_3\) be the third literal proper ordinary representative
in forward order. This is at a proper fixed clock, so \(j=i_3\)
is impossible. There are exactly three exhaustive alternatives:

1. If \(b_j=0\), the
   [zero-weight proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-zero-weight-origin-complete/README.md)
   treats both physical orderings, and separately either \(d_j=0\)
   or \(d_j\ne0\). Its deletion steps first force every actual
   later entry of column \(j\) to vanish.
2. If \(b_j\ne0\) and \(j<i_3\), the
   [earlier-live proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-origin-earlier-complete/README.md)
   earns the actual raw-14 placement. Its two determinant gates
   exhaust whether an actual exterior appears before the fifth
   proper in reverse; they do not shift ordinary mass at \(p\).
3. If \(b_j\ne0\) and \(j>i_3\), the
   [late-live proof](../dirk14-m6-one-two-zero-bw-invariant-fourth-two-cancel-two-shared-actual-weighted-origin-complete/README.md)
   uses the complete physical tail and genuine signed contacts
   through the sixth weighted reverse row.

All three are necessary-condition contradictions in the original
tableau. This does not cover a shared origin root, a different
actual reverse-core clock or grade/rank chart, or all width 19.
No new unrestricted stage lower bound or native proof is claimed.

The recursive replay verifies the three canonical endpoint
manifests and reruns each exact route. Standard uses python-flint;
direct uses only the Python standard library.

~~~sh
sha256sum -c SHA256SUMS
set -o pipefail
bash replay.sh | diff -u replay.txt -
bash replay.sh direct | diff -u replay.txt -
~~~
