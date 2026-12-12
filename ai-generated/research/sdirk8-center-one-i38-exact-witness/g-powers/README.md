# First five coefficients of the remaining diagonal powers

The shared bank stores the first five coefficients of each power of the
actual diagonal candidate, through power seven. Each new coefficient is
stored once, in the Lean modules ending in `I38GPower34`, `I38GPower56`,
and `I38GPower7`. The kernel verifies one short convolution per new
coefficient using the preceding checked power. A second computation uses
unreduced integer arithmetic followed by a separate monic reduction.

For a replay from the repository root, set `witness` to the receipt file
from the [parent replay](../README.md) and `square` to the receipt file
from the [square replay](../g-square/README.md):

~~~sh
p=ai-generated/research/sdirk8-center-one-i38-exact-witness/g-powers
(cd "$p" && sha256sum -c SHA256SUMS)
tmp=$(mktemp -d)
(ulimit -v 262144; exec timeout --signal=TERM --kill-after=1s 9s \
  python3 -I -B "$p/exact-G-powers.py" "$PWD" "$witness" "$square" "$tmp/out")
(cd "$tmp/out" && sha256sum -c "$OLDPWD/$p/OUTPUT.sha256")
~~~

The generator checked 25 new coefficients using 78 six-coordinate
multiplications and 4,250 independent integer multiplications. It does
not compute the downstream moment tables or prove the stage exclusion.
