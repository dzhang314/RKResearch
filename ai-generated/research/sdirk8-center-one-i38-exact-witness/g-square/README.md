# Five checked coefficients of the diagonal square

The first shared bank contains the coefficients of the square of the
actual diagonal candidate through degree four. The generator checks the
input literals, then compares ordinary convolution with a separately
implemented symmetric unreduced convolution and monic reduction.
The five coefficients are included once, in the Lean module
`SDIRK8CleanOpeningArchiveVerticalCenter1I38GPowerSquare`.
Lean's kernel checks each coefficient independently and the module
also proves a reusable one-step rule for later powers.

To reproduce from the repository root, set `witness` to the receipt
file from the [parent replay](../README.md):

~~~sh
p=ai-generated/research/sdirk8-center-one-i38-exact-witness/g-square
(cd "$p" && sha256sum -c SHA256SUMS)
tmp=$(mktemp -d)
(ulimit -v 262144; exec timeout --signal=TERM --kill-after=1s 9s \
  python3 -I -B "$p/exact-G-square.py" "$PWD" "$witness" "$tmp/out")
(cd "$tmp/out" && sha256sum -c "$OLDPWD/$p/OUTPUT.sha256")
~~~

The bounded generator used 18 six-coordinate multiplications and 458
independent ordinary integer multiplications. It does not verify the
higher powers or any remaining gates, cofactors, or word coefficients.
