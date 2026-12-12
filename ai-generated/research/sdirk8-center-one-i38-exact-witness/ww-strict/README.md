# Independent width-three check of one normalized strict column

The shared front projection and the independent signed exterior
contraction give the same coefficients in degrees zero through two
for the strict coordinate of normalized column 3. Only this one
coordinate is checked. The verifier reconstructs the second diagonal
coefficient from the pinned scale and its previously verified second
jet, then checks it against the earlier witness. This is exact integer
arithmetic, not a Lean certificate of the numerical coefficients.

From the repository root, set `witness` to the receipt file from the
[parent replay](../README.md) and `scale` to the receipt file from the
[scale replay](../scale/README.md). Then run:

~~~sh
p=ai-generated/research/sdirk8-center-one-i38-exact-witness/ww-strict
(cd "$p" && sha256sum -c SHA256SUMS)
tmp=$(mktemp -d)
(ulimit -v 262144; exec timeout --signal=TERM --kill-after=1s 9s \
  python3 -I -B "$p/exact-ww-strict-bank.py" "$PWD" "$witness" "$scale" "$tmp/out")
(cd "$tmp/out" && sha256sum -c "$OLDPWD/$p/OUTPUT.sha256")
~~~

The exact replay used 1,070 six-coordinate multiplications, with
maximum scale exponent 200 and register width 2,673 bits. The generated
receipt is pinned rather than duplicated.
