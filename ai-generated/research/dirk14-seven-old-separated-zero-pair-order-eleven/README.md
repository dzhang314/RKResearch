# The separated live zero pool also gives exact ordinary order eleven at width 20

This is a second, distinct **real 20-stage ordinary DIRK of
exact order eleven** in the two-helper seven-old architecture.
It uses the same scalar geometry and physical stage order as
the [separated-pair order-ten tableau](../dirk14-seven-old-separated-zero-pair-order-ten/README.md)
but a different literal matrix. It neither changes that earlier
witness nor improves the real DIRK order-fourteen width bound.

The two helper weights are zero. Two other physical stages,
the first active forward copy and the final stage, have equal
strict proper clock and opposite **live** weights \(+1,-1\).
The actual \(h=N^\top D_1\) still has nonzero pooled mass there.
The replay does not pool the rows or divide by helper weights.

## The released axes and the optional tie

For the older tableau the first absent original test is the
size-eleven tree with two leaves and an eight-node bush as root
children. Its literal left side is
\(88 b^\top[c^2\odot A(c^7)]\).
In the same three-restore chart, adding the true shallow size-eight
\(h,D_2\) tests raises the consistent linear rank from 32 to 34
and makes this very test an equality. The raw \(h,D_2\) affine
image dimensions are \(3,3\), with joint dimension \(5\).
The original order is not inferred from these linear tests.

For a **construction choice** in that new chart, impose
\[
  D_2=\lambda h+\eta D_1,\qquad
  \lambda=\frac{2(3x-y)(x-y)}{3x^2},\qquad
  \eta=x(4/3-\lambda),
\]
where \(x\) is the reverse clock of the proper pair and \(y\)
the last ordinary reverse clock. This tie is not claimed to
be necessary for order eleven. The formula matches the two
last raw columns: at \(x\), \(h_x=xD_{1,x}\) and
\(D_{2,x}=4xD_{1,x}/3\). At \(y\), \(D_{1,y}=0\), and the
actual \(D_0,D_1\) column identities give
\(h_y=-x^2 w_y y^2/(4(x-y))\) and
\(D_{2,y}=w_y y^2(y/6-x/2)\).
In particular the division uses only the guarded proper
distinct clocks and the last live weight.

All linear chart placements including the tie have coefficient
and augmented rank 37 over \(\mathbb Q(\sqrt{965/1287})\).
The actual \(h\)-image remains two-dimensional. Use \(h_i/w_i\)
at the two checked independent live raw columns; fixing the
entire resulting \(h\) leaves six linear charge variables.
The four \(N^\top h\) tests on \(Z_7\) modulo the three restores
then have an affine \(4\times6\) coefficient matrix and a
quadratic right side in the two \(h\) parameters. The replay
checks a nonzero degree-two pivot, all bordering minors for
coefficient rank two, and the two augmented cubics. Those
cubics divided by their degree-two common factor give two
independent affine lines. At their exact intersection the
original pivot is still nonzero and the full undivided linear
system has rank 41 on both sides. Both
\(N^\top h\perp Z_7\) and \(N^\top D_2\perp Z_7\) are then
checked directly, and again on true rooted profiles after
reconstruction. No conclusion uses the common factor's zero set.

## Original-tree check

The original twenty physical rows are rebuilt in the real
compositum with \(\sqrt{15}\). Row lengths give lower
triangularity. Row sums, signed scalar moments through
degree thirteen, the original weighted adjoint lifts, all
live pair and helper guards, and the shallow restores are
checked exactly. The replay evaluates all **3,047** rooted
conditions through order eleven and all **4,766** of size
twelve. All of the former pass; exactly 2,350 of the latter
fail. The first failed canonical shape has three leaves and
an eight-node bush as root children, and the distinct direct
check is
\[
                    96 b^\top[c^3\odot A(c^7)]\ne1.
\]

Independently, all **336** true mixed size-seven child reads
with admissible clock padding through order fourteen pass.
The replay verifies pure primitives below that size on every
original live location. Thus it retains the original
max-child-seven family through fourteen, not full order
fourteen.

## Replay and predecessors

Requires Python 3, SymPy and python-flint. The executable
dependency is the
[separated-pair order-ten core](../dirk14-seven-old-separated-zero-pair-order-ten/README.md),
which in turn uses the
[late-origin geometry](../dirk14-seven-old-late-origin-order-eleven/README.md)
and its [literal old bank](../dirk14-seven-old-two-proper-repeats-p4/README.md).
The corresponding patch SHA-256 pins in replay order are:

- `73fe27774af2c6dbbff363ce8344eada643c5254dcbeea09726d824292793b7f`
- `c7673c10178ff0e037f1116ffb4061198443046409ffbeb77b99af07b965c206`
- `7ebae000598100d9207aa3af031981f0e694c071dff9953ab325c4f581a1977b`

From this directory:

    sha256sum -c SHA256SUMS
    python3 -B replay.py | diff -u expected.txt -
