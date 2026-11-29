# Exact seventh and eighth reverse-row reads for real DIRK13

The actual real 7- and 8-tap systems from the
[physical guard packet](../dirk13-eighteen-native-physical-guards/README.md)
use seven and eight ordinary features, respectively. This packet
proves the exterior feature equalities for every row satisfying the
corresponding solved targets:

* `reads_paid7` proves both H and YH reads from the six scalar
  powers and the g read on the **literal** seven-stage prefix.
* `reads_paid8` proves the remaining YH read from the six scalar
  powers and the g and h reads on the **literal** eight-stage prefix.

These conclusions concern the exact selected values of k, v, h, w
and the actual normalized clock and raw head vectors. They do not
add an order condition or a new scalar identity to the common-root
existence theorem. The last two 9-tap rows can read all nine features
at once; the signed transpose, old-bank integration, full real matrix,
and rooted-order endpoint are separate.

The fifth denominator is nonzero by a strict exact root-box bound.
For the other fifth equation one may verify a degree-sixteen factor.
Instead, this native proof reduces each atom separately to the four
monomials `1,k,v,kv` using the monic v-quadratic and the k-quadratic.
It supplies the two exact rational quotients rather than asking Lean
to reconstruct a number-field resultant. The final reduced numerator
is zero. Lean then cancels the guarded factor `M(v) A(v)^2`.

For the sixth row, the three quadratic coefficient evaluations are
bound to the same selected root circuit that proved scalar existence.
A nonzero shift and the live degree-six hull recover the one missing
scalar functional. Its two exact expressions, substituted into the
selected quadratic, imply the YH relation. Polynomial degree-five
coefficients are interpreted by a finite linear-map identity, so
these are statements about actual causal tap reads, not just the
uninterpreted scalar equations.

## Replay

Use pinned Lean 4.36.0 and Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the scalar-rule dependency
OLeans on `LEAN_PATH`, and the native repo module
`RKCert.ReviewedNative.GradedColumns`. Add the checked physical
guard OLeans with the argument shown:

```sh
python3 -B build.py /tmp/dirk13-tail-build --lean /path/to/lean \
  --guard-cache /path/to/checked/guards --compare-generated
```

The optional last flag byte-compares the three generated native
modules against the frozen versions. All four source modules and the
eight named axiom targets passed the pinned kernel.
