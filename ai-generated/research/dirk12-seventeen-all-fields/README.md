# Seventeen stages suffice for DIRK order twelve over every admissible field

**Every field in which 12! is invertible has an exact order-twelve DIRK tableau with at most seventeen stages.** One may choose the tableau by characteristic. This is not a single 17-stage tableau over every nonzero commutative ring inverting 12!; the [uniform upper bound](../dirk12-eighteen-factorial-boole/README.md) remains eighteen.

## The five missing characteristics

The [rational 17-stage witness](../dirk12-seventeen-rational-boole/README.md) has literal denominator

$$
 D=2^{12}3^{14}5^2 7^3 11^2\cdot13\cdot17^2\cdot19\cdot23\cdot151.
$$

It already covers characteristic zero and every characteristic greater than twelve not dividing $D$. Its two normalized next-order defect numerators have Bézout combination 1, so it remains exact wherever $D$ is a unit.

The remaining primes have the following separate prime-field witnesses. All arrays are given by their least nonnegative residues.

| Characteristic | Literal tableau | Normalized order-13 bush defect |
|---:|---|---:|
| 13 | [17-stage tableau](tableau17-f13.json) | 12 |
| 17 | [17-stage tableau](tableau17-f17.json) | 2 |
| 19 | [17-stage tableau](tableau17-f19.json) | 10 |
| 23 | [17-stage tableau](tableau17-f23.json) | 18 |
| 151 | [17-stage tableau](tableau17-f151.json) | 132 |

Each satisfies all **7,813** normalized rooted-tree equalities through order twelve. The checks use two independently generated tree catalogues and the literal coefficient arrays after folding. The two tested diagonal entries are zero and the inverse of 24. The listed bush defect is nonzero, so these are exact order-twelve methods. The field argument also works for a **nonzero commutative ring of prime characteristic** greater than twelve: use the unital map from the prime field. It does not address arbitrary composite characteristic or lift a witness to a mixed-characteristic ring with the same residue field.

## How the literal tables are made

Reduce the nine-row Boole old bank and decoder in each prime field. Choose a distinct twelve-site scalar rule, including 0, 1 and the three old copies at $1/3,1/2,2/3$. Seek the cubic defect on its two-dimensional positive-moment cofactor space. For each causal row, solve the five actual reverse equations, and on the product of these row spaces solve both top reads on the full three-dimensional copy band. This is linear once the mesh and defect are fixed.

The five reverse-fit JSON files preserve the actual matrices, scalar scores and defects. The constructor verifies the scalar moments, low reverse reads, both top reads, all three literal redirects and the triangularity of the folded $9+11-3$ tableau. An ordinary stage with weight zero is retained as a real row; the computation does not divide by that score. The order verification does not assume the construction argument.

## Reproduce

From the repository root:

~~~sh
p=ai-generated/research/dirk12-seventeen-all-fields
old=ai-generated/research/dirk12-eighteen-factorial-boole/boole-target-old.json
for q in 13 17 19 23 151; do
    python3 -B "$p/splice.py" "$q" "$old" "$p/reverse-fit-f$q.json" "/tmp/boole-f$q.json"
    cmp "$p/tableau17-f$q.json" "/tmp/boole-f$q.json"
    python3 -B "$p/verify.py" "$p/tableau17-f$q.json"
done
~~~

The [pinned Lean proof](NATIVE.md) combines the five exceptional tableaux into one CRT literal, checks all rooted conditions and exactness, and proves the bound over every admissible field using the rational witness in the remaining cases.

The [separate prime-power lift proof](../dirk12-seventeen-positive-characteristic/README.md) now extends the same width to arbitrary positive characteristic, including composite characteristic; it uses more than the prime-field data alone.
