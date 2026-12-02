# All 2,399 order-nine coefficient roles reduce to 553 exact scalar identities

The original [graded ledger](../sdirk-nine-thirteen-graded-ledger/README.md) records the true short-stage, boundary and dual rows for the [real thirteen-stage construction](../sdirk-nine-thirteen-real-upper/README.md). To formalize those rows without proving the same scalar identities repeatedly, this packet reduces every one of them to a shared set of integer-polynomial checks. Only rational constants are cancelled. No abscissa separation, nonzero stage coefficient or independence of the stored rows is assumed.

Each of the 641 original scalar labels is a rational 24-vector: eight coefficients in the diagonal generator for each power 0, 1 or 2 of the cubic generator. Select the first label in each rational proportionality class. The zero vector has its own class and share 1. This gives 384 representatives, 172 of which are already in the earlier native coefficient bank. For each original label, the two scripts verify its equality to the assigned representative times a signed rational number on **all 24 coefficients**. Every rational share denominator divides 40,320.

Multiplying an original bilinear row by $40{,}320^2$ therefore clears every share denominator, including the two factors in each summand. Reorder the two scalar factors, combine like products, and delete terms with a known zero representative. Of the 2,399 rows, 676 become the zero expression. The other 1,723 are nonzero integer multiples, up to a positive rational denominator, of **553** primitive lists. There are 3,029 products in these lists. The independent verifier checks the coefficients of **every** unordered index pair after the common scaling; proving the 553 lists vanish hence proves all original rows vanish. The split model remains over characteristic zero.

The second verifier multiplies the original integer polynomials directly, reduces powers three and four using $z^3=6z^2-3z-4$, and checks the 30,154 resulting integer-polynomial products. In each of the three coordinates the true numerator has degree at most 14. After the explicit nonzero multiplier $823543^7$, exact descending division by the degree-eight diagonal polynomial gives an integer quotient of degree at most six and zero remainder. This proves **1,659 integer polynomial identities**, before choosing the roots. It also checks the coefficient bounds used by the separate packed Lean windows. These scripts establish the coefficient reduction; they are not an end-to-end Lean proof of the tableau order.

## Cold replay

With Python 3.11+ and python-flint 0.9.0 installed, generate the public input in a fresh temporary directory, then compare the two result streams from this directory:

```sh
d=$(mktemp -d)
python3 -Bu ../sdirk-nine-thirteen-graded-ledger/export.py --emit "$d/full.json.gz"
python3 -Bu compress.py "$d/full.json.gz" "$d/primitive.json.gz" > "$d/original.txt"
cmp "$d/original.txt" original-exact.txt
python3 -Bu direct.py "$d/full.json.gz" "$d/primitive.json.gz" > "$d/literal.txt"
cmp "$d/literal.txt" literal-exact.txt
```

The second command checks the SHA-256 of all 19,563,738 uncompressed input bytes. The primitive ledger is 1,509,063 bytes uncompressed, SHA-256 `6a4ac16b21a3ba229e08bdddfe7a35adbb997ca4c0db96fef3d51c85cc1e77d9`. Its input, each rational scaling, each original-row correspondence, and the actual quotient and radix bounds are reproducible without any modulus specialization. The literal checker uses only the Python standard library.
