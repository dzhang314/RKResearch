# 13-stage DIRK methods of exact order 11 over ten prime-power families

Let R be a nonzero commutative ring with characteristic d. A 13-stage
ordinary DIRK tableau of exact order 11 exists over R whenever d > 1
divides

    331^32 · (457 · 461 · 523 · 547 · 619 · 787 · 811 · 1249 · 1277)^9.

This is an **upper bound** over these rings; no corresponding lower bound
is asserted. The real interval remains **13–14 stages**. The argument
does not claim an all-exponent lift at any prime.

## Nine new prime-power witnesses

For each prime other than 331, the selected split K3 construction
starts from one exact residue tableau. [places.json](places.json) pins
the prime, the five builder parameters, the third ghost, the three
old-clock labels in reverse order, the Radau pair, the two residue
defects (bush and tall), and the chosen unit defect at the ninth power.
Both endpoint tableaux per prime are in [literals](literals/). The fixed
choice has physical clocks 2 and 5 tied.

We lift using the initially nonzero coefficients and weights, and
append the clock equality to the 3,047 normalized rooted order equations.
The Jacobian of the augmented system has rank 87 on the 87 allowed
entries; the support without the tie leaves one degree of freedom.
The correction at each digit is checked against **all** equations, not
just the 87 used to find it. At 811 the degenerate residue makes a
previously zero tap, A[13,6], necessary if the other zeros and tied
clocks are to be kept at the next digit. With only that tap released,
its first new digit is 459. This does not assert uniqueness among
different supports. A separate replay using a leaf-graft tree catalogue
checks the two endpoints. The nine highest literals reduce to all
intermediate characteristics, so the intermediate literals need not
be shipped.

For primes other than 1277, the normalized order-12 bush defect is a unit.
At 1277 the bush is zero in residue. The order-12 **tall** tree
has normalized defect 93 mod 1277 and is a unit at every selected
prime, including 331. These defects use
the normalizations 12 bᵀc^11 − 1 and 12! bᵀA^11 1 − 1, respectively,
where the power of the clock vector is componentwise. The first diagonal
entry is zero and the second is a unit at each prime. The previous
[331 witness](../dirk11-thirteen-331-power-lift/) has the same
diagonal and exactness properties.

## Why this includes composite characteristics

Assemble the coefficients entrywise by the Chinese remainder theorem
in Z/dZ. Lower triangularity and every normalized rooted order equation
hold componentwise. The first diagonal is zero and the second a unit.
The tall defect is a unit in each factor, so is a unit in Z/dZ and
remains a unit after the canonical coefficient map to R. It is thus
nonzero, and the tableau has exact order 11 also for mixed
characteristics. All tree factorials
through order 12 are units in these rings, so clearing their
denominators in the order equations is harmless.

## Replay

From this directory using Python 3.10 or later:

    python3 -B verify.py
    python3 -B verify.py --crt /tmp/dirk11-crt.json 331:32 811:3 1277:9

The first command checks all 18 literals and the largest mixed tableau.
The second writes a tableau for the supplied factorization. To rebuild
all 18 literals from the selected K3 tuples rather than just check
them, install `python-flint==0.9.0` and run:

    python3 -B lift_split.py --output /tmp/dirk11-split-literals
    diff -r literals /tmp/dirk11-split-literals

The complete rooted conditions here are exact, independent Python
replays, not a new end-to-end Lean theorem. The Lean file checks the
scalar moments, diagonal separation, triangularity, and an explicit
inverse for the actual tall defect at the largest
mixed modulus. Rebuild and check it with:

    python3 -B generate_lean.py > /tmp/portable-crt-arithmetic.lean
    cmp portable-crt-arithmetic.lean /tmp/portable-crt-arithmetic.lean
    lean --threads=1 portable-crt-arithmetic.lean

[Portable Lean receipts](portable-receipt.txt) cover Lean 4.34.1, 4.35.0,
4.36.0, and 4.37.0-rc1. The checks use the kernel, not `native_decide`.
