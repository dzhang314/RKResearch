# Complete two-sided arithmetic for the 13-stage order-nine construction

This is the compact arithmetic input for formalizing the [actual real witness](../sdirk-nine-thirteen-real-upper/README.md). It contains all short-stage, boundary and long-subtree covector joins, not merely the previously checked size-five pullback. The exact original-field and integer-only replays are complete. The native half-bank induction and selected native coefficient windows are separate: this packet does not claim that Lean already checks all 1,816 nontrivial field sums or concludes the physical tableau's order.

## What is checked

Write $J_j(x,y)$ for the following bilinear attachment on the thirteen block-monomial coordinates, extended by one affine coordinate. Update $y$ by $jA$, multiply it by $x$ in each monic stage algebra, and multiply the two affine coordinates. The leaf is the actual block unit, with affine value one. At size $n$ take the output covector $(n w,-1)$, where $w$ is the actual coefficient-dual evaluation row of the archived tableau. A size-at-most-nine attachment has at most one input of size greater than four.

The forward banks at sizes 1–4 contain respectively 1, 1, 2 and 3 generators. Each of their seven output residuals vanishes. The eight ordered small-to-small joins of total size at most four are expressed in the appropriate forward bank, on all fourteen coordinates. The backward banks at sizes 9, 8, 7, 6 and 5 contain 1, 2, 4, 6 and 9 covectors. There are 41 larger joins with both inputs small and 216 resulting true boundary evaluations. At all five high sizes the terminal covector, and every allowed pullback of a later backward covector by a small input on **either** side, is expressed in the appropriate backward bank. These are 70 terminal and 812 pullback coordinate checks. Intermediate true matrix actions, degree-dependent scalar multipliers, quadratic multiplication entries and transpose coordinates are included. No unsigned output weight is substituted for a signed covector. Independence is not needed to use the final span identities.

In total there are **2,399 original coordinate formulas**. Removing only literal zero factors, commutations and like terms leaves **1,816** nontrivial sums of products over the degree-24 model, with **8,851** normalized terms. The deterministic source uses **641** exact scalar symbols including zero and reuses all 188 pilot symbols; its controlled integer verifier entails 85,501 product occurrences after cubic reduction. The largest original scalar gate has 243 such occurrences. The gzip is deliberately regenerated outside the checkout, not stored as a second copy of all field coefficients.

## Why the second test is exact

[The original generator](export.py) recomputes all forward vectors, degree-specific dual rows, their exact interpolation coefficients, actual matrices and intermediate data from the canonical witness. It proves each coefficient equality by polynomial arithmetic in the original field, checks positive denominator cancellations, and verifies integer quotient and coefficient bounds for a packed certificate. Its exact scripts import only the pinned previous [axis generator](../sdirk-nine-thirteen-dual-axis-native), [independent tree traversal](../sdirk-nine-thirteen-real-upper-independent) and [original witness](../sdirk-nine-thirteen-real-upper).

[The independent checker](direct.py) rebuilds the same equations from dense coordinates in the exported role tables, with continued affine coordinate, and checks equality of signed monomials with every raw formula. It validates the stage unit, original scalar diagonal and all structural zeros without dividing a tap or a weight. It then verifies each equation a second way:

1. Each atom is an integer quadratic in $z$ with coefficients of degree at most seven in $q$, divided by a positive integer. Clear the true denominators, and reduce the powers $z^3,z^4$ modulo $z^3-6z^2+3z+4$.
2. Each of the three resulting integer numerators $E(q)$ has degree at most 14. At each of the 15 integers $x=0,\ldots,14$ the checker evaluates $E(x)$ directly from its operands. The diagonal modulus $D_8(x)$ is nonzero at every one of those integers. After the paid factor $823543^7$ the ratios $E(x)/D_8(x)$ are integers; all their seventh forward differences vanish.
3. The ratios therefore agree on these 15 points with a polynomial $Q$ of degree at most six, by Newton interpolation over the rationals. Since $\deg(E-D_8Q)\le14$, agreement at 15 distinct points proves the **polynomial identity** $E=D_8Q$. This holds before choosing any root, so there is no lifting, residue irreducibility or numerical root assumption. Every positive integer denominator and the displayed power are nonzero in characteristic zero.

## Cold replay

With Python 3 and python-flint 0.9.0 for the first command, run from this directory:

```sh
python3 -Bu export.py --emit /tmp/sdirk9-graded-ledger.json.gz
python3 -Bu direct.py /tmp/sdirk9-graded-ledger.json.gz
```

Use a distinct temporary path when running concurrent checks. The first stdout must match [original-exact.txt](original-exact.txt); the second, which needs no nonstandard Python packages, must match [direct-exact.txt](direct-exact.txt). The expanded UTF-8 byte count and checksum, not the gzip implementation, are the canonical data identifier. For a separately supplied gzip, `export.py --check PATH` compares the entire decompressed byte stream with the independently regenerated source.
