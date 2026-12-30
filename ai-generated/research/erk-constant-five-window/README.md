# A constant-size chronological proof of the order barrier

The existing [top-spine theorem](../DIRK-LINEAR-WORD-BOUND.md) and
[exact spine proof](../../lean/RKCert/NearOrder/ExactSpineObstruction.lean)
exclude an explicit order-p tableau with p stages for p at least five.
The following alternate proof uses a *fixed* five-coordinate window,
rather than propagating an abscissa constraint along the entire
tableau. The number of conditions used is independent of p.

## Chronological pairings

If a matrix of pairings is formed from rows of L and columns of V,
and every summand outside a coordinate set S vanishes, then LV factors
through the module of coordinates in S. Consequently its rank is at
most the cardinality of S over a field. In the one-coordinate case
every two-by-two minor vanishes, even over a commutative ring with
zero divisors. This is an elementary observation, but it is the
essential organizing principle of the argument below. It also explains
the [four-stage prescribed-weight obstruction](../rk-individual-cutoff-four/README.md):
the two rows are the ordinary backward row after applying A and the
output row multiplied by the clock minus the final abscissa; the two
columns are Ac and the clock times c minus the second abscissa.
Only stage three can contribute.

## Fixed five-site reduction

Suppose an explicit order-p method has p stages, p ≥ 5.
Use upright vector notation, c = A1, C = diag(c), v = Ac,
and the normalized row vectors
```text
B = p! bᵀ A^(p−5),    D = p! bᵀ A^(p−4),    N = p! bᵀ A^(p−3).
```
Strict triangularity makes them vanish after stages five, four and
three, respectively. The column v vanishes on stages one and two.
The tall-tree condition makes p!, the first clock x = c₂ other than
the origin, and D₄ units: each is a factor in the sole surviving
tall-tree path (or the corresponding supported pairing).
Write P for the image of p in the coefficient ring. The only readings
we use are in this table; a blank entry is not needed.

| row | c | c² | c³ | c⁴ | v | Cv | C²v |
|---|---:|---:|---:|---:|---:|---:|---:|
| B | P(P−1)(P−2) | 2P(P−1) | 6P | 24 | P(P−1) | 3P | 12 |
| D | P(P−1) | 2P | 6 | | P | 3 | |
| N | P | 2 | | | 1 | | |

Here powers of c are entrywise. All readings are normalized,
denominator-free top-spine order conditions: the moment
p! bᵀ A^r C^j A^k 1 has target (k+1)…(k+j) multiplied by the
falling factorial of p of length p−(r+j+k+1).
For the three rows r is p−5, p−4, p−3 respectively.
This table has 15 entries, two of which repeat tall-tree conditions.
The unit D₄ follows by testing D on A³1, another representation
of the same tall-tree condition. Thus 13 distinct elementary-weight
conditions suffice.

### First cut: c₄ = 1

Let z = c₄. Pair N and D(C−zI) with v and (C−xI)c.
Both columns vanish through stage two; both rows vanish after stage
three. Their two-by-two pairing must have determinant zero. By the
table this pairing is

```text
[  1           2−Px                         ]
[  3−Pz        6−2P(x+z)+P(P−1)xz           ].
```

Its determinant is −Px(z−1). Since P and x are units, z=1.

### Second cut: contradiction

The three columns c, c², q = 2v−c² vanish at stage one.
Their restrictions to stages two through four form a basis of the
three-coordinate module. To prove this without a field assumption,
pair them with D, DC and second-coordinate extraction. The resulting
matrix is

```text
[ P(P−1)    2P      0  ]
[ 2P        6       0  ]
[ x         x²     −x² ].
```

Its determinant is −2P(P−3)x², a unit, since p! is a unit.
This implies that the restricted column matrix has unit determinant.

Define the row R = (P−4)D − B(I−C). The table says R and RC both
annihilate the three columns. Hence R(C−c₅I) also annihilates them
and vanishes at stage five. By the basis property its fourth entry
is zero. But R₄=(P−4)D₄ is a unit, since c₄=1. This forces c₅=1.
Consequently R₅=0 because D₅=0. Applying the same basis property to R
itself gives R₄=0, a contradiction. No ordering or field property is
used.

The proof gives a genuinely constant-size certificate of the classical
p+1 lower bound, not a new numerical bound. It isolates two different
uses of linear algebra: factorization through a physical window and
invertibility of a small pairing. The latter uses a unit determinant
rather than a dimension argument over a field.

## Formalization

[Generic window pairing](../../lean/RKCert/ReviewedNative/WindowPairing.lean)
and [local five-coordinate proof](../../lean/RKCert/ReviewedNative/WeightedFiveWindow.lean).
The [actual tableau bridge](../../lean/RKCert/NearOrder/ExactSpineConstantWindow.lean)
uses the existing normalized top-spine infrastructure.

The native predicate HasFiveWindowOrder has at most 19 effective
moments (3, 6 and 10 for the rows N, D and B); its new sparse
subpredicate has sixteen readings, three of which are identical
chain-tree conditions. The actual thirteen-tree list is now
specified and proved sufficient in the public rooted-tree API,
without the intermediate normalized-moment hypothesis.
[ExactSpineThirteenReviewed](../../lean/RKCert/NearOrder/ExactSpineThirteenReviewed.lean)
exposes `RKResearch.ERK.thirteenSpine_stage_bound` for arbitrary
stage count. The proof of the previous top-spine order obstruction
now uses the fixed five-site certificate rather than its former
global clock-propagation proof; the separate gap-two, gap-three,
terminal-clock and top-spine statements are preserved.
[AuditWeightedFiveWindow](../../lean/AuditWeightedFiveWindow.lean)
checks ten public entries on Lean 4.34.1, 4.36.0 and 4.37.1, with
only the usual foundational axioms.


The explicit list consists of the four chains of orders p−3, p−2,
p−1, p, plus the nine trees indexed by (m,j,k) in the following table.
Here the weight vector of a tree is A^(p−m) C^j A^k 1.

| m | (j,k) |
|---:|---|
| 5 | (1,1), (2,1), (3,1), (1,2), (2,2) |
| 4 | (1,1), (2,1), (1,2) |
| 3 | (1,1) |

The [thirteen-condition audit](../../lean/AuditThirteenSpineOrder.lean)
checks 19 public entry points, including both the shared
single-condition normalization and the literal public list theorem,
on all three Lean versions. Historical proofs remain at their
original Git revisions.

## Inclusion-minimality at order five

The thirteen-condition list is **inclusion-minimal over the reals
at p = 5**: deleting any one of its thirteen conditions admits a
genuine real five-stage explicit tableau satisfying the other twelve.
The output-weight sum can additionally be set to one.

This is an exact real-existence certificate, not just a numerical
least-squares observation. For each deletion, fix two of the fourteen
free tableau coefficients (ten entries of A and four output weights)
to the rational values in [minimality-centers.json](minimality-centers.json).
The first output weight is set to one minus the other four.
For the remaining twelve variables let F be the vector of the twelve
order-condition residuals, computed by the literal rooted-tree
recursion. Let x₀ be the rational center, J₀ = F′(x₀), and Q = J₀⁻¹.
Use the closed maximum-norm box of radius 10⁻¹² centered at x₀.

The [exact verifier](verify_minimality.py) uses only rational
arithmetic, including exact inversion of J₀ and interval automatic
differentiation of the tree recursion. In each of the thirteen
boxes it verifies

* QJ₀ = I;
* the sup norm of QF(x₀) is below 10⁻¹⁸;
* the interval bound for the induced maximum norm of I − QF′(x)
  throughout the box is below 1/2;
* the deleted condition's residual interval excludes zero.

Consequently the map x ↦ x − QF(x) maps the box into itself and
is a contraction. The complete-metric-space fixed-point theorem
gives a solution of F(x) = 0 in the box, and the deleted condition
fails at it. The fixed points are exact real tableaus, not a claim
that the displayed rational centers are exact solutions. The
rational interval certificates are independently replayable using
stock Python: no numerical optimizer, floating-point evaluation,
or nonstandard package is required.

Reproduce with:

```sh
python3 -B verify_minimality.py | diff -u minimality.expected.txt -
```

The inclusion-minimality result is now also Lean-certified (see below).
It does not assert that every proof of the order-five barrier needs
thirteen tree conditions, or that each deletion is realizable for
every higher order.

### Reusable Lean certificate infrastructure

The Lean formalization now has a separate generic
[rational-ball secant calculus](../../lean/RKCert/ReviewedNative/RationalBallSecant.lean)
and [root existence theorem](../../lean/RKCert/ReviewedNative/RationalBallContraction.lean).
A rational ball stores a center and radius; interval multiplication
uses the error bound from expanding the product about both centers.
Instead of differentiating, the formal proof uses the exact two-point
identity
`f(x)g(x)-f(y)g(y)=f(x)(g(x)-g(y))+(f(x)-f(y))g(y)`.
Its recursively enclosed divided differences yield a maximum-norm
Lipschitz bound. A rational preconditioner with a checked left inverse,
the center correction bound and the row-sum slope bounds then give
a root by Banach contraction. No calculus theorem is needed.
Syntactic zero elimination and rational constant folding are proved
semantics-preserving. The
[tableau bridge](../../lean/RKCert/NearOrder/ThirteenBallModel.lean)
proves that a root of an actual twelve-tree residual system produces
the corresponding real explicit tableau with normalized output.
The thirteen concrete checks are discharged below; the external exact replay
is retained as an independent verification.

### Fixed-point integer engine

The optimized [fixed-ball engine](../../lean/RKCert/ReviewedNative/FixedBallSecant.lean)
rounds each product outward at scale 10^40 using integer operations
in the inner loop. Its rounded multiplication is proved equal to
rounding the exact rational-ball product. Eager vectors hold the
secant bounds. The [cached Newton table](../../lean/RKCert/ReviewedNative/FixedBallTable.lean)
computes the residual jets once and combines them with the
preconditioner, with a theorem that the cached result agrees with
the expression-by-expression calculation.

The [preconditioner theorem](../../lean/RKCert/ReviewedNative/FixedBallPreconditioner.lean)
eliminates the need to store or check an explicit inverse. The
contraction estimate also bounds the exact secant matrix at the
center, so the product QJ is injective (a kernel vector would violate
the strict contraction). This square product is surjective, hence Q
is surjective and therefore injective. Thus a fixed point already
implies that the original residuals vanish.

[ThirteenFixedData](../../lean/RKCert/NearOrder/ThirteenFixedData.lean)
contains the rational centers, frozen coordinates and preconditioners
rounded from the exact inverse Jacobians to eight decimal digits.
Its conditional realization theorem links the two executable
Boolean checks to each omitted-tree theorem. The
[fixed-ball audit](../../lean/AuditFixedBallContraction.lean) checks
the reusable soundness chain.

### Complete kernel certificates

[ThirteenFixedCertificates](../../lean/RKCert/NearOrder/ThirteenFixedCertificates.lean)
proves all 26 Boolean checks by kernel reduction and concludes
`thirteen_inclusion_minimal` for every index. The result is an existential
statement over the real numbers, not a numerical residual assertion.
The existing thirteen-tree lower theorem implies that the omitted condition
must fail. The only axioms printed for the existence theorem are
`propext`, `Classical.choice`, and `Quot.sound`. No native compiler trust
or floating-point evaluation is required. The module imports the
implementation bodies of the core array and vector operations to permit
kernel reduction in module-style Lean. The exact external certificates
remain available for independent reproduction. The source, including its
axiom audit, passes Lean/Mathlib 4.34.1, 4.36.0, and 4.37.1 (about
10–12 minutes per pin).
