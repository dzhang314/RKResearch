# Compensated folds of the exact real 20-stage ERK12 tableau

Fix the original real order-twelve tableau from `erk12-f9-offmesh-interleaved-repeat-twelve`. Consider each ordinary stage deletion \(20\mapsto13\) and \(17\mapsto16\): sum the two output weights, and replace every remaining coefficient into the omitted stage by a coefficient into its earlier peer. These are exact equal-clock pairs, with both peers truthful for every original child through size five. Neither is an unused stage. The conclusions below concern these fixed folds, not the unrestricted existence of another 19-stage method.

## Arbitrary separated low-profile-preserving corrections cannot repair either fold

Let \(W,w\) denote the folded strictly lower triangular tableau. Choose any prefix of length \(K\) in the folded width 19. Keep those stage rows unchanged. In each later row allow arbitrary changes into those first \(K\) coordinates, provided the row correction annihilates every actual Butcher weight vector through tree size five on the prefix. Add arbitrary output weight changes supported on the first \(K\) stages, annihilating every actual weight vector through size six. No sign, size, or rank hypothesis is put on these corrections.

The folded tableau has the same surviving original profiles of tree sizes at most six as the published tableau. This follows by induction using equality of the two deleted/retained profiles through size six; the original replay's equal-clock labels and short-child truth establish that equality. Each allowed row modification preserves these same profiles. Every tree of size at most twelve has at most one child of size at least six. The product at a given root therefore has at most one changing child factor; every smaller child is fixed. In that remaining factor, applying a row correction reads only an unchanged prefix. Induction now gives an exactly affine original profile in all the row corrections. The output changes only read the fixed prefix, so they add another linear term and cannot multiply a changed profile. Hence the entire model is an affine system in real parameters of unrestricted size.

The kernel dimensions are computed from actual original profiles. The first nine rows are rational; let \(D_d\) be the span there of the normalized true weight vectors minus their scalar monomials for all trees through size \(d\). Exact rational elimination gives \(\dim D_5=4\) and \(\dim D_6=5\). Every surviving suffix row is truthful through child size five. Thus the grade-\(d\) conditions for \(d=5,6\) on any prefix containing the first nine are exactly the scalar powers of degrees \(0,\ldots,d-1\) plus those rational defect rows padded by zeros. The verifier obtains all needed kernel bases from certified nonzero pivots of this explicit frame. The maximum total number of coefficients is 28. For \(K\le9\) there are no correction parameters.

The actual original profile recursion computes each affine response (the ordinary derivative at the folded tableau, which is exact rather than a first-order approximation). For each fold and each cut \(K=9,\ldots,19\), the original augmented system has a certified nonzero minor one larger than the total number of parameters. The minors use trees through order ten except cuts \(15,17,18,19\) of the first fold and \(15,16\) of the second, where order twelve is used. All pivot checks and final minors use the entire certified original real root box. Consequently all 22 separated charts fail even when the free corrections are not small. This result does not restrict nonseparated changes reading earlier modified stages, which can be nonlinear in the high modes.

## A separate constraint for arbitrary preserved low profiles

Allow now arbitrary changes to the surviving stage matrix, keeping only its literal original profiles through tree size six. Consider the original order conditions through twelve in which each root child has size at most five. Their profiles are then fixed as well: for a child \(u\), its exact contribution is already determined by the profile of the extension \([u]\) of size at most six. On any such tree the folded ordinary output row already agrees with the original width-twenty row. The two columns associated with the remaining repeated pair agree on them, because those two stages are truthful for these children at equal clocks.

The short-child profile matrix on 19 columns has rank 18. The matching verifier certifies the same nonzero \(18\times18\) determinant for both folds, about \(-4.95671785960\cdot10^{-40}\). Its one-dimensional space of possible output changes is therefore exactly the difference of the two still-repeated coordinate vectors. In particular no other weight may move in an arbitrary low-profile-preserving repair. This is a constraint, not a veto on nonseparated changes.

## Replay

The scripts use Python 3 and python-flint. Set `RK_RESEARCH_DIR` to the canonical research directory. They both pin the original width-20 manifest, each underlying source file, and use the verified exact-real interval data. This is a Python computation with certified interval replays, not a Lean-native result.

    sha256sum -c SHA256SUMS
    set -o pipefail
    python3 -B affine.py | cmp - affine.receipt.txt
    python3 -B weight-rigidity.py | cmp - weight-rigidity.receipt.txt
