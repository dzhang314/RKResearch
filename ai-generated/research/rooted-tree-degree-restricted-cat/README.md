# Output-sensitive canonical degree words for polynomial vector fields

This supplements [the unrestricted canonical degree-word generator](../rooted-tree-canonical-degree-linear-space-cat). It uses the same total order (or its reverse), not a new order on all trees.

**Theorem.** For each fixed integer d ≥ 2, the canonical preorder outdegree words of rooted trees of order n satisfying either of these restrictions can be enumerated in either lexicographic direction in constant amortized time per retained tree and O(n) working RAM words (not counting copies of full output codes):

* at most d children at each vertex;
* at most d nonleaf children at each vertex.

The first restriction includes precisely the shapes that are not forced to vanish by the autonomous polynomial degree bound d. The second gives the corresponding structural support for a vector field polynomial in y of degree d, with arbitrary smooth time dependence: autonomize to (1,f), and observe that the time component of each nonleaf elementary differential vanishes. More than d nonleaf children therefore supply more than d state-direction differentiations at the parent. This does not assert that every retained differential is nonzero on every such field.

The algorithm uses the existing lexicographic prefix enumerator. For the first restriction replace the maximum admissible next outdegree by its minimum with d. For the second maintain the number of already chosen nonleaf children at each active vertex; whenever this reaches d, only degree zero is admissible for further children. Increment and undo the counter in constant time. No other changes to the canonical-word comparison or parent continuation are required.

## Amortized analysis

Let T(z) be the ordinary generating function for either restricted class, and let R(z) count the same trees with the bound reduced by one at the root only. Write Z_k for the cycle index of the symmetric group on k objects. The two defining equations, respectively, are

    T(z) = z ∑_{k=0}^d Z_k(T(z), T(z²), ..., T(z^k)),
    T(z) = z/(1-z) ∑_{k=0}^d Z_k(H(z), H(z²), ..., H(z^k)),
    H(z) = T(z)-z.

In the second equation unrestricted root leaves are accounted for by 1/(1-z). The derivative of the right-hand side with respect to the current unknown T(z), holding the smaller-argument series fixed, is R(z), since ∂Z_k/∂x_1=Z_{k−1}. For the second equation one can instead work with H(z) and subtract z on both sides, which gives a positive-coefficient functional equation.

Both series have radius 0 < ρ < 1. For d≥2 the first class contains exponentially many unary-binary trees (e.g. independently choosing singleton leaves attached along an internal spine); the second contains the affine subclass counted below. Finiteness at ρ follows from the positive quadratic term; the smaller-argument series are analytic there. Differentiation below ρ shows R(z)<1 for positive z<ρ, and the implicit-function theorem and Pringsheim's theorem imply R(ρ)=1. The derivative in z and second derivative in the unknown are positive. The standard positive smooth implicit-function scheme therefore gives square-root asymptotics a_n ~ C ρ^(-n)n^(-3/2), with dented continuation at the unique dominant singularity. Uniqueness follows from aperiodicity and positivity (all chain lengths occur; H has every size from two onwards). See e.g. [Panagiotou and Stufler, Scaling limits of random Pólya trees](https://arxiv.org/pdf/1502.07180) for cycle-index and restricted-degree analytic methods.

Every valid prefix can be completed by zero digits, giving a restricted canonical tree of size one plus the sum of the prefix degrees. As in the unrestricted proof, the count of prefixes is bounded by the sum over restricted trees of size at most n of one plus their trailing-zero counts.

Let Q(z) sum these trailing-zero counts over trees, and L(z) sum the numbers of root leaf children. The two-vertex chain is lexicographically the least nonleaf child. If the least nonleaf child has size at least three, deleting it produces an R-tree with no two-vertex-chain child. Denote the latter generating function by U(z). Removing the last nonleaf child leaves the child's trailing zero contribution plus the root leaves; when that child is the two-vertex chain its contribution is one. Thus coefficientwise

    Q ≤ L + T + UQ,
    L ≤ T z/(1-z).

The inequality for L follows by counting the possible deletions of one or more root leaf children. Also U(ρ)<R(ρ)=1, because the tree consisting of a root with a single two-vertex-chain child is counted by R but not U. U is obtained from the finite cycle-index expression for R by removing the two-vertex chain from its allowed child series. It is analytic in T(z) and the smaller-argument series. Consequently the coefficients of (Tz/(1-z)+T)/(1-U) are O(a_n) by square-root singularity transfer. There are O(a_n) prefixes in total since ∑_{m≤n}a_m=O(a_n). The local modifications cost constant work for each visited prefix, and the arrays and DFS stack occupy O(n) words.

## Affine and constant special cases

For nonautonomous affine problems (d=1), at most one nonleaf child is allowed at each vertex. The canonical code is a positive composition of n−1, followed by zeros. There are 2^(n−2) such codes for n≥2 and one for n=1. Generate the positive composition digits directly in either lexicographic direction, using a zero-initialized array and undoing each digit on return. The number of recursion states is 2^(n−1) for n≥2; this avoids the linear average trailing-zero overhead of the ordinary prefix algorithm. The autonomous d=1 chain and nonautonomous d=0 star have one code per order, with O(n) initialization. The autonomous d=0 class has only order one.

## Exact replay

Run `python -B verify.py 15`. The independent unrestricted multiset-of-subtrees catalog is filtered recursively and compared word for word in both directions. This is an independent check of the two restricted generators and the separate affine composition generator, not a benchmark of full RK solution time. The generator itself does not perform the exhaustive filtering. Recorded counts and prefix counts are in verify.txt.
