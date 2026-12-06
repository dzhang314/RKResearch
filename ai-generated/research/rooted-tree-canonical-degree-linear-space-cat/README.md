# Canonical preorder degree words: bidirectional constant-amortized generation

**Theorem.** The rooted unordered trees of fixed order n, ordered
lexicographically by their canonical preorder outdegree words, can be
generated in either direction in O(1) amortized time per tree and O(n)
working RAM words. As for BH, BF and BV, the output is a mutable code;
copying or printing all n entries at every visit is excluded.

This is a fourth independent canonical integer-sequence order, not
merely a rearrangement of BV blocks. The encoding is the classical
preorder degree (Łukasiewicz) word, shifted by one from the convention
that records outdegree minus one. We establish the generation algorithm
and bound below, without claiming historical novelty of the encoding
or its enumeration.

## 1. Canonical degree word

Write the number of children of each vertex in preorder, arranging
the children of every vertex in decreasing lexicographic order of their
own canonical words. A leaf is (0), and a two-vertex chain is (1,0).
The root's entry determines how many complete subtree words follow.
Such words are prefix-free: starting with one open vertex slot,
reading a digit d changes the open-slot count by d−1; the count is
positive before the end and zero exactly at the end. Hence a complete
word uniquely identifies an ordered tree and sorting at every vertex
makes it a unique representative of the unordered tree.

For fixed n, either orientation is natural: descending degree words
begin with the bushy tree; ascending words begin with the tall tree.
The order differs from BH, BF and BV already at n=5 when all are
oriented tall-first. It also differs from the root-degree-first BV
order and from the leaf-count-first order. For example the word
(1,3,0,0,0) precedes (2,1,0,1,0) in ascending degree-word order,
although they respectively have three and two leaves.

The code is useful in RK analysis because each entry is the order
of differentiation at that vertex of the autonomous elementary
differential. The number of zeros is the number of leaves, and the
maximum entry gives the smallest degree of an autonomous polynomial
vector field on which the tree can potentially be nonzero.

## 2. Prefix traversal

Maintain a single mutable prefix D, remaining child slots rem for each
open vertex, and a continuation pair after for each vertex. The pair
specifies the next parent and preceding sibling when that vertex's
entire subtree closes. At each step choose a degree d between zero and
the remaining edge budget n−1−S, where S is the sum of preceding digits.
Use the preceding sibling's complete word as a lexicographic upper
bound, when there is one. Each digit may be at most the corresponding
bound digit while the comparison is tight.

Only one active copy window is needed. If an outer comparison is
tight, the current prefix equals the corresponding reference prefix.
Whenever a nested sibling comparison begins inside this prefix, the
reference tree already has its children in canonical order. Its
next child word is no greater than the previous child word that
was just copied. Therefore the outer constraint implies all still
relevant nested constraints. If the current digit is less than the
outer bound, it is also less than every still-tight nested bound;
all are released. If the outer bound is copied to its end, prefix
freeness ensures that the subtree has ended, so no nested comparison
remains. When there is no active cap, a new sibling starts its own
comparison. The argument also shows that no canonical word is pruned:
the imposed outer constraint is necessary, and all other sibling
constraints are enforced when not implied by it.

When placing a child of p, decrement rem[p]. If slots remain, its
continuation is (p,i), where i is its own index; otherwise inherit
after[p]. Thus closing a subtree skips any number of completed
ancestors in one operation. Undo the one decrement on return.
The complete implementation is verify.py. The traversal visits
only prefixes with edge sum at most n−1 and emits only completed words
of length n. It deliberately visits some smaller completed words.
Reversing all digit loops reverses the generated lexicographic order.

## 3. Constant amortized time

Every visited prefix can be completed by giving all outstanding
vertex slots degree zero. This preserves canonical order, because
zero is the least possible digit. If its edge sum is S, the completed
tree has order 1+S≤n. Let q(t) denote the number of trailing zeros
in the canonical degree word of t. Each tree is the zero-padded
completion of at most q(t)+1 nonempty prefixes. Thus it suffices
to bound the cumulative sum of these trailing-zero counts.

Let a_m count rooted unordered trees of order m,
Q_m be the sum of q(t) over those trees, and T(z), Q(z) their ordinary
generating functions. Write l(t) for the number of leaf children of
the root. If t has a nonleaf child, let v be its least nonleaf child
in degree-word order. Then q(t)=l(t)+q(v). With no nonleaf child,
q(t)=l(t), except for the leaf itself, whose q(t)=1.

The generating function for the sum of l(t) is
L(z)=T(z)z/(1−z), since removing j leaf children from a root gives
a bijection from trees with at least j root leaves to all rooted
trees of order smaller by j. The least nonleaf tree is the two-vertex
chain (1,0), whose trailing-zero count is one. If |v|≥3, t cannot
have a two-vertex chain child. Removing v gives a tree u still
without such a child. The generating function for trees u of this
kind is U(z)=(1−z²)T(z), obtained by removing every copy of the
two-vertex chain at the root. Each pair (u,v) determines at most
one original t; requiring v to be the least nonleaf child can
only decrease the coefficient count. We obtain the coefficientwise
inequality

    Q(z) ≤ L(z)+T(z)+U(z)Q(z),

hence Q(z) ≤ (L(z)+T(z))/(1−U(z)), by nonnegative iteration.

The classical rooted-tree asymptotic of [Otter (1948)](https://doi.org/10.2307/1969046)
is a_m ~ C ρ^(−m)m^(−3/2), with T(ρ)=1 and a square-root singularity at
ρ, the unique singularity on its circle of convergence. The underlying
Pólya functional equation gives the analytic square-root expansion in
a dented neighborhood of ρ. Since U has nonnegative coefficients,
|U(z)|≤U(ρ)=1−ρ²<1 for |z|≤ρ, so the bounding generating function
has no additional singularities on that disk and is analytic in
a sufficiently small dented continuation domain. It has a convergent
expansion in powers of sqrt(1−z/ρ). Square-root coefficient transfer
gives Q_m=O(ρ^(−m)m^(−3/2))=O(a_m).
Consequently the number of visited prefixes is at most
1+sum_(m≤n)(a_m+Q_m)=O(a_n), by the exponential growth of a_m.

Each prefix edge performs a constant number of word operations.
No comparison scans, subtree recomputation, or full output copies
are needed. Recursion depth and every work array have length O(n),
and the two traversal directions visit exactly the same prefixes.
This proves the theorem.

## 4. Exact test

The independent oracle builds all multisets of previously enumerated
branches, sorts each multiset into decreasing lex order, and sorts
the resulting complete codes. Only the oracle stores the catalog.
Run `python verify.py 16` and compare verify.txt: both traversal
directions match every code through order 16 (235,381 trees of
order 16; 1,572,725 visited prefixes per direction).
