# Root-degree-first canonical rooted-tree ordering

The root degree is the number of children of the root. For fixed order n,
compare rooted trees first by root degree, then by their ascending
Butcher–Verner (BV) split code. The reversed ordering reverses both keys.
These orders both admit O(1) amortized generation time and O(n) RAM words
of working space, excluding copying the mutable output representation.

## Proof

Use the BV code decomposition D(T)=(q) || D(L) || D(R), where R is the
largest root branch in BV order, q is its order, and L is the tree
remaining after that branch is removed. The leaf has empty code. The
first k entries of D(T), where k is the root degree, are exactly the
nonincreasing orders of the k root branches: repeatedly following the
left remainder removes one branch at a time, and no right-branch code is
read until the remainder is a leaf.

Consequently each integer partition of n-1 specifies a nonempty,
contiguous block in BV order. The corresponding prefixes are prefix-free,
since their entries all sum to n-1 and are positive. Enumerating all
partitions with a fixed number of parts in lexicographic order is simple:
for remaining sum m, remaining number of parts k, and upper bound c on
the next part, choose q from ceil(m/k) through min(c,m-k+1); recur with
(m-q,k-1,q). Every visited prefix is extendible. Reversing the choices
reverses the order.

Run the existing BV prefix DFS once per partition, forcing the digits of
that partition before descending through the unrestricted suffix. All
unrestricted subtrees of the BV prefix trie are disjoint. Their combined
traversal cost is at most the original BV traversal cost, O(a_n), by the
neighboring BV packet. The repeated initialization, forced-prefix work,
and outer partition enumeration together take O(n p(n-1)+n²) time, where
p is the integer partition count. The classical subexponential bound
p(m)=exp(O(sqrt(m))) and Otter's exponential asymptotic for a_n give
n p(n-1)+n²=o(a_n). The partition recursion, BV continuation arrays and
DFS stack each need O(n) words. Descending root degrees, descending
partition choices, and descending suffix choices produce exactly the
reverse output.

This construction also permits other root-partition statistics as
primary keys: for example the number of nonleaf root branches, which is
the degree of the outer derivative with respect to state variables in
the nonautonomous RK specialization. If the range of a statistic has
polynomial size and it is computable in polynomial time, repeated
partition passes in statistic order still cost only o(a_n). This is a
family of natural BV-based block rearrangements, not a claim of independent canonical
sequence constructions or literature novelty.

## Replay

Run bash reproduce.sh from this directory. The test compares both
directions to an independently sorted exhaustive BV reference through
order 16. Only the verification oracle stores the catalog; the generator
itself does not. The patch adds the forced-prefix argument to a temporary
copy of the existing BV verifier, without altering the pinned original.
