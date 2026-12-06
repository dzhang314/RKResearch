# Linear-space constant-amortized generation in canonical subtree-weight order

**Theorem (algorithmic result).** For a fixed positive integer $n$, the
canonical preorder subtree-size words of unlabeled unordered rooted trees
on $n$ vertices can be visited exactly once in either direction of numerical
lexicographic order with $O(n)$ working words and $O(1)$ amortized work
per visited tree, after linear initialization. Each visit exposes the same
mutable $n$-entry array. Serializing or copying an entire word is not
included in the generation cost, just as for the Beyer–Hedetniemi generator.

The canonical encoding is Brown and Fenner's [canonical weight sequence](https://doi.org/10.7155/jgaa.00556):
each vertex's label is its subtree order, and sibling subtree words are
listed in nonincreasing lexicographic order. This order is not the
Beyer–Hedetniemi canonical depth order or its reversal. The first discrepancy
is at order five between BH ranks 4 and 5:
$(0,1,2,3,1)$ has weight word $(5,3,2,1,1)$, whereas
$(0,1,2,2,2)$ has weight word $(5,4,1,1,1)$.
The latter precedes the former in decreasing weight order.

This is a mathematical construction and independent exact executable
replay, not a Lean theorem or a claim of established historical priority.
The 2021 paper gives recursive weight-word generation and practical
timings, with a uniform-cost assumption for string operations. The present
proof establishes the simultaneous streaming complexity guarantees without
an exponential cache. We have not found the same algorithm in the literature.

## 1. The valid-prefix traversal

Number the preorder positions from zero. A subtree starting at position
$i$ with weight $w_i$ occupies exactly the half-open interval
$[i,i+w_i)$. The root weight is fixed to $n$. A partly constructed
word determines each open vertex's prescribed subtree end and the
current parent $p$ for the next position $i$.

Let $j$ denote the start of the preceding sibling of the next vertex,
if any. If the current prefix is not constrained by a comparison with
a copied earlier subtree, the possible next weights are all integers
from 1 through
$$
  \min(p+w_p-i,w_j),
$$
where the sibling bound is omitted if there is no preceding sibling.
A weight smaller than $w_j$ makes the lexicographic sibling comparison
strict. An equal weight requires the new subtree word to be no greater
than the preceding sibling word, whose entries are already available.

### Only one active bound is needed

An equal-size preceding-sibling comparison remains tight until the
first strict decrease, or until the compared subtree ends. Keep the
outermost tight comparison: its next source position and its target
subtree endpoint. All nested comparisons are redundant while its
prefix is being copied. Indeed, the corresponding source subtree is
canonical, and its current child subtree is no greater than its
previous sibling. Any preceding sibling word already completed in
the copied region agrees with the corresponding source word. Therefore
the outer bound is no larger than the local bound. The same argument
applies to every nested tight comparison.

While this comparison remains tight, the next source weight therefore
gives the largest allowed next weight. Equality advances the source
pointer; a strictly smaller weight makes the outer comparison and
every nested comparison containing that digit strict. In particular,
there is no new equality with a local preceding sibling at that
digit, since that sibling's weight is at least the source weight.
At the target subtree's end the bound is discharged. This leaves
exactly one copy pointer and one endpoint.

Conversely, every listed next weight permits completion. For a chosen
subtree, and for every still-open subtree, fill its unassigned vertex
slots with leaf children. This is the lexicographically least legal
completion of the prefix; taking a strict decrease never violates an
upper sibling comparison, and continuing with minimum digits cannot
violate a tight comparison. Each legal word must make one of the listed
choices, so depth-first traversal visits exactly the legal words.
Looping over the interval in descending or ascending order gives the
corresponding lexicographic ordering.

### Constant-time bookkeeping per prefix edge

Maintain four arrays: weights, subtree ends, most recent child starts,
and skip links. At an assigned child $i$ of parent $p$, its skip link
is $p$ if $i+w_i<p+w_p$, and otherwise the skip link of $p$.
It identifies the nearest ancestor with unfilled slots after the
new child subtree ends, without walking a chain of closed ancestors.
The next parent is $i$ when $w_i>1$, and the skip link when $w_i=1$.
The previous sibling pointer of $p$ is the only old array cell that
must be restored on returning from the recursive call; cells in the
unassigned suffix can be overwritten. The saved copy state and loop
index need constant words per stack frame. Each prefix edge therefore
costs constant operations in a word RAM, and the recursion depth is
at most $n$. No enumeration-sized catalog is used.

## 2. The prefix-count bound

Let $a_n$ be the number of rooted tree types of size $n$. For $n\ge2$,
each nonempty valid prefix has a unique lexicographically least completion:
append only ones. Thus, if $\ell(T)$ is the number of terminal ones in the
canonical weight word of $T$, the number of nonempty valid prefixes is
$$
 P_n=a_n+\sum_{|T|=n}\ell(T).
$$
The following injection bounds the second term without enumerating
prefixes or assuming their mean length is small.

At each vertex, follow its last nonleaf child if it has one. This defines
a path starting at the root and terminating at a vertex all of whose
children are leaves. The terminal ones in the entire weight word are
exactly the direct leaf children of vertices along this path, in
reverse path order. Consequently, designating a terminal one is
equivalent to specifying the path vertex $v$ and an ordinal
$k$ from 1 to the number of its direct leaf children.

From $(T,v,k)$ construct two rooted trees:
* $U$ is the subtree at $v$, with $k$ of its direct leaf children removed.
* $V$ is $T$ with the subtree at $v$ replaced by a bushy tree with $k$ leaves.

Their orders sum to $n+1$. The same last-nonleaf path of $V$ leads
to the replacement bushy tree: all its ancestor branches have only
shrunk, remain nonleaf, and were already the smallest nonleaf branch.
If a size is unchanged, the branch itself is unchanged. Therefore
$V$ identifies $v$ and $k$ uniquely. The rooted sum of $U$ and
the replacement bushy tree restores the original subtree. This is an
injection from marked terminal ones into ordered pairs of rooted trees
whose total order is $n+1$.

Joining the two roots of an ordered pair of total order $m$ gives an
unrooted $m$-vertex tree with one distinguished oriented edge. Such
objects inject into rooted (m)-vertex trees with one additional bit:
for a noncentral edge, root at its endpoint farther from the canonical
tree center and record its orientation relative to the center. For the
central edge of a bicentral tree, root at the tail and use a fixed bit.
The root and bit recover the edge and orientation. Hence the number of
ordered pairs is at most $2a_m$, and
$$
 P_n\le a_n+2a_{n+1}.
$$
The classical [Otter asymptotic](https://doi.org/10.2307/1969046),
$a_n\sim c\rho^{-n}n^{-3/2}$, implies that $a_{n+1}/a_n$
has a finite limit. Thus $P_n=O(a_n)$, as needed. The singleton
case has just one nonempty prefix.

Each prefix is visited and left once. The time is $O(P_n+n)=O(a_n)$
and the working space is $O(n)$. Reading a full $n$-entry copy
would of course take linear time per output.

## 3. Replay

`python3 verify.py 16` compares both streaming traversal directions
against independent Beyer–Hedetniemi depth enumeration followed by
canonical weight conversion and sorting. The verification harness,
not the streaming generator, stores the reference arrays. It also
checks each active comparison against the local sibling and interval
bounds, and confirms the prefix count against the sum of one plus
the number of trailing ones of each complete word (with the
one-vertex exception). The observed prefix count is 988,865 across
235,381 trees at order 16; the count/output ratio is about 4.201125.
