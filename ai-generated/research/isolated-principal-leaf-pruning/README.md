# Sparse isolated principal-tree corrections by leaf pruning

**Status:** written proof, not yet Lean-formalized.

Fix a rooted tree T with n=p+1 vertices, p>=1, and an arbitrary
lower-triangular tableau over a commutative unital ring in which p!
is a unit. One may extend the tableau so that every elementary
weight through grade n is unchanged except that of T, which is
shifted by an arbitrary scalar lambda. The original tableau class,
including a prescribed common diagonal, is preserved. Fewer than
3^(n/3)/(1-3^(-1/3)) additional stages suffice.

## Construction

Let gamma be the original first-stage diagonal. Label the leaves
of T other than the root. For every subset J of these leaves,
delete only the original leaves in J, obtaining T_J. Use one
stage for each distinct isomorphism type of rooted subtree
occurring at a vertex of some T_J. Order by size and reuse the
original first stage for the singleton. Each new stage U has
diagonal gamma and strict-lower coefficient on stage V equal
to the number of immediate branches of U isomorphic to V.
All other new entries vanish.

Add lambda*(-1)^|J|/|Aut(T)| to the output weight on stage T_J,
summing contributions for identical stages. The automorphism
order is a unit, since the automorphism group fixes the root
and embeds into the symmetric group on p vertices.

## Proof

The weight of a source rooted tree S at stage U counts
root-preserving maps from S into U. Each source parent-child
edge traverses a target edge of weight 1 or stays at a target
vertex with weight gamma. The weight of a map is gamma to
the number of stationary edges. This is the RK recursion:
the coefficient for each immediate target branch counts
its multiplicity.

Embed T_J in the original labelled T. In the alternating
sum over J, a map missing any original target leaf cancels
because the missing leaf may independently be deleted or
retained. A surviving map hits every original target leaf,
and therefore traverses every edge of T. For |S|<=n there
are at most n-1 source edges: all must be distinct target
edge traversals, with no stationary edges. The surviving
maps are precisely rooted isomorphisms, and their number
is |Aut(T)| if S is isomorphic to T, zero otherwise.
This proves the isolated correction.

## Stage count

For an original rooted subtree of size m>1, let r_v count
the direct leaf children of each internal vertex v. Pruning
original leaves creates at most product_v (r_v+1) variants,
since direct leaf children are isomorphic. The integers
r_v+1 sum to m, so their product is at most 3^(m/3).
A singleton also satisfies this bound.

Sort the sizes m_i of the n subtrees rooted at original vertices
in nonincreasing order. No earlier vertex can be a proper
descendant of vertex i, since its subtree is no smaller.
Thus m_i<=n-i+1. Summing the variant bound gives fewer than
3^(n/3)/(1-3^(-1/3)) types; merging and reusing the singleton
only decreases the additional stages. The bound is constructive,
not asserted optimal.

For chains and bushes exactly p new stages suffice, as in the
[isolated chain and bush construction](../isolated-principal-chain-bush-padding/README.md).
This provides an exact independent control for signed principal
errors without building the full universal tree-indexed tableau.
