# Strict common nonzero diagonal over nonreduced rings

**Status:** written proof; not yet Lean-formalized.

Let R be a nonzero commutative unital ring with a nonzero nilpotent,
and let p! be invertible. Write s_E, s_D, s_S for the minimum stages
of order at least p with explicit, lower-triangular, and common
nonzero-diagonal tableaux, respectively. The diagonal in the third
class is not required to be a unit. Then
```
s_D(R,p) <= s_S(R,p) <= 2 s_E(R,p).
```
Combining the [localized upper](../moenius-localized-upper/README.md)
and [triangular lower](../moenius-asymptotic-lower-refinement/README.md)
bounds gives uniform Theta(p^(3/2)) growth for this SDIRK class,
where p ranges over admissible orders. The finite upper coefficient is
10/3 and the asymptotic upper coefficient is 8/3. The lower asymptotic
coefficient remains sqrt(2)/6. This does not establish an upper
asymptotic bound for SDIRK over fields or with unit diagonal.

## Proof by exact conversion

Choose a nonzero square-zero element gamma. For instance, if u has
least vanishing power k>=2, take gamma=u^(k-1).

Replace each source ERK stage i by two stages (i,1),(i,2), ordered
lexicographically. Both have diagonal gamma, and both have the original
coefficients a_ih on completed earlier stages (h,2). In addition,
stage (i,2) has coefficient -gamma on (i,1).
For stage (i,1) with i>1 put -gamma on (1,1); the first stage
(1,1) has only diagonal gamma. Give (i,2) output weight b_i and
(i,1) output weight zero.

Induct on i, assuming all completed earlier stages have exact source
tree weights. For every rooted tree, stage (i,1) agrees with source
stage i modulo (gamma), by induction on tree size. For a child u
of a rooted tree, the input to the child factor in stage (i,2)
differs from the source by
```
gamma (Phi_u(i,2) - Phi_u(i,1)).
```
By the smaller-tree induction on (i,2), the first weight equals the
source; the second differs by an element of (gamma). Thus the displayed
difference vanishes, and taking the product over children gives exact
agreement. The leaf weight is 1. This proves equality of every
elementary weight, not merely those through order p.

## A simplifying-assumption obstruction over reduced rings

For a consistent lower-triangular tableau with common diagonal gamma,
the simultaneous classical D(1), D(2) assumptions force gamma^(2s)=0.
Define the denominator-cleared defects
```
d1 = b^T A - b^T (I-C)
d2 = 2 b^T C A - b^T (I-C^2).
```
Entrywise expansion gives
```
d2 - d1 (C+(gamma+1)I) = b^T (M-gamma^2 I)
M_ij = a_ij (2c_i-c_j-gamma-1)   (i>j)
M_ij = 0                        (i<=j).
```
If both defects vanish, b^T M = gamma^2 b^T. As M^s=0, this gives
gamma^(2s) b^T=0, hence gamma^(2s)=0 by consistency. This excludes
simultaneous global D(1), D(2) for strict SDIRK over reduced rings,
but not generalized adjoint constructions.
