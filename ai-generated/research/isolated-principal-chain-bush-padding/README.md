# Exact order via isolated chain and bush corrections

**Status:** written proof, not yet Lean-formalized.

Given any lower-triangular RK tableau over a commutative unital ring
and any p>=1, append p stages to change the elementary weight of
the (p+1)-vertex chain by an arbitrary scalar lambda, preserving
every other elementary weight through grade p+1. An analogous
construction changes only the (p+1)-vertex bush if p! is a unit.
Both preserve the original class (ERK, DIRK, or SDIRK), including
the common diagonal. For p>=2 the two trees are distinct.

## Chain

Use the original first stage as level zero, with diagonal gamma.
Append levels i=1,...,p, each with diagonal gamma and sole
strict-lower coefficient 1 on the previous level. Add lambda to
the output weight on level p and subtract lambda at level p-1.
Write psi_i(t) for the tree weight at level i. The output change
is lambda times psi_p(t)-psi_(p-1)(t).

Induct on tree height (in edges). Consecutive levels agree
whenever height(t)<i: the leaf weight is 1, and each child u
contributes gamma*psi_i(u)+psi_(i-1)(u), which is equal at
consecutive levels by the smaller-height induction. For the
chain of height i, the analogous difference is 1, since
the difference of current-level weights of its sole child
vanishes and the previous-level difference is 1. The base chain
of height one gives (gamma+1)-gamma=1.

Among trees of at most p+1 vertices only the (p+1)-vertex chain
has height p or greater, proving the claim.

## Bush

Use the first stage as alpha=0. Append stages alpha=1,...,p
with diagonal gamma and sole strict-lower coefficient alpha
on the original first stage. The stage tree weight psi_alpha(t)
is a polynomial in alpha of degree at most |t|-1. Each child u
contributes gamma*psi_alpha(u)+alpha*psi_0(u), a polynomial
of degree at most max(|u|-1,1). If t is not a bush, at least one
child is nonleaf, so the total degree is at most |t|-2.
For the (p+1)-vertex bush the polynomial is (gamma+alpha)^p.

Add output weights lambda/p! times (-1)^(p-alpha) binom(p,alpha)
at alpha=0,...,p. The pth finite difference vanishes on degrees
below p and equals p! on a monic degree-p polynomial.
These are integer polynomial identities, so they remain valid
over the stated coefficient ring.

## Exact-order corollary

Over a nonzero commutative ring, let m_>=p and m_=p denote the
minimum stage counts for order at least p and exact order p,
respectively, for any fixed tableau class. Then
```
m_>=p <= m_=p <= m_>=p+p.
```
If an attaining order-at-least-p tableau already violates some
grade-(p+1) equation, no change is needed. Otherwise (p+1)! is
a unit by the chain equation; the first correction with lambda=1
breaks that equation. Hence any leading asymptotic p^(3/2)
upper constant transfers unchanged from at-least to exact order.
This also applies with a prescribed common diagonal.

For accuracy studies the gadgets independently control chain
(stability-polynomial) and bush (quadrature) principal defects
while all other principal tree defects stay fixed.
