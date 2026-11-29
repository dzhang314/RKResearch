# A universal quartic live-rank cap after four actual ghosts

Any strict fourteen-stage ordinary order-ten tableau over a characteristic-zero field with at least four zero output weights has
```
rank(B F4) ≤ 1,
```
with B=diag b and the actual pure grade-four flag F4. This holds for either possible f4, and does not assume invisible quadratic or cubic defects, distinct internal clocks, nonnegative b, or positive reflected labels. This short proof replaces the separate rank-two quartic-live branch analyses in the earlier unpublished notebook.

Use the actual [order-ten equality room](../ERK10-FOURTEEN-STAGE-EQUALITY.md): f5=5, V3=Ann(E5) has dimension three, physical terminal 14 is live at c14=1 with e14∈E5, and the true quadratic adjoint generator h has h13≠0 and c13≠1. In particular F4 is pointwise zero at terminal 14 by the true paid product with e14. The [full-row rigidity](../erk10-full-row-clock-rigidity/README.md) says that V3 has at most one clock eigenline, which if present is Kh, hence not at c=1; thus no two-dimensional subspace of V3 is clock-invariant. Rational anchored moment Gram matrices described below are nonsingular over any characteristic-zero field.

## 1. A weighted old live space with terminal removed

Let S be the subset of actual stages with b_i≠0 and c_i≠1. For z zero weights, |S|≤13−z≤9. Let L=F4|S, a subspace of the actual coordinate space K^S. Its rank equals rank(B F4): the weight map B is invertible on these coordinates, and any nonzero weighted pure direction it loses would be supported only at clock 1, a prohibited clock eigenrow inside V3. Membership BF4⊂V3 is the truly paid grade-four times grade-five product.

On K^S the form
```
⟨u,v⟩_β=∑_(i∈S) b_i(1−c_i) u_i v_i
```
is nondegenerate by definition of S. The values on S of ordinary polynomials through degree four form a nonsingular five-plane P: its exact Gram is the integral pairing ∫₀¹(1−X)PQ, whose rational determinant is nonzero (positive definiteness over the reals proves the nonzero rational determinant, not a property of the individual b_i). All terms through degree nine are paid even if some live weight at c=1 was removed because it contributes zero to this form. The actual direction L is orthogonal to P, since a pure grade four multiplied by a model degree four with one reflected mark costs nine. The same genuine budget makes L totally isotropic (two pure grade-four factors and one reflected mark). Hence if r=dim L, then 2r≤dim(P^⊥)=|S|−5. This follows from L⊂L^⊥ in the nondegenerate complement P^⊥, and uses no classification of signs or Witt decomposition.

If r≥2, these inequalities force precisely r=2, z=4, |S|=9, with actual 14 the only live stage at c=1.

## 2. Equality turns the live restriction into a forbidden clock plane

Still assume r=2. The two-dimensional L cannot be clock-invariant, because multiplying by the actual diagonal b on S and extending by zero would make BF4 a forbidden two-dimensional clock-invariant subspace of V3 (F4 is zero at terminal). Thus dim(L+C L)≥3. Since F5 actually contains F4+C F4, its physical live restriction has rank at least three, so its ghost-only kernel has dimension at most two.

The whole V3 cannot vanish off S. Indeed if it did, every internal ghost coordinate vector would be in E5=Ann(V3) by ordinary double annihilator. Such a vector itself lies in F5: its physical origin coordinate is zero, and its five paid ordinary clock moments vanish, so its degree-five model is XQ with Q of degree at most four orthogonal to all polynomials through degree four against X. The nonsingular rational anchored Gram forces Q=0. With four ghosts there are at least three such distinct internal directions, contradicting the at-most-two-dimensional ghost kernel. This step intentionally does not put a potential ghost origin indicator into F5.

Therefore the part of V3 supported on S is exactly BF4: it contains this two-plane and is not all of the three-space. By zero extension of coordinate rows, this part is precisely the annihilator of E5|S, so the latter has dimension 9−2=7. But E4|S already contains P+L of dimension 5+2=7; the sum is direct by nonsingularity of P and orthogonality. Therefore E4|S=E5|S. Since the original C E4⊂E5, their common restriction is clock-invariant. Its two-dimensional annihilator is similarly invariant under the same diagonal clock; extending rows by zero is compatible with that clock. This produces a two-dimensional invariant subspace of V3, forbidden. Thus r≤1 as claimed.

One useful immediate consequence: if BF3 is nonzero, it is the same line as BF4 and is C-invariant (because C F3⊂F4). Full-row rigidity then forces the actual h to be singleton and wholly live. This consequence does not by itself exclude the remaining visible cubic line, nor any of the z≤3 strata. No new arithmetic certificate or end-to-end Lean claim is hidden in this argument.
