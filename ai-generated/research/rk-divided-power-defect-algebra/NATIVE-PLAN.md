# Native proof architecture for canonical stage count and exact-flow defect algebra

Status: source architecture only, no Lean compiler used. Target existing reviewed FiniteRootedTree, Φ, HasOrder, and module-style imports; no new tree syntax, no use of old RKCert.Tree bridge except where already needed. The mathematical general proofs and exact standalone replays are preserved separately.

## 1. Existing native providers to reuse

Do not reimplement these already checked components:
- RKCert/ReviewedNative/CanonicalProfileCoalesce.lean: Partition labels/representatives, canonicalPartition, reachable span, class-indicator membership and class-constant characterization, aggregateMatrix/Weight, full scalar_output and hasOrder_iff.
- CanonicalVisiblePrune.lean: Visible directed paths, arbitrary-multiplier Context, invisible ideal, path_readout (extracts one coordinate times a nonzero scalar), prunedMatrix/Weight and full Φ/output transport.
- CanonicalProfilePrune.lean: aggregate_reachable_top, reduced index/matrix/weight, reduced_scalar_output, reduced_hasOrder_iff, reduced_invisible_eq_bot.
- CanonicalSplitUniqueness.lean: literal TreeWord, insert and context evaluation; treeSpan and pairedSpan; permutation_of_same_series for full reachable and observable split tableaux.
- CanonicalReducedUniqueness.lean: pruned_treeSpan_top and reduced_permutation_of_same_series. End-to-end Lean 4.36.0 audit at ai-generated/lean/evidence/canonical-root-integration/README.md; checked standard axioms. Existing audit explicitly did not state a stage-minimum/count theorem.
- AbstractContextModel.lean: abstract commutative algebra model with A-like act and output, literal block factorization/rank bound. Checked audit.
- CausalMerge.lean and CausalStageMerge.lean: exact causal aggregation; lower_folded and diag_folded with chronological reps preserve triangularity and each retained diagonal.
- GradedColumns.lean: mat, diag, row, normTree, normalized unary/clock rules, treeSpace and its operators, probe_normTree and forestFactorial_isUnit.
- GradedDefects.lean and GradedProducts.lean: zeroSpace normalized differences, monomialStageDefect_mem, mat_zeroSpace_of_unit, diag_zeroSpace, zeroSpace_mul, zeroSpace_mul_treeSpace. These already implement the forward defect transport.
- DefectFiltrationOrder.lean: DefectFiltration.normTree_sub_pow_mem and scaled_tree_moments (order sufficiency for any primitive/advance/clock/product flag). DefectPrefix.lean, DefectBudget.lean, DefectLowGrades.lean: prefix construction and low-grade instances. New need is the exact all-grade recurrence and necessity, not duplicated sufficient-tree induction.
- FiniteRootedSeriesCertificate.lean: treeGrade and additive laws, markSpan, ClosedBelow, markSpan_eq_treeSpace, least_distinguishing_order, full_series_zero_iff_checked_marks. Existing rk-filtered-exact-order-verification packet uses a joint exact/actual grade-first model. Reuse for external exact certificates. Stage-only primitive checker adds a smaller-dimensional alternative.

## 2. Canonical stage minimum (shortest new native gate)

Add CanonicalStageMinimum.lean importing CanonicalReducedUniqueness and Mathlib.Data.Fintype.Card. The stage-count lower is a cardinality corollary of the existing end-to-end theorem. Suggested uncompiled proof skeleton, using actual checked identifiers:

    module
    
    public import RKCert.ReviewedNative.CanonicalReducedUniqueness
    public import Mathlib.Data.Fintype.Card
    
    @[expose] public section
    
    namespace RKResearch.CanonicalProfile.Partition
    open RKResearch RKResearch.CanonicalProfile RKResearch.CanonicalUniqueness
    open scoped Classical Matrix
    
    noncomputable section
    variable {K : Type*} [Field K] {s n : ℕ}
    variable {A : Matrix (Fin s) (Fin s) K}
    
    theorem reduced_card_le_original (P : Partition A n) (b : Fin s → K) :
        Fintype.card (P.ReducedIndex b) ≤ s := by
      have h₁ : Fintype.card (P.ReducedIndex b) ≤ Fintype.card (Fin n) :=
        Fintype.card_le_of_injective (fun i : P.ReducedIndex b => i.val)
          (fun _ _ h => Subtype.ext h)
      have onto : Function.Surjective P.label := fun a => ⟨P.rep a, P.label_rep a⟩
      have h₂ := Fintype.card_le_of_surjective P.label onto
      simpa only [Fintype.card_fin] using h₁.trans h₂
    
    theorem reduced_card_le_equivalent (P : Partition A n) (b : Fin s → K)
        {s' : ℕ} (B : Matrix (Fin s') (Fin s') K) (d : Fin s' → K)
        (same : ∀ t : FiniteRootedTree, b ⬝ᵥ Φ t A = d ⬝ᵥ Φ t B) :
        Fintype.card (P.ReducedIndex b) ≤ s' := by
      let Q := canonicalPartition B
      obtain ⟨e, _, _⟩ := reduced_permutation_of_same_series P Q b d same
      exact (Fintype.card_congr e).ge.trans (reduced_card_le_original Q d)
    
    end
    end RKResearch.CanonicalProfile.Partition

Check the final transitivity expression at compilation (a calc rewriting by card_congr is equally simple). The conclusion is minimum for the full scalar series, not over tableaux paying only a prescribed finite classical order. Attainment is the existing reduced_scalar_output; reindex the finite ReducedIndex type to Fin its card using Fintype.equivFin. Generalize the reindex_mulVec/reindex_phi pattern in RationalDonorChain from ℚ to CommSemiring and transport dotProduct by Equiv.sum_comp. Do not require a nonempty stage type, because the identically zero series has zero-stage reduction.

### 2.1. Chronology-preserving attainment

Current canonicalPartition deliberately chooses an unordered profile label; do not assert it is chronological. Define a new earliestPartition:
1. For each physical i:Fin s, filter Finset.univ by profile A j = profile A i, nonempty because i belongs. Let firstRep(i) be its min'.
2. Membership and min'_le give equal profiles and firstRep(i)≤i. Equal profiles iff equal firstRep, by equality of the filtered sets and transitivity. Hence firstRep idempotent.
3. Enumerate the image S=univ.image firstRep by S.orderIsoOfFin rfl. Set rep to the underlying increasing embedding and label i to the inverse image of firstRep(i). Then label_rep, label_eq_iff, StrictMono rep and rep(label i)≤i.
4. Use the existing Partition structure. aggregateMatrix definition is the same fiber-row sum as CausalStageMerge.foldedMatrix. Apply lower_folded and diag_folded. ERK follows from lower triangularity and zero diagonal, strict SDIRK from preserved common nonzero diagonal; generic DIRK preserves each diagonal. Pruning selects a principal subtype; its inherited order preserves lower triangularity and diagonal immediately. Reindex via the increasing orderIsoOfFin of the visible set.
5. Combine with card lower to get minimum in each of the triangular classes, not only arbitrary tableaux. Two physically minimum tableaux are their own reduction up to permutation: if original count equals reduced count, the two inequalities through class count are equal, so surjective label is bijective and visible set is full. Fibers are singletons, giving the original entries exactly.

### 2.2. Literal finite Hankel minor of full reduced width

Minimality above does not depend on a new finite-minor theorem. To formalize the exact Hankel rank too:
- Let literalRowSpan be the Submodule of dual rows spanned by (row b).comp ((C.context A).eval A) for literal TreeWord C.
- Show this span stable under right composition by mat A and by diag(Φ t A) using linearity in the row and TreeWord.through/multiply constructors. For a fixed row ℓ, the expression ℓ.comp(diag u) is also linear in u; under treeSpan=⊤ the literal-multiplier result thus extends to arbitrary coordinate u.
- Induct arbitrary Context to conclude its readout is in literalRowSpan.
- For each visible coordinate, existing path_readout gives a nonzero multiple of projection i. In the field, cancel scalar via smul_mem. Coordinate projections span the full dual (finite sum over coordinate basis), so literalRowSpan=⊤.
- Select literal bases of both tree columns and stump rows from their spanning ranges by finite-dimensional basis extraction. Then the square matrix of pairings is product of the row basis matrix and the column basis matrix; both invertible. This supplies a nonsingular minor of width m, while every finite block factors through K^m. Handle m=0 by empty matrix or zero series. Exact full-rank characterization follows. This reuses path_readout and permutation proof, not a new free algebra construction.

## 3. Ring literal stump operator and exact dual recurrence

TreeWord constructors are independent of coefficient type, but current Context.eval is under Field. Generalize only the evaluation to CommRing without modifying provider:
- cost empty=0, through=1+cost, multiply u C=treeGrade u + cost C.
- Use FiniteSeries.treeGrade_unary/rootedSum/succ to prove order(C.insert t)=order(t)+cost(C), by induction on C.generalizing t.
- Define ringOperator C : (ι→R)→ₗ[R](ι→R) with empty=id, through=(operator C).comp(mat A), multiply=(operator C).comp(diag(Φ u A)). The same three-case insertion proof as TreeWord.eval_tree works. Define output row by composition with row b.

### 3.1. Paid normalization, no polynomial integration

Define riseFrom(m,0)=1, riseFrom(m,k+1)=riseFrom(m,k)(m+k) over Nat. Prove riseFrom(m,k+1)=m riseFrom(m+1,k) by induction. The unit lemma for its cast follows by induction using HasOrder.natCast_isUnit whenever m>0 and m+k≤p+1. Define chainRead_i = row b .comp (mat A)^i. Induct i on normalized trees:
    (riseFrom (t.order) (i+1) : R) * chainRead_i(normTree A t) = 1
for order(t)+i≤p. Base is probe_normTree with probe k=0; successor applies IH to .leaf ◂ t, rewrites normTree_unary, map_smul, pow_succ and riseFrom shift. This is denominator-cleared, requiring only CommRing.

Apply to t, [t], and t◂leaf (same order as extension) to derive by unit cancellation:
    L_i(C N_t)=m L_{i+1}(N_t);
    L_i(N_t)=(m+i+1)L_{i+1}(N_t).
Subtract and cancel forestFactorial_isUnit to get L_i C = L_i−(i+1)L_{i+1} on treeSpace A q if q+1+i+1≤p. Similarly compare normTree_rootedSum u t against normalized repeated addBush k to get F_u L_i diag(Φ u)=L_i C^k on treeSpace when order budget holds; F_u is unit. Existing normTree_clock and treeSpace_mul transfer all operations. Induct in k for repeated clock formula using Pascal.

For universal coefficients, work with finite coefficient lists (or Polynomial R as a compact index encoding, not the integration model). Encode row Σ_i a_i L_i. Extension shifts list by prefix zero. Clock multiplier changes coefficients a_i↦a_i−i a_{i−1} (outside-range coefficients zero). Fixed tree multiplier applies this transform k=treeGrade u times and scales by Ring.inverse forestFactorial(u), which is justified by paid units. Each transform increases maximum index by at most its cost. Process TreeWord from its outside to its input end (induct on constructors, which add at the input). For arbitrary v in treeSpace, its input operation lies in the correspondingly higher treeSpace by native mat_treeSpace/treeSpace_mul; invoke IH there, then paid shift identity. This proves exact universal stump-row restriction without introducing analytic integration, rational-function localization, or all-field hypotheses. Polynomial description P↦P−XP−X²P′ optional; coefficient proof is simpler.

### 3.2. Rectangular rank and unit chain minor

Rows with costs≤R and columns orders≤D, D+R≤p: the new chain reduction gives a factorization through Fin(R+1). The normalized same-order column identity gives factorization through Fin D after multiplying columns by unit forest factorials. Over fields use Matrix.rank_mul_le_left/right; over arbitrary comm rings prove vanishing of larger minors by determinant multilinearity/Cauchy–Binet (not field rank). Any literal row, even arbitrary set of labels, respects cost budget.

For lower minor take k=min(D,R+1), chains of orders1..k and first k chain stumps. Their matrix H has denominator-cleared entries ((i+j+1)!:R) H_ij=1. Avoid a new determinant derivation: Mathlib.LinearAlgebra.Vandermonde already provides det_eval_matrixOfPolynomials_eq_det_vandermonde for monic degree-graded polynomials, over CommRing. Let P_i=Polynomial.descPochhammer R i. After reversing H rows and transposing, scale row j by (k+j)!:
    E_{j,i} = H_{k−1−i,j} · (k+j)! = descFactorial(k+j,i).
The equality follows directly from the denominator-cleared H entry and Nat.factorial_mul_descFactorial (no inverse needed). It equals P_i evaluated at cast(k+j) by descPochhammer_eval_eq_descFactorial. Monic and degree lemmas descPochhammer_natDegree and monic_descPochhammer are already imported by Vandermonde; check Nontrivial ring as needed. Therefore det E is the Vandermonde product of differences (j−i), each a unit by the paid integer lemma. Column scales and reversing-row sign are units; Matrix.det_mul, det_transpose, det_permute and IsUnit cancellation give IsUnit H.det. This works with zero divisors, not just positive Hilbert matrices. The empty k=0 case is trivial if used.

For canonical chain complement, fix D with 2D−1≤p. Let K_D=span of A^j1 j<D. The unit H pairing implies these columns form a free D-module; multiplication by H inverse gives the explicit coefficient recovery from first D chain reads. Every raw tree through order D differs by its scaled normalized shape defect from the same-grade chain vector. Forest units show treeSpace A (D−1)=K_D⊔zeroSpace A (D−1). Ring stump operator transports zeroSpace through added grade by existing mat_zeroSpace and zeroSpace_mul_treeSpace; row b kills at paid grade (probe_zeroSpace with k=0). Hence first D chain reads kill zeroSpace but are nondegenerate on K_D: the intersection is zero, giving a split direct sum, and zeroSpace is exactly the common kernel of every stump through cost p−D on treeSpace. Use matrix unit inverse cancellation, not finite-dimensional injective implies surjective over rings. Over fields infer dimensions; no claim that arbitrary ring defect submodule is free.

## 4. Raw divided-power defects and normalized exact recurrence

### 4.1. New denominator-free raw module

Define Nat treeMultiplicity recursively on native FiniteRootedTree:
    d(leaf)=1
    d(base ◂ branch)=d(base)d(branch) choose(treeGrade base + treeGrade branch+1, treeGrade base).
Prove forestFactorial(t)*d(t)=factorial(treeGrade t) by FRT induction. Use native forestFactorial formula, treeGrade additive laws, Nat.add_choose_mul_factorial_mul_factorial, Nat.factorial_succ; no Nat division. Then t.factorial*d(t)=Nat.factorial(order t). Prove d(extension)=d(t), d(rootedSum)=d(t)d(u) choose(sum grades,grade t) from binomial associativity (or derive using the natural factorial product equality and positive cancellation in Nat only). All coefficients remain Nat cast into R.

Define chain column e_i=(mat A)^i 1 and rawDefect t=Φ t−d(t) • e_grade. Raw span at grade q is Submodule.span of these. Extension transports directly; multiplication by actual tree via difference of two raw defects whose chain terms cancel by d(rootedSum). Derive rbDefect and chainProductDefect identity D_ij=R_A(e_{i−1},e_{j−1})+A(D_{i−1,j}+D_{i,j−1}) with Nat.choose Pascal and map_add. Prove raw span exactly generated by paid literal stump images of these RB seeds using strong induction on i+j, then tree recursion. This is more ring-native than normalized defect transport, because no unit needed even for A. Full written free operated-algebra quotient is a separate conceptual theorem; avoid implementing Finsupp quotient initially. The stage lemma is the directly reusable result.

Order criterion: chain factorial identities + row annihilation of raw span through grade p−1 imply original HasOrder by treeMultiplicity factorial equality. Conversely HasOrder and chain conditions pay all involved tree values; multiply/cancel units or use denominator-cleared difference to show every raw defect killed. If paid units, raw span equals existing zeroSpace by forestFactorial·rawDefect = normTree(t)−normTree(same-grade chain), forest unit. Adjacent chain-product seeds suffice under units via z_n=c^n−n!e_n recurrence and unit cancellation described in written proof.

### 4.2. Exact normalized defect recurrence, reusing native sufficiency

Define primitive-generated prefix by recursive lists or a proof-carrying family of submodules G_n:
- G_0=G_1=⊥.
- G_n is supremum of previous space, map mat, map diag(nodes A), singleton primitive monomialStageDefect A (n−1), and product-space spans for i+j=n,i,j≥2. The latter is Submodule.span {v*w | v∈G_i,w∈G_j}; use ProductsIn.span and bilinearity.
A Nat strong recursion or List prefix implementation works because each product index<n. Prefer separate structure specifying the recurrence if elaboration burden is high; first prove any such family has exactness, then construct recursively. It is monotone, closed under the A/C/primitive/product budget laws. Instantiate existing DefectFiltration A (0:ι→R) (n+1) with these spaces; silence is trivial at zero output. Its normTree_sub_pow_mem gives every normalized shape defect in G_n, hence zeroSpace≤G. For reverse, induct the recursion using zeroSpace_mono, mat_zeroSpace_of_unit, diag_zeroSpace, monomialStageDefect_mem, zeroSpace_mul. Need units only through n (quadrature or HasOrder supplies them). This yields exact equality over paid rings.

For order checker sufficiency, when row b kills G_{p−1}, monotonicity gives silence at each grade. Build DefectFiltration A b p and apply scaled_tree_moments with z=1 and pure quadrature. Necessity from HasOrder, exact recurrence and probe_zeroSpace. This avoids re-proving the already native tree induction. Retain no positivity or field assumption for theorem.

The external exact stage-only queue stores grade-labeled independent defect basis vectors; candidate generators are q_n, A/C images, pair products. To certify in Lean, supply a basis/mark list and exact coefficient combination for every required candidate at its grade; verify primitive inclusion, A/C/product closure, and b annihilation as a DefectFiltration. Existing DefectPrefix and DefectBudget may serve directly. The field-operation bound belongs to mathematical/algorithmic argument; no need formalize Gaussian elimination to trust a finite certificate. A failing output on a defect combination implies some tree failure at or before its grade, not automatically a literal tree witness.

## 5. Practical explicit-step consequence and compact certificates

Chronological canonical reduction preserves the actual exact ERK one-step map for arbitrary autonomous f, not merely its formal B-series: solve stage equations sequentially on the aggregate, then lift block-constant stage values by the label map; aggregate row-sum identity makes them solve the original stage equations; strict lower triangularity gives unique sequential values by induction. Deleting invisible blocks cannot affect retained equations or output. Nonautonomous with clocks c=A1 works too because clocks are equal on profile blocks. For implicit tableaux this gives a lifted solution and the usual locally unique branch where justified, not arbitrary global branch identity. Minimality is among ordinary tableaux realizing the same full elementary-weight series; no black-box algorithm-optimality or finite-precision-equivalence claim.

For exact pair equivalence use existing FiniteRootedSeriesCertificate. ClosedBelow supplies a sound validator for external grade-first marks. A useful next implementation, if needed, is a compressed tree circuit: append leaf/extension/rooted-sum gates referencing earlier Fin indices; cache each gate's grade and actual stage column; prove by induction that both equal the decoded literal tree's grade and Φ. Store exact span certificates for all candidate relations and test them via cached vectors (avoid exponential literal tree expansion). The stage-only primitive checker can use the analogous linear-combination circuit. No new tree enumeration semantics or user-facing generated code needed.

## 6. Compilation/audit order when a lease becomes available

1. Tiny CanonicalStageMinimum cardinality adapter and reindex; audit named theorem and axiom list.
2. Chronological earliestPartition + triangle/diagonal preservation; reuse existing CausalStageMerge.
3. Ring literal stump action and paid normalized chain moment/shift; exact defect-annihilation.
4. Unit chain Hankel minor via Mathlib Vandermonde; split complement and rectangular rank.
5. Exact generated normalized flag recurrence and order iff (existing native sufficiency).
6. Raw treeMultiplicity and RB defect generation/order iff; optional abstract quotient later.
7. Literal Hankel full minor basis extraction and compressed external certificate adapter, if needed.
Each stage is separately valuable and testable; do not import the entire thousands-module tree or launch parallel Lean jobs. Use new module-style files, verified reviewed imports, independent no-output typed audit with #print axioms. No draft should be described as native until compiled and replayed under the supported Lean versions.
