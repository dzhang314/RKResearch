module

public import RKCert.ReviewedNative.SDIRKMarkedCohorts
public import RKCert.ReviewedNative.CausalCopyLocal
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Birth clocks and rooted grade under literal SDIRK copying -/

namespace RKResearch.Certified.SDIRKReusableCohorts

open FiniteRootedTree TwoDonorDense TwoOrderMomentTail CausalStageMerge
open scoped Matrix FiniteRootedTree

section Feed

variable {σ ι η K : Type*} [Fintype ι] [Fintype η] [DecidableEq ι] [Field K]
    {A : Matrix ι ι K} {x : σ → K} {grade : ℕ}

/-- A virtual row has exactly the old donor's strict feed; its common
diagonal is attached in its own new column. -/
def copiedStrictFeed (A : Matrix ι ι K) (γ : K) (donor : η → ι) :
    Matrix η ι K :=
  fun i => A (donor i) - Pi.single (donor i) γ

/-- Literal copies satisfy the protected low equations from the
existing donors' earned purity. The donor is not replaced by a
fresh profile assumption. -/
theorem StageCohort.copiedStrictFeed_hits_column [DecidableEq η]
    (C : StageCohort A x grade) (select : η → σ) (γ : K) {q : ℕ}
    (height : q+1 ≤ grade)
    (paid : ∀ m, 0 < m → m ≤ q → (m : K) ≠ 0)
    (t : FiniteRootedTree) (ht : (t.order : ℕ) ≤ q) :
    copiedStrictFeed A γ (C.stage ∘ select) *ᵥ normalized A t +
      (γ • (1 : Matrix η η K)) *ᵥ ((x ∘ select)^((t.order : ℕ)-1)) =
      ((1 / (t.order : K)) : K) • (x ∘ select)^(t.order : ℕ) := by
  classical
  funext i
  let j := C.stage (select i)
  have unit := paid (t.order : ℕ) t.order.pos ht
  have plus : ((leaf ◂ t).order : ℕ) = 1+(t.order : ℕ) := rfl
  have probe := C.pureAt (select i) (leaf ◂ t) (by omega)
  rw [normalized_join, normalized_leaf] at probe
  simp only [Pi.mul_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, one_mul] at probe
  rw [plus, show 1+(t.order : ℕ)-1=(t.order : ℕ) by omega, C.clock_eq] at probe
  have integ : (A *ᵥ normalized A t) j = x (select i)^(t.order : ℕ) / (t.order : K) :=
    (eq_div_iff unit).mpr (by simpa only [j,mul_comm] using probe)
  have normal := C.pureAt (select i) t (by omega)
  rw [C.clock_eq] at normal
  simp only [Pi.add_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul, Pi.pow_apply, Function.comp_apply]
  change (A j - Pi.single j γ) ⬝ᵥ normalized A t + γ*x (select i)^((t.order : ℕ)-1) =
    (1/(t.order : K))*x (select i)^(t.order : ℕ)
  rw [sub_dotProduct, single_dotProduct, show normalized A t j = _ from normal, sub_add_cancel]
  change (A *ᵥ normalized A t) j = _
  rw [integ, div_eq_mul_inv, one_div, mul_comm]

end Feed

section Fold

variable {σ I J K : Type*} [Fintype I] [Fintype J] [DecidableEq J] [Field K]
    {A : Matrix I I K} {x : σ → K} {grade : ℕ} {π : I → J} {keep : J → I}

/-- A causal fold keeps the clocks and the actual rooted grade of
every marked retained row, rather than creating a new scalar bank
with unproved purity. -/
def StageCohort.foldRetained (C : StageCohort A x grade) (hr : Respects A π keep)
    (retained : ∀ i, keep (π (C.stage i)) = C.stage i) :
    StageCohort (foldedMatrix π keep A) x grade := by
  have clk : clocks A = clocks (foldedMatrix π keep A) ∘ π := mulVec_pullback hr 1
  refine ⟨⟨π ∘ C.stage, ?_⟩, ?_, ?_⟩
  · intro i j same
    apply C.stage.injective
    exact (retained i).symm.trans ((congrArg keep same).trans (retained j))
  · intro i
    exact (congrFun clk (C.stage i)).symm.trans (C.clock_eq i)
  · intro i
    exact (pure_folded_iff hr (C.stage i) grade).mp (C.pureAt i)

end Fold

section CopiedHead

variable {σ K : Type*} [Field K] {old copies fresh grade : ℕ} {x : σ → K}

/-- The actual chronological copied-head quotient returns an order
equivalence and the retained cohort with the same label clocks and
rooted grade. Only the actual deleted rows need literal equality. -/
theorem StageCohort.copiedHead_preserves
    (donor : Fin copies → Fin old)
    (D : Matrix (Fin (old+copies+fresh)) (Fin (old+copies+fresh)) K) (γ : K)
    (C : StageCohort (D + Matrix.diagonal (fun _ => γ)) x grade)
    (actual : ∀ (i : Fin copies) j,
      D (copyIndex old fresh i) j = D (keepHead old copies fresh (donorLift fresh (donor i))) j)
    (strict : ∀ i j, i ≤ j → D i j = 0)
    (retained : ∀ i j, C.stage i ≠ copyIndex old fresh j)
    (w : Fin (old+copies+fresh) → K) :
    let A := D + Matrix.diagonal (fun _ => γ)
    let A' := foldedMatrix (redirectHead donor) (keepHead old copies fresh) A
    let w' := foldedWeights (redirectHead donor) w
    A'.IsLowerTriangular ∧ (∀ i, A' i i = γ) ∧
      (∀ p, HasOrder p A w ↔ HasOrder p A' w') ∧
      ∃ C' : StageCohort A' x grade,
        ∀ i, C'.stage i = redirectHead donor (C.stage i) := by
  dsimp only
  have rows := eq_of_actual_copies donor D actual
  have hr := respects_literal D γ (redirectHead donor) (keepHead old copies fresh)
    (redirect_keepHead donor) rows
  have ⟨lower,diag,_⟩ := copiedHead_merge donor D γ rows strict w 0
  have keepEq (i : σ) : keepHead old copies fresh (redirectHead donor (C.stage i)) = C.stage i := by
    obtain ⟨j,hj⟩ := (splitCopyEquiv old copies fresh).surjective (C.stage i)
    cases j with
    | inl j =>
      change keepHead old copies fresh j = C.stage i at hj
      rw [← hj, redirect_keepHead]
    | inr j =>
      exact (retained i j hj.symm).elim
  exact ⟨lower,diag,fun p => hasOrder_iff_folded hr w p,C.foldRetained hr keepEq,fun _ => rfl⟩

end CopiedHead
end RKResearch.Certified.SDIRKReusableCohorts
