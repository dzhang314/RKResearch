module

public import RKCert.TreeMoments
public import Mathlib.Data.Fin.Rev
public import Mathlib.Tactic.FieldSimp
import RKCert.ReviewedNative.CausalStage

@[expose] public section

/-! # Strict triangularity forces defect growth

A chronological first-coordinate argument applies both to `A` and to `Aᵀ`
in reversed order. No diagonal entry is required to be nonzero. Unlike a
spectral-projection proof, no interpolation polynomial or positive-definite
inner product is used.
-/

namespace RKCert.Paired

variable {K : Type*} [Field K] {s : ℕ}

/-- A linear operator depends only on strictly earlier coordinates, in a
specified order. This formulation also covers backward rows. -/
def Causal (ord : Fin s ≃ Fin s) (N : Vec K s →ₗ[K] Vec K s) : Prop :=
  ∀ (i : Fin s) (v : Vec K s), (∀ j, (ord j).val < (ord i).val → v j = 0) → N v i = 0

theorem causal_mat {A : Fin s → Fin s → K} (ha : StrictLower A) :
    Causal (Equiv.refl _) (mat A) := by
  exact RKResearch.Certified.Graded.causal_mat (A := A) ha

theorem causal_transpose {A : Fin s → Fin s → K} (ha : StrictLower A) :
    Causal Fin.revPerm (mat (fun i j => A j i)) := by
  exact RKResearch.Certified.Graded.causal_transpose (A := A) ha

/-- Once an invariant subspace contains the quadratic primitive defect, it
must also contain `Yv`. The multiplier 2 is kept in the seed and never divided by. -/
theorem mem_of_invariant_seed (ord : Fin s ≃ Fin s) (N : Vec K s →ₗ[K] Vec K s)
    (hc : Causal ord N) (y v : Vec K s) (U : Submodule K (Vec K s))
    (hN : ∀ x ∈ U, N x ∈ U) (hD : ∀ x ∈ U, diag y x ∈ U)
    (hs : (2 : K) • N (diag y v) - diag y (diag y v) ∈ U) : diag y v ∈ U := by
  exact RKResearch.Certified.Graded.mem_of_invariant_seed ord N hc y v U hN hD hs

/-- The first nontrivial level is the span of the seed. Each further level
adds its images under both distinguished operators. -/
noncomputable def orbit (N D : Vec K s →ₗ[K] Vec K s) (q : Vec K s) :
    ℕ → Submodule K (Vec K s)
  | 0 => ⊥
  | k+1 =>
    let U := orbit N D q k
    U ⊔ U.map N ⊔ U.map D ⊔ Submodule.span K {q}

theorem orbit_le_succ (N D : Vec K s →ₗ[K] Vec K s) (q : Vec K s) (n : ℕ) :
    orbit N D q n ≤ orbit N D q (n+1) := le_sup_left.trans (le_sup_left.trans le_sup_left)

theorem orbit_rank (ord : Fin s ≃ Fin s) (N : Vec K s →ₗ[K] Vec K s)
    (hc : Causal ord N) (y v : Vec K s) (n : ℕ)
    (hout : diag y v ∉ orbit N (diag y) ((2:K) • N (diag y v) - diag y (diag y v)) n) :
    n ≤ Module.finrank K (orbit N (diag y) ((2:K) • N (diag y v) - diag y (diag y v)) n) := by
  let D := diag y
  let q := (2 : K) • N (diag y v) - diag y (diag y v)
  have sync (k : ℕ) : orbit N D q k = RKResearch.Certified.Graded.orbit N D q k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      exact congrArg (fun V : Submodule K (Vec K s) =>
        V ⊔ V.map N ⊔ V.map D ⊔ Submodule.span K {q}) ih
  change diag y v ∉ orbit N D q n at hout
  change n ≤ Module.finrank K (orbit N D q n)
  rw [sync] at hout ⊢
  exact RKResearch.Certified.Graded.orbit_rank ord N hc y v n hout

end RKCert.Paired
