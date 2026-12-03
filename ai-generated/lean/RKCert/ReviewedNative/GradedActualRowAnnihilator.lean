module

public import RKCert.ReviewedNative.NonsingularDIRKStageFloor
public import RKCert.ReviewedNative.GradedShiftedWordMoments
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! Signed rows live behind the original dot pairing. A zero-profile
row law is tested against all affordable actual rooted-tree columns,
not just against scalar powers of the clock. -/
namespace RKResearch.Certified.Graded.RearRead
open Module FiniteRootedTree ShiftedWords
open scoped Matrix

variable {I K : Type*} [Fintype I] [Field K]

def silentRows (A : Matrix I I K) (j : ℕ) : Submodule K (I→K) :=
  (treeSpace A j).dualAnnihilator.comap (dotProductBilin K K)

theorem mem_silent {A : Matrix I I K} {j : ℕ} {v : I→K} :
    v∈silentRows A j ↔ ∀ x∈treeSpace A j,row v x=0 :=
  Submodule.mem_dualAnnihilator _

theorem mem_silent_of_rooted {A : Matrix I I K} {b v : I→K} {p j : ℕ} (o : HasOrder p A b)
    (paid : j+1≤p) (zero : ∀ t : FiniteRootedTree,(t.order:ℕ)≤j+1 → row v (normTree A t)=0) :
    v∈silentRows A j := by
  apply mem_silent.mpr
  change treeSpace A j≤(row v).ker
  apply Submodule.span_le.mpr
  rintro _ ⟨t,ht,rfl⟩
  have z:=zero t ht
  unfold normTree at z
  rw [map_smul,smul_eq_mul] at z
  exact (mul_eq_zero.mp z).resolve_left (forestFactorial_isUnit o t (ht.trans paid)).ne_zero

theorem rank_silent_le (A : Matrix I I K) (j : ℕ) :
    finrank K (silentRows A j) + finrank K (treeSpace A j)≤Fintype.card I := by
  let U:=silentRows A j
  let E:=treeSpace A j
  let f : U→ₗ[K] E.dualAnnihilator :=
    { toFun := fun v=>⟨row v.val,v.property⟩
      map_add' := fun _ _=>Subtype.ext (map_add (dotProductBilin K K) _ _)
      map_smul' := fun t v=>Subtype.ext (map_smul (dotProductBilin K K) t v.val) }
  have inj : Function.Injective f := by
    classical
    intro u v eq
    apply Subtype.ext
    funext i
    have e : row u.val (Pi.single i (1:K))=row v.val (Pi.single i (1:K)) :=
      LinearMap.congr_fun (congrArg Subtype.val eq) _
    simpa only [row_apply,dotProduct_single_one] using e
  have small:=LinearMap.finrank_le_finrank_of_injective inj
  have ranks:=Subspace.finrank_add_finrank_dualAnnihilator_eq E
  rw [Module.finrank_fintype_fun_eq_card] at ranks
  change finrank K U + finrank K E ≤ _
  omega

theorem rank_eight_silent {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular) (nz : ∀ i,A i i≠0) :
    finrank K (silentRows A 6)=0 ∧ finrank K (silentRows A 5)≤1 ∧
    finrank K (silentRows A 4)≤2 ∧ finrank K (silentRows A 3)≤4 := by
  have cap (j : ℕ) (hj : j≤7) : finrank K (silentRows A j)+parityCensus 8 j ≤ 10 := by
    have a:=rank_silent_le A j
    rw [Fintype.card_fin] at a
    have e:=parityCensus_le_finrank o low nz j (by omega)
    omega
  have a := cap 6 (by decide)
  have b5:= cap 5 (by decide)
  have c:=cap 4 (by decide)
  have d:=cap 3 (by decide)
  change finrank K (silentRows A 6)+10≤10 at a
  change finrank K (silentRows A 5)+9≤10 at b5
  change finrank K (silentRows A 4)+8≤10 at c
  change finrank K (silentRows A 3)+6≤10 at d
  omega

end RKResearch.Certified.Graded.RearRead
