module

public import RKCert.ReviewedNative.NonsingularDIRKStageFloor
public import RKCert.ReviewedNative.GradedShiftedWordPrograms

@[expose] public section
/-! Full rank of the true rooted columns excludes any pair of coordinates
which start equal and remain equal under the original matrix. -/
namespace RKResearch.Certified.Graded
open FiniteRootedTree Module ShiftedWords
open scoped Matrix
variable {K I : Type*} [Field K] [Fintype I]

def sameCoordinates (i j : I) : Submodule K (I→K) where
  carrier := {v|v i=v j}
  zero_mem' := rfl
  add_mem' := fun {a b} ha hb=>show a i+b i=a j+b j from congrArg₂ (·+·) ha hb
  smul_mem' := fun t a h=>show t*a i=t*a j from congrArg (t*·) h

theorem invariant_equal_coordinates {A : Matrix I I K} {i j : I}
    (stable : ∀ v : I→K,v i=v j → mat A v i=mat A v j) (k : ℕ) :
    treeSpace A k≤sameCoordinates i j := by
  have every (t : FiniteRootedTree) : Φ t A i=Φ t A j := by
    induction t with
    | leaf => rfl
    | butcherProduct a u ha hu =>
      change Φ a A i*mat A (Φ u A) i=Φ a A j*mat A (Φ u A) j
      rw [ha,stable _ hu]
  apply Submodule.span_le.mpr
  rintro v ⟨t,_,rfl⟩
  exact every t

theorem distinct_under_full_grade {A : Matrix I I K} {k : ℕ} (full : treeSpace A k=⊤)
    {i j : I} (dif : i≠j) : ¬∀ v : I→K,v i=v j → mat A v i=mat A v j := by
  classical
  intro stable
  have mem : Pi.single i (1:K)∈treeSpace A k:=by rw [full]; exact Submodule.mem_top
  have impossible := invariant_equal_coordinates stable k mem
  change (Pi.single i (1:K) : I→K) i=(Pi.single i (1:K) : I→K) j at impossible
  simp [Ne.symm dif] at impossible

theorem tree_seven_full_of_ten {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (h : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular) (live : ∀ i,A i i≠0) :
    treeSpace A 7=⊤ := by
  have rank : 10≤finrank K (treeSpace A 7):=parityCensus_le_finrank h low live 7 (by decide)
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fin_fun]
  exact le_antisymm (by simpa only [Module.finrank_fin_fun] using Submodule.finrank_le (treeSpace A 7))
    (width.trans rank)

/-- No two distinct physical rows have the same entire strict action,
without any assumption on the number of incoming or outgoing edges. -/
theorem strict_rows_distinct {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}
    (h : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) {i j : Fin s} (dif : i≠j) :
    edgeMatrix A g i≠edgeMatrix A g j := by
  intro eq
  apply distinct_under_full_grade (tree_seven_full_of_ten h width low (fun k=>by simpa only [hd] using nz)) dif
  intro v same
  have e : ((edgeMatrix A g) *ᵥ v) i=((edgeMatrix A g) *ᵥ v) j :=
    congrArg (fun w : Fin s→K=>w ⬝ᵥ v) eq
  simp only [edgeMatrix,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,same] at e
  exact sub_left_injective e

end RKResearch.Certified.Graded
