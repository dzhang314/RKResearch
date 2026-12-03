module

public import RKCert.ReviewedNative.NonsingularEightQuarticDefectRank
public import RKCert.ReviewedNative.SDIRK8CubicShiftedCoordinates

@[expose] public section
/-! Original (not transposed) price-four commutator and its homogeneous
strict-edge form. No support, rank or height assumption is used here. -/
namespace RKResearch.Certified.Graded.FrontRead
open ShiftedWords CubicReads FiniteRootedTree
open scoped Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

abbrev hop (A : Matrix I I K) (g : K) := mat (edgeMatrix A g)
abbrev mark (A : Matrix I I K) (g : K) := diag (shift A g)

theorem mat_split (A : Matrix I I K) (g : K) (x : I→K) :
    mat A x=hop A g x+g • x := by rw [hop,edge_apply,sub_add_cancel]

omit [DecidableEq I] in
theorem diag_split (A : Matrix I I K) (g : K) (x : I→K) :
    diag (nodes A) x=mark A g x+g • x := by
  ext i
  change nodes A i*x i=(nodes A i-g*1)*x i+g*x i
  ring

theorem hop_tree {A : Matrix I I K} (g : K) {j : ℕ} {x : I→K} (hx : x∈treeSpace A j) :
    hop A g x∈treeSpace A (j+1) := by
  rw [hop,edge_apply]
  exact (treeSpace A (j+1)).sub_mem (mat_treeSpace A j hx)
    ((treeSpace A (j+1)).smul_mem _ (treeSpace_mono A (Nat.le_succ _) hx))

omit [DecidableEq I] in
theorem mark_tree {A : Matrix I I K} (g : K) {j : ℕ} {x : I→K} (hx : x∈treeSpace A j) :
    mark A g x∈treeSpace A (j+1) := by
  have eq : mark A g x=diag (nodes A) x-g • x:=eq_sub_of_add_eq (diag_split A g x).symm
  rw [eq]
  exact (treeSpace A (j+1)).sub_mem (diag_treeSpace A j hx)
    ((treeSpace A (j+1)).smul_mem _ (treeSpace_mono A (Nat.le_succ _) hx))

theorem first_hop (A : Matrix I I K) (g : K) : hop A g (1:I→K)=shift A g := by
  simp only [hop,mat_apply,shift,edgeMatrix,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,nodes]

theorem shifted_volterra (A : Matrix I I K) (g : K) (x : I→K) :
    volterra A x=mark A g (hop A g x)-hop A g (mark A g x)-
      hop A g (hop A g x)-(2*g) • hop A g x-g^2 • x := by
  simp only [volterra,LinearMap.sub_apply,LinearMap.comp_apply,diag_split A g,mat_split A g,
    map_add,map_smul]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

def fourth (A : Matrix I I K) (g : K) :=
  let M:=hop A g
  let H:=mark A g
  let x:=shift A g
  (2:K) • M (H (M x))-M (M (H x))-H (M (M x))

theorem fourth_commutator (A : Matrix I I K) (g : K) :
    fourth A g=mat A (volterra A (shift A g))-volterra A (mat A (shift A g)) := by
  let x:=shift A g
  rw [mat_split A g x,map_add,map_smul,mat_split A g (volterra A x)]
  simp only [shifted_volterra A g,map_sub,map_smul,fourth]
  ext i
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  dsimp only [x]
  ring

theorem fourth_paid {A : Matrix I I K} {b : I→K} (o : HasOrder 8 A b) (g : K) :
    fourth A g∈zeroSpace A 4 := by
  have one : (1:I→K)∈treeSpace A 0:=Φ_mem_treeSpace A .leaf (by decide)
  have first : shift A g∈treeSpace A 1:=(first_hop A g) ▸ hop_tree g one
  rw [fourth_commutator]
  exact (zeroSpace A 4).sub_mem (mat_zeroSpace o 3 (by decide) (volterra_treeSpace o 1 (by decide) first))
    (volterra_treeSpace o 2 (by decide) (mat_treeSpace A 1 first))

end RKResearch.Certified.Graded.FrontRead
