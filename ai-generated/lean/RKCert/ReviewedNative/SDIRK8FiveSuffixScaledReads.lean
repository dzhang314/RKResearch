module

public import RKCert.ReviewedNative.SDIRK8DualFiveSquare
public import RKCert.ReviewedNative.FiveSiteCommonMoments

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open GradedPathHeight GradedPathHeight.Words ShiftedWords CubicReads FiveSiteCardinal
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K}
variable {b : Fin s→K} {g : K} {D : Profile (edgeMatrix A g) b 7}

def suffixTriple (A : Matrix (Fin s) (Fin s) K) (g : K) := fw (edgeMatrix A g) 3 (1:Fin s→K)
def suffixMass (A : Matrix (Fin s) (Fin s) K) (g : K) (w : Fin s→K) (tail : Fin 5→Fin s) :=
  fun j=>40320*(w (tail j)*suffixTriple A g (tail j))

omit [CharZero K] in
theorem read_original_suffix (o : HasOrder 8 A b) (w : s≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (tail : Fin 5→Fin s) (sing : ∀ j,D.Alone (7-j.val) (tail j))
    (r x : Fin s→K) :
    ∑ i,suffixMass A g r tail i*x (tail i)=40320*((fun i=>r i*x i) ⬝ᵥ suffixTriple A g) := by
  have all:=cover_full o w low nz hd D
  have col : D.Col 3 (suffixTriple A g):=D.col_power (D.all_col 1) 3
  rw [D.five_suffix_sum tail sing all col,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (40320*(r (tail i)*suffixTriple A g (tail i)))*x (tail i)=_
  ring

theorem true_suffix_vector_moments (o : HasOrder 8 A b) (w : s≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (tail : Fin 5→Fin s) (sing : ∀ j,D.Alone (7-j.val) (tail j)) :
    let y:=fun j=>1-nodes A (tail j)
    (∀ k,k≤4→moment (suffixMass A g b tail) y k=FivePrefix.M g k) ∧
    (∀ k,k≤2→moment (suffixMass A g (signedSecond A b) tail) y k=0) := by
  let y:=fun j=>1-nodes A (tail j)
  refine ⟨fun k hk=>?_,fun k hk=>?_⟩
  · exact (read_original_suffix o w low nz hd tail sing b (fun i=>(1-nodes A i)^k)).trans
      (actual_suffix_moments o g hk)
  · have paid : signedSecond A b∈silentRows A 5:=by rw [←second_combo];exact (term_membership o).2.1
    have hv:=reflected_power_mem A (three_hops_mem A g) k
    have val:=mem_silent.mp paid _ (treeSpace_mono A (by omega : 3+k≤5) hv)
    have eq:=read_original_suffix o w low nz hd tail sing (signedSecond A b) (fun i=>(1-nodes A i)^k)
    change moment _ _ _=0
    refine eq.trans ?_
    apply mul_eq_zero_of_right
    simpa only [suffixTriple,row_apply,dotProduct,mul_assoc] using val

omit [CharZero K] in
theorem true_suffix_signed_heads (o : HasOrder 8 A b) (w : s≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (tail : Fin 5→Fin s) (sing : ∀ j,D.Alone (7-j.val) (tail j)) :
    signedSecond A b (tail 0)=g^2*b (tail 0) ∧
    signedSecond A b (tail 1)=firstQuadratic g (1-nodes A (tail 1))*b (tail 1) := by
  have all:=cover_full o w low nz hd D
  have sink:=top_sink D all (sing 0).2.1
  have neighbor:=before_top_only o w low nz hd D all (sing 0) (sing 1).2.1
  refine ⟨second_at_sink sink g (hd _) (sink_data o w low g nz hd sink).2,?_⟩
  rw [second_at_neighbor o w low g nz hd sink neighbor]
  dsimp only [headBeta,firstQuadratic]
  ring

end RKResearch.Certified.Graded.RearRead
