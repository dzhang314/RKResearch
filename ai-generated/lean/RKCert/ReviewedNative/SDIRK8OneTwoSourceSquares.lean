module

public import RKCert.ReviewedNative.SDIRK8OneTwoSourceOnly
public import RKCert.ReviewedNative.SDIRK8SourceSquareMoments

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open ShiftedWords CubicReads RearRead FrontRead GradedPathHeight GradedPathHeight.Profile
open scoped BigOperators Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

theorem first_two_square_moments (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    {z u v k l : Fin (s+1)} (src : (forwardProfile short).Alone 0 z)
    (one : (forwardProfile short).PairAt 1 u v) (dOne : nodes A u≠nodes A v)
    (two : (forwardProfile short).PairAt 2 k l) (dTwo : nodes A k≠nodes A l)
    (tail : Fin 5→Fin (s+1)) (sing : ∀ j,(forwardProfile short).Alone (7-j.val) (tail j)) :
    (∑ i,b i*(sourceSignal A g i)^2)=0 ∧
      (∑ i,b i*(sourceSignal A g i)^2*shift A g i)=0 ∧
      (∑ i,b i*(sourceSignal A g i)^2*nodes A i)=0 := by
  let e : Fin (s+1)→K:=Pi.single z (1:K)
  obtain ⟨source,pure,bz,_⟩:=first_two_source_only o w low nz hd short src one dOne two dTwo tail sing
  have h0:=(true_twin_opening short src one dOne two.left.1 two.left.2).1
  have van {f : Fin (s+1)→K} (fz : f z=0) (i : Fin (s+1)) : f i*e i=0:=by
    by_cases eq : i=z
    · subst i;rw [fz,zero_mul]
    · dsimp only [e];rw [Pi.single_eq_of_ne eq,mul_zero]
  have test:=source_square_moments o w low nz hd source pure (van h0) (van bz)
  have unit : (1:Fin (s+1)→K)∈treeSpace A 0:=Φ_mem_treeSpace A .leaf (by decide)
  refine ⟨?_,test _ ((first_hop A g) ▸ hop_tree g unit),?_⟩
  simpa only [Pi.one_apply,mul_one] using test 1 (treeSpace_mono A (by decide : 0≤1) unit)
  have mem:=diag_treeSpace A 0 unit
  change (fun i=>nodes A i*(1:Fin (s+1)→K) i)∈treeSpace A 1 at mem
  apply test
  simpa only [Pi.one_apply,mul_one] using mem

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
