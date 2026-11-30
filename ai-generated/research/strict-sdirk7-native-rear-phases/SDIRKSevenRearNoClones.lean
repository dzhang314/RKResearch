module
public import SDIRKSevenRearChronologyPaid
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! # No true local reflected suffix clones

The proof uses the actual saturated grade flag on the existing tableau,
not ordinary order for a reflected or shortened tableau. -/

namespace RKResearch.Certified.Graded.SDIRKSeven.Border

open RKResearch Module Reverse
open SDIRKSix (coord mat_coord diag_coord row_coord probe_coord)
open scoped Matrix BigOperators

noncomputable section

variable {K : Type*} [Field K]
variable {A : Matrix (Fin 8) (Fin 8) K} {b : Fin 8 → K} {γ : K}

/-- Saturated silent columns cannot support an invisible Volterra
eigenvector. This follows by descending the actual 5/3/1 grade flag. -/
theorem actual_invisible_eigen_zero (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hn : ∀ i,A i i≠0) {f : Fin 8 → K} {e : K}
    (he : volterra A f=e • f) (quiet : ∀ k,probe A b k f=0) : f=0 := by
  let R := volterra A
  have inj : Function.Injective R := volterra_injective ha hn
  have rr (j : ℕ) :
      finrank K ((treeSpace A j).map R)=finrank K (treeSpace A j) := by
    have h := finrank_map_add_inf_ker (treeSpace A j) R
    rw [LinearMap.ker_eq_bot.mpr inj,inf_bot_eq,finrank_bot,add_zero] at h
    exact h
  have descend (j q : ℕ) (hq : q≤j+2) (pay : j+q+3≤7)
      (rk : finrank K (treeSpace A (j+2))=q+1+finrank K (treeSpace A j))
      (hf : f∈treeSpace A (j+2)) : f∈treeSpace A j := by
    let W := SDIRKSix.silent A b (j+2) q
    have inc : (treeSpace A j).map R≤W := by
      rintro _ ⟨p,hp,rfl⟩
      apply SDIRKSix.silent_mem.mpr
      exact ⟨zeroSpace_le_treeSpace A _ (volterra_treeSpace ho j (by omega) hp),
        fun k => SDIRKSix.probe_commutator ho (by omega) hp⟩
    have top : (treeSpace A j).map R=W := Submodule.eq_of_le_of_finrank_le inc (by
      rw [rr]
      have h := SDIRKSix.silent_rank ho hq (by omega : j+2+q+1≤7)
      change q+1+finrank K W≤finrank K (treeSpace A (j+2)) at h
      omega)
    have u : f∈W := SDIRKSix.silent_mem.mpr ⟨hf,fun k => quiet k.val⟩
    rw [←top] at u
    obtain ⟨x,hx,hx'⟩ := u
    have eq : f=e • x := inj (by rw [he,map_smul,hx'])
    rw [eq]
    exact (treeSpace A j).smul_mem _ hx
  have r₁ := congrArg (fun xs : List ℕ => xs[1]!) (grade_ranks ho ha hn)
  have r₃ := congrArg (fun xs : List ℕ => xs[3]!) (grade_ranks ho ha hn)
  have r₅ := congrArg (fun xs : List ℕ => xs[5]!) (grade_ranks ho ha hn)
  change finrank K (treeSpace A 1)=2 at r₁
  change finrank K (treeSpace A 3)=6 at r₃
  change finrank K (treeSpace A 5)=8 at r₅
  have f5 : f∈treeSpace A 5 := by rw [grade_five_top ho ha hn]; trivial
  have f3 := descend 3 1 (by decide) (by decide) (by rw [r₅,r₃]) f5
  have f1 := descend 1 3 (by decide) (by decide) (by rw [r₃,r₁]) f3
  have h : f∈SDIRKSix.silent A b 1 1 := SDIRKSix.silent_mem.mpr ⟨f1,fun k => quiet k.val⟩
  have r := SDIRKSix.silent_rank ho (by decide : 1≤1) (by decide : 1+1+1≤7)
  have z : SDIRKSix.silent A b 1 1=⊥ := Submodule.finrank_eq_zero.mp (by omega)
  rwa [z,Submodule.mem_bot] at h

/-- If two zero-sum columns at one clock form a joint A-eigencontrast,
the actual width-eight dual visibility forces the contrast to vanish. -/
theorem no_clock_eigencontrast (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hn : ∀ i,A i i≠0) {i j : Fin 8} (ij : i≠j) (bj : b j≠0)
    (hc : nodes A i=nodes A j)
    (hA : mat A (b j • coord i-b i • coord j)=γ • (b j • coord i-b i • coord j)) :
    False := by
  let f : Fin 8 → K := b j • coord i-b i • coord j
  have hC : diag (nodes A) f=nodes A i • f := by
    change diag (nodes A) (b j • coord i-b i • coord j)=nodes A i • (b j • coord i-b i • coord j)
    rw [map_sub,map_smul,map_smul,diag_coord,diag_coord,←hc]
    ext k
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hR : volterra A f=-(γ^2) • f := by
    change diag _ (mat A f)-mat A (diag _ f)-mat A (mat A f)=_
    change mat A f=γ • f at hA
    rw [hA,hC,map_smul,map_smul,map_smul,hA,hC]
    ext k
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hP (k : ℕ) : probe A b k f=0 := by
    change probe A b k (b j • coord i-b i • coord j)=0
    rw [map_sub,map_smul,map_smul,probe_coord,probe_coord,hc]
    change b j*(b i*nodes A j^k)-b i*(b j*nodes A j^k)=0
    ring
  have eq := congrFun (actual_invisible_eigen_zero ho ha hn hR hP) i
  exact bj (by simpa [f,coord,ij,Ne.symm ij] using eq)

lemma mat_coord_third_last (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ) :
    mat A (coord 5)=γ • coord 5 + A 6 5 • coord 6 + A 7 5 • coord 7 := by
  ext k
  rw [mat_coord]
  by_cases h5 : k=5
  · subst k
    simp [coord,hd]
  by_cases h6 : k=6
  · subst k
    simp [coord]
  by_cases h7 : k=7
  · subst k
    simp [coord]
  · have hk : k<5 := by
      change k.val<5
      have e5 : k.val≠5 := fun e => h5 (Fin.ext e)
      have e6 : k.val≠6 := fun e => h6 (Fin.ext e)
      have e7 : k.val≠7 := fun e => h7 (Fin.ext e)
      omega
    simp [@ha k 5 hk,coord,h5,h6,h7]

lemma adjoint_at_third_last (ha : A.IsLowerTriangular) (hd : ∀ i,A i i=γ)
    (p : Fin 8 → K) :
    mat A.transpose p 5=γ*p 5+A 6 5*p 6+A 7 5*p 7 := by
  rw [transpose_at_coord,mat_coord_third_last ha hd,map_add,map_add,map_smul,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,row_coord,row_coord,row_coord]

/-- A zero-near-tap rear third row cannot clone the true reflected origin. -/
theorem no_rear_origin_clone (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hc : nodes A 5=nodes A 7) (a65 : A 6 5=0) (a75 : A 7 5=0) :
    False := by
  have b7 := (terminal_chronology ho ha hd hγ).1
  apply no_clock_eigencontrast (γ:=γ) ho ha (fun i => hd i ▸ hγ) (by decide : (5:Fin 8)≠7) b7 hc
  rw [map_sub,map_smul,map_smul,mat_coord_third_last ha hd,mat_coord_last ha hd,a65,a75]
  simp only [zero_smul,add_zero]
  ext k
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- A zero-near-tap rear third row cannot clone the true reflected second. -/
theorem no_rear_penultimate_clone (ho : HasOrder 7 A b) (ha : A.IsLowerTriangular)
    (hd : ∀ i,A i i=γ) (hγ : γ≠0)
    (hc : nodes A 5=nodes A 6) (a65 : A 6 5=0) (same : b 6*A 7 5=b 5*A 7 6) :
    False := by
  have b6 := (terminal_chronology ho ha hd hγ).2.1
  apply no_clock_eigencontrast (γ:=γ) ho ha (fun i => hd i ▸ hγ) (by decide : (5:Fin 8)≠6) b6 hc
  rw [map_sub,map_smul,map_smul,mat_coord_third_last ha hd,mat_coord_penultimate ha hd,
    a65,zero_smul,add_zero]
  ext k
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination (coord (7:Fin 8) k)*same

#print axioms actual_invisible_eigen_zero
#print axioms no_rear_origin_clone
#print axioms no_rear_penultimate_clone

end
end RKResearch.Certified.Graded.SDIRKSeven.Border
end
