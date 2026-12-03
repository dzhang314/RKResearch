module

public import RKCert.ReviewedNative.NonsingularDefectDescent
public import RKCert.ReviewedNative.SDIRKSixFlags

import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! Visibility and a single output terminal in the original
chronological dependency graph. The sink incidence argument never
divides by an unproved original weight. -/
namespace RKResearch.Certified.Graded.RearRead
open Module SDIRKSix
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

theorem six_top_and_tight (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (non : ∀ i,A i i≠0) : treeSpace A 6=⊤ ∧ finrank K (treeSpace A 6)=parityCensus 8 6 := by
  have lower : 10≤finrank K (treeSpace A 6):=parityCensus_le_finrank o low non 6 (by decide)
  have upper : finrank K (treeSpace A 6)≤s:=by simpa only [Module.finrank_fin_fun] using Submodule.finrank_le (treeSpace A 6)
  refine ⟨Submodule.eq_top_of_finrank_eq ?_,?_⟩
  · rw [Module.finrank_fin_fun]
    omega
  · change _=10
    omega

theorem true_D1 (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (non : ∀ i,A i i≠0) : adjResidual A b=0 := by
  apply LinearMap.ext
  intro v
  apply adjResidual_space o 6 (by decide)
  rw [(six_top_and_tight o width low non).1]
  trivial

theorem every_eigenvector_visible (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (non : ∀ i,A i i≠0) {v : Fin s→K} {r : K} (he : volterra A v=r • v)
    (hp : ∀ k,probe A b k v=0) : v=0 := by
  obtain ⟨top,tight⟩:=six_top_and_tight o width low non
  exact volterra_invisible_of_tight_parity o low non (by decide) he hp 6 (by decide) tight (by rw [top]; trivial)

def Sink (A : Matrix (Fin s) (Fin s) K) (j : Fin s) := ∀ i,i≠j → A i j=0
abbrev axis (j : Fin s) : Fin s→K := Pi.single j 1

theorem sink_axis {j : Fin s} (sink : Sink A j) (g : K) (hd : A j j=g) :
    mat A (axis j)=g • axis j := by
  funext i
  change (A *ᵥ Pi.single j 1) i=g*((Pi.single j (1:K) : Fin s→K) i)
  rw [Matrix.mulVec_single_one]
  by_cases eq : i=j
  · subst i
    simp [hd]
  · simp [sink i eq,eq]

theorem diag_axis (c : Fin s→K) (j : Fin s) : diag c (axis j)=c j • axis j := by
  ext i
  by_cases eq : i=j
  · subst i; rfl
  · simp [axis,eq]

theorem sink_eigen {j : Fin s} (sink : Sink A j) (g : K) (hd : A j j=g) :
    volterra A (axis j)=-(g^2) • axis j := by
  change diag _ (mat A (axis j))-mat A (diag _ (axis j))-mat A (mat A (axis j))=_
  rw [sink_axis sink g hd,diag_axis]
  simp only [map_smul,diag_axis,sink_axis sink g hd,smul_smul]
  ext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem axis_probe (k : ℕ) (j : Fin s) : probe A b k (axis j)=b j*nodes A j^k :=
  by
    change (fun i=>b i*nodes A i^k) ⬝ᵥ (Pi.single j 1 : Fin s→K)=_
    rw [dotProduct_single_one]

theorem sink_data (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular) (g : K)
    (nz : g≠0) (hd : ∀ i,A i i=g) {j : Fin s} (sink : Sink A j) :
    b j≠0 ∧ nodes A j=1-g := by
  have non (i) : A i i≠0:= (hd i).trans_ne nz
  have bj : b j≠0:=by
    intro zero
    have bad:=every_eigenvector_visible o width low non (sink_eigen sink g (hd _))
      (fun k=>by rw [axis_probe,zero,zero_mul])
    have e:=congrFun bad j
    exact one_ne_zero (by simpa only [axis,Pi.single_eq_same,Pi.zero_apply] using e)
  have z:=LinearMap.congr_fun (true_D1 o width low non) (axis j)
  change row b (mat A (axis j))+row b (diag _ (axis j))-row b (axis j)=0 at z
  have read : row b (axis j)=b j:=by
    change b ⬝ᵥ (Pi.single j 1 : Fin s→K)=_
    rw [dotProduct_single_one]
  rw [sink_axis sink g (hd _),diag_axis,map_smul,map_smul,read] at z
  change g*b j+nodes A j*b j-b j=0 at z
  exact ⟨bj,sub_eq_zero.mp ((mul_eq_zero.mp (show (nodes A j-(1-g))*b j=0 by linear_combination z)).resolve_right bj)⟩

theorem sinks_unique (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular) (g : K)
    (nz : g≠0) (hd : ∀ i,A i i=g) {i j : Fin s} (si : Sink A i) (sj : Sink A j) : i=j := by
  by_contra dif
  have hi:=sink_data o width low g nz hd si
  have hj:=sink_data o width low g nz hd sj
  let v : Fin s→K:=b j • axis i-b i • axis j
  have he : volterra A v=-(g^2) • v:=by
    dsimp [v]
    rw [map_sub,map_smul,map_smul,sink_eigen si g (hd _),sink_eigen sj g (hd _),smul_sub]
    ext k
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hp (k) : probe A b k v=0:=by
    dsimp [v]
    rw [map_sub,map_smul,map_smul,axis_probe,axis_probe,hi.2,hj.2]
    change _*(_*_)-_*(_*_)= (0:K)
    ring
  have v0:=every_eigenvector_visible o width low (fun k=>(hd k).trans_ne nz) he hp
  have e:=congrFun v0 i
  exact hj.1 (by simpa [v,axis,dif,Ne.symm dif] using e)

end RKResearch.Certified.Graded.RearRead
