module

public import RKCert.ReviewedNative.SDIRK8ActualUniqueSink

import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! Two original stages whose only strict receiver is the same true
sink must have different clocks. The argument uses the original output
weights in the D₁ identity, not a normalized transposed tableau. -/
namespace RKResearch.Certified.Graded.RearRead
open SDIRKSix
open scoped Matrix

variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

def OnlyTo (A : Matrix (Fin s) (Fin s) K) (t j : Fin s) :=
  j≠t ∧ A t j≠0 ∧ ∀ i,i≠j → i≠t → A i j=0

theorem neighbor_axis {t j : Fin s} (one : OnlyTo A t j) (g : K) (hd : A j j=g) :
    mat A (axis j)=g • axis j + A t j • axis t := by
  funext i
  change (A *ᵥ Pi.single j 1) i=g*((Pi.single j (1:K) : Fin s→K) i)+A t j*((Pi.single t (1:K) : Fin s→K) i)
  rw [Matrix.mulVec_single_one]
  by_cases e : i=j
  · subst i
    simp [one.1,hd]
  · by_cases f : i=t
    · subst i
      simp [Ne.symm one.1]
    · simp [one.2.2 i e f,e,f]

theorem read_axis (x : Fin s→K) (i : Fin s) : row x (axis i)=x i := by
  change x ⬝ᵥ (Pi.single i 1 : Fin s→K)=_
  rw [dotProduct_single_one]

theorem out_read {t j : Fin s} (one : OnlyTo A t j) (g : K) (hd : A j j=g)
    (x : Fin s→K) : (x ᵥ* A) j=g*x j+A t j*x t := by
  rw [←read_axis (x ᵥ* A) j]
  change (x ᵥ* A) ⬝ᵥ axis j=_
  rw [←Matrix.dotProduct_mulVec]
  change row x (mat A (axis j))=_
  rw [neighbor_axis one g hd,map_add,map_smul,map_smul,read_axis,read_axis]
  rfl

theorem sink_read {t : Fin s} (term : Sink A t) (g : K) (hd : A t t=g)
    (x : Fin s→K) : (x ᵥ* A) t=g*x t := by
  rw [←read_axis (x ᵥ* A) t]
  change (x ᵥ* A) ⬝ᵥ axis t=_
  rw [←Matrix.dotProduct_mulVec]
  change row x (mat A (axis t))=_
  rw [sink_axis term g hd,map_smul,read_axis]
  rfl

theorem neighbor_balance (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) {t j : Fin s} (one : OnlyTo A t j) :
    A t j*b t=(1-g-nodes A j)*b j := by
  have z:=LinearMap.congr_fun (true_D1 o width low (fun q=>(hd q).trans_ne nz)) (axis j)
  change row b (mat A (axis j))+row b (diag _ (axis j))-row b (axis j)=0 at z
  rw [neighbor_axis one g (hd _),map_add,diag_axis,map_smul,map_smul,map_smul,
    read_axis,read_axis] at z
  change g*b j+A t j*b t+nodes A j*b j-b j=0 at z
  linear_combination z

theorem neighbor_live (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) {t j : Fin s} (term : Sink A t) (one : OnlyTo A t j) :
    1-g-nodes A j≠0 ∧ b j≠0 := by
  have prod:=(neighbor_balance o width low g nz hd one).symm.trans_ne
    (mul_ne_zero one.2.1 (sink_data o width low g nz hd term).1)
  exact ⟨left_ne_zero_of_mul prod, right_ne_zero_of_mul prod⟩

theorem common_eigen_volterra {v : Fin s→K} {g c : K}
    (m : mat A v=g • v) (y : diag (nodes A) v=c • v) : volterra A v=-(g^2) • v := by
  change diag _ (mat A v)-mat A (diag _ v)-mat A (mat A v)=_
  rw [m,y,map_smul,map_smul,map_smul,y,m]
  ext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Evaluation on original clock probes kills an explicit eigenvector
if two distinct sole-neighbors have equal clocks, contradicting
saturation. The other original weights are unrestricted. -/
theorem neighbor_clocks (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) {t i j : Fin s} (term : Sink A t)
    (fi : OnlyTo A t i) (fj : OnlyTo A t j) (ij : i≠j) : nodes A i≠nodes A j := by
  intro clocks
  have hi:=neighbor_balance o width low g nz hd fi
  have hj:=neighbor_balance o width low g nz hd fj
  rw [clocks] at hi
  have balance : b j*A t i=b i*A t j := by
    apply mul_right_cancel₀ (sink_data o width low g nz hd term).1
    linear_combination b j*hi-b i*hj
  let v : Fin s→K:=b j • axis i-b i • axis j
  have m : mat A v=g • v := by
    dsimp only [v]
    rw [map_sub,map_smul,map_smul,neighbor_axis fi g (hd _),neighbor_axis fj g (hd _)]
    ext q
    change b j*(g*(axis i q)+A t i*(axis t q))-b i*(g*(axis j q)+A t j*(axis t q))=
      g*(b j*(axis i q)-b i*(axis j q))
    linear_combination (axis t q)*balance
  have y : diag (nodes A) v=nodes A j • v := by
    dsimp only [v]
    rw [map_sub,map_smul,map_smul,diag_axis,diag_axis,clocks]
    ext q
    change b j*(nodes A j*(axis i q))-b i*(nodes A j*(axis j q))=_
    change _=nodes A j*(b j*(axis i q)-b i*(axis j q))
    ring
  have invisible (k : ℕ) : probe A b k v=0 := by
    dsimp only [v]
    rw [map_sub,map_smul,map_smul,axis_probe,axis_probe,clocks]
    change b j*(b i*(nodes A j)^k)-b i*(b j*(nodes A j)^k)=0
    ring
  have gone:=every_eigenvector_visible o width low (fun k=>(hd k).trans_ne nz)
    (common_eigen_volterra m y) invisible
  have eq:=congrFun gone i
  exact (neighbor_live o width low g nz hd term fj).2 (by simpa [v,axis,ij,Ne.symm ij] using eq)

end RKResearch.Certified.Graded.RearRead
