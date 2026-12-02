module

public import RKCert.ReviewedNative.QuadraticPairStageMatrices
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.QuadraticPairStage
open scoped Matrix

variable {S D F : Type*} [DecidableEq S] [DecidableEq D] [CommRing F]

def multiplyMatrix (x : Slot S D→F) (mixed added : D→F) : Matrix (Slot S D) (Slot S D) F :=
  pairedMatrix (fun i=>x (.inl i)) (fun d=>x (.inr (d,false))) mixed
    (fun d=>x (.inr (d,true))) added

variable [Fintype S] [Fintype D]

theorem multiply_action (p s : D→F) (x : Slot S D→F) (mixed added : D→F)
    (hm : ∀ d,mixed d= -p d*x (.inr (d,true)))
    (ha : ∀ d,added d=x (.inr (d,false))+s d*x (.inr (d,true))) (y : Slot S D→F) :
    multiplyMatrix x mixed added *ᵥ y=timesSlots p s x y := by
  rw [multiplyMatrix,paired_action]
  funext i
  rcases i with i|⟨d,k⟩
  · rfl
  · cases k <;> simp only [timesSlots,hm,ha] <;> ring

end RKResearch.Certified.QuadraticPairStage
