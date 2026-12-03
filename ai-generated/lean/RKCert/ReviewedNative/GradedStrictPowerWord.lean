module

public import RKCert.ReviewedNative.SDIRK8OneEndedAcceleratedRead
public import RKCert.ReviewedNative.SDIRK8AcceleratedPaidTrace

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralPower
open GradedPathHeight.Words ShiftedWords ShiftedWords.Mirror ShiftedProbes
open scoped Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [Field K]

def strictN (g : K) (n : ℕ) : List (Letter K) := List.replicate n (.hop g)

theorem strict_run (A : Matrix I I K) (g : K) (n : ℕ) (x : I→K) :
    run A (strictN g n) x=fw (edgeMatrix A g) n x := by
  induction n generalizing x with
  | zero=>simp [strictN,run,fw]
  | succ n ih=>
    change run A (strictN g n) (act A (.hop g) x)=fw (edgeMatrix A g) (n+1) x
    rw [ih,act_hop,fw_fw]

theorem reverse_five (g : K) : reverse (strictN g 5)=strictN g 5 := rfl
theorem sign_five (g : K) : sign (strictN g 5)=1 := rfl

variable [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

theorem front_five (o : HasOrder 8 A b) (g t : K) :
    Accelerated.oneRead g t (strictN g 5)=b ⬝ᵥ fw (edgeMatrix A g) 5 (Accelerated.high A g t) := by
  rw [←Accelerated.front_paid o _ _ _ (by change 5≤5;decide)]
  exact read_hops_only A b g 5 _

theorem rear_five (o : HasOrder 8 A b) (g t : K) :
    Accelerated.oneRead g t (strictN g 5)=Accelerated.low A b g t ⬝ᵥ fw (edgeMatrix A g) 5 1 := by
  rw [Accelerated.rear_paid o _ _ _ (by change 5≤5;decide),reverse_five,sign_five,one_mul,strict_run]

theorem trace_two (o : HasOrder 8 A b) (g t u : K) :
    Accelerated.trace g t u (strictN g 2)=
      Accelerated.low A b g u ⬝ᵥ fw (edgeMatrix A g) 2 (Accelerated.high A g t) := by
  rw [←Accelerated.trace_true o _ _ _ _ (by change 2≤3;decide),strict_run]

end RKResearch.Certified.Graded.DepthEight.CentralPower
