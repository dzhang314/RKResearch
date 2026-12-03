module

public import RKCert.ReviewedNative.SDIRK8VerticalNodalInputs
public import RKCert.ReviewedNative.SDIRK8OneEndedAcceleratedRead
public import RKCert.ReviewedNative.GradedTwoClockMiddlePencil

@[expose] public section

/-! The four cells of each adapted physical two-site pairing are paid by
the original ordinary order conditions. The reversed polynomial is read
on the actual output vector and has the sign of its original clock roots. -/
namespace RKResearch.Certified.Graded.DepthNine.VerticalNodes
open GradedPathHeight GradedPathHeight.MiddlePencil ShiftedWords ShiftedProbes RearRead CubicReads DepthEight.Accelerated
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ}

def signedOnly (g u : K) (w : List (Letter K)) : K:=
  (-slope g u)*model (w++dualMark g u) 1-feedCoefficient g u*model (w++twiceHop g) 1

def cells (g t u : K) (w : List (Letter K)) : Two K
  | false,false=>trace g t u ([.hop g]++w++[.hop g])
  | false,true=>signedOnly g u (frontList g t++w++[.hop g])
  | true,false=>oneRead g t ([.hop g]++w++rearList g u)
  | true,true=>model (frontList g t++w++rearList g u) 1

private theorem compose (A : Matrix (Fin s) (Fin s) K) (p q : List (Letter K)) (v : Fin s→K) :
    run A (p++q) v=run A q (run A p v) := by
  induction p generalizing v with
  | nil=>rfl
  | cons a p ih=>exact ih (act A a v)

def input (A : Matrix (Fin s) (Fin s) K) (g t : K) : Bool→Fin s→K
  | false=>act A (.hop g) (high A g t)
  | true=>run A (frontList g t) 1

def output (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (g u : K) : Bool→Fin s→K
  | false=>low A b g u ᵥ* edgeMatrix A g
  | true=>wordRow A b (rearList g u)

variable [CharZero K] {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

theorem signed_only_paid (o : HasOrder 8 A b) (g u : K) (w : List (Letter K)) (len : w.length≤5) :
    low A b g u ⬝ᵥ run A w 1=signedOnly g u w := by
  rw [rear_expansion,←read_append_run,←read_append_run]
  rw [reading_one o _ (by rw [List.length_append];change 1+(w.length+2)≤8;omega),
    reading_one o _ (by rw [List.length_append];change 1+(w.length+2)≤8;omega)]
  rfl

theorem original_cells (o : HasOrder 8 A b) (g t u : K) (w : List (Letter K)) (len : w.length≤1) (i j : Bool) :
    output A b g u i ⬝ᵥ run A w (input A g t j)=cells g t u w i j := by
  have pull (v : Fin s→K) : output A b g u false ⬝ᵥ v=low A b g u ⬝ᵥ run A [.hop g] v:=by
    change (low A b g u ᵥ* edgeMatrix A g) ⬝ᵥ v=low A b g u ⬝ᵥ act A (.hop g) v
    rw [act_hop,GradedPathHeight.Words.fw,pow_one,Matrix.dotProduct_mulVec]
  have endRead (v : Fin s→K) : output A b g u true ⬝ᵥ v=reading A b (rearList g u) v :=
    wordRow_pair A b (rearList g u) v
  cases i <;> cases j
  · rw [pull]
    change low A b g u ⬝ᵥ run A [.hop g] (run A w (run A [.hop g] (high A g t)))=_
    rw [←compose,←compose]
    exact trace_true o g t u _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)
  · rw [pull]
    change low A b g u ⬝ᵥ run A [.hop g] (run A w (run A (frontList g t) 1))=_
    rw [←compose,←compose]
    exact signed_only_paid o g u _ (by simp only [List.length_append,frontList,List.length_cons,List.length_nil];omega)
  · rw [endRead,←read_append_run]
    change reading A b (w++rearList g u) (run A [.hop g] (high A g t))=_
    rw [←read_append_run]
    apply front_paid o
    simp only [List.length_append,rearList,List.length_cons,List.length_nil]
    omega
  · rw [endRead,←read_append_run]
    change reading A b (w++rearList g u) (run A (frontList g t) 1)=_
    rw [←read_append_run]
    apply reading_one o
    simp only [List.length_append,frontList,rearList,List.length_cons,List.length_nil]
    omega

end RKResearch.Certified.Graded.DepthNine.VerticalNodes
