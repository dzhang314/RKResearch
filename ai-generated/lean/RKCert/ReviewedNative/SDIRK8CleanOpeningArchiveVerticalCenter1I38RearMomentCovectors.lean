module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38RearFirstBasis
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveHistoricalMomentTables
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! In the moving first-order rear basis all six literal
M/K/T covectors depend on the same three front moments. The
integer check here is only the fixed factorial recurrence. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut IntegralWord
open ArchiveQ0 ArchiveQ0.ExteriorPencil

variable {R : Type*} [CommRing R]

def i38RearFirstProject (g y : R) (p : Vectors R) : Segre.Col R :=
  ⟨moment p 1+g*y*moment p 0,moment p 2,moment p 3⟩

def i38RearFirstCovector (g y : R) : MomentSlot→Bool→Segre.Col R
  | .mass,false=>⟨1,0,0⟩
  | .mass,true=>⟨0,1,0⟩
  | .clock,false=>⟨i38RearCalKappa g y,-2,0⟩
  | .clock,true=>⟨0,1,-3⟩
  | .strict,false=>⟨i38RearCalAlpha g y,1,0⟩
  | .strict,true=>⟨0,-g,1⟩

private theorem i38_dot_mass_slot (g : R) (p : Vectors R) (j : Fin 4) :
    dotFour p (fun i=>historicalKernel g .mass i j)=moment p j.val := by
  unfold moment
  congr 1
  funext i
  simp only [historicalKernel,basisMoment,Nat.add_comm i.val j.val]

private theorem i38_dot_shift_slot (p : Vectors R) (j : Fin 4) :
    dotFour p (fun i=>(mass ((i.val+1)+j.val+1):R))=moment p (j.val+1) := by
  unfold moment
  congr 1
  funext i
  unfold basisMoment
  have e : (i.val+1)+j.val+1=(j.val+1)+i.val+1 := by omega
  rw [e]

private theorem i38_rear_clock_kernel_slot (g : R) (i j : Fin 4) :
    historicalKernel g .clock i j=historicalKernel g .mass i j-
      ((j.val+1:ℕ):R)*(mass ((i.val+1)+j.val+1):R) := by
  fin_cases i <;> fin_cases j <;> norm_num [historicalKernel,mass,Nat.factorial]

private theorem i38_dot_clock_slot (g : R) (p : Vectors R) (j : Fin 4) :
    dotFour p (fun i=>historicalKernel g .clock i j)=
      moment p j.val-((j.val+1:ℕ):R)*moment p (j.val+1) := by
  calc
    _=dotFour p (fun i=>historicalKernel g .mass i j)-
        ((j.val+1:ℕ):R)*dotFour p (fun i=>(mass ((i.val+1)+j.val+1):R)) := by
      simp only [i38_rear_clock_kernel_slot,dotFour]
      ring
    _=_ := by rw [i38_dot_mass_slot,i38_dot_shift_slot]

private theorem i38_dot_strict_slot (g : R) (p : Vectors R) (j : Fin 4) :
    dotFour p (fun i=>historicalKernel g .strict i j)=moment p (j.val+1)-g*moment p j.val := by
  calc
    _=dotFour p (fun i=>(mass ((i.val+1)+j.val+1):R))-
        g*dotFour p (fun i=>historicalKernel g .mass i j) := by
      simp only [historicalKernel,dotFour]
      ring
    _=_ := by rw [i38_dot_mass_slot,i38_dot_shift_slot]

private theorem i38_entry_rear_first_false (g y : R) (M : Kernels R) (p : Vectors R) :
    entry M p (i38RearFirstBasis g y false)=
      g*y*dotFour p (fun i=>M i 0)+dotFour p (fun i=>M i 1) := by
  simp [entry,dotFour,i38RearFirstBasis]

private theorem i38_entry_rear_first_true (g y : R) (M : Kernels R) (p : Vectors R) :
    entry M p (i38RearFirstBasis g y true)=dotFour p (fun i=>M i 2) := by
  simp [entry,dotFour,i38RearFirstBasis]

theorem i38_entry_rear_first_covector (g y : R) (nil : y^2=0)
    (p : Vectors R) (s : MomentSlot) (b : Bool) :
    entry (historicalKernel g s) p (i38RearFirstBasis g y b)=
      i38RearCalDot (i38RearFirstCovector g y s b) (i38RearFirstProject g y p) := by
  cases s <;> cases b
  · rw [i38_entry_rear_first_false,i38_dot_mass_slot,i38_dot_mass_slot]
    simp [i38RearCalDot,i38RearFirstProject,i38RearFirstCovector]
    ring
  · rw [i38_entry_rear_first_true,i38_dot_mass_slot]
    simp [i38RearCalDot,i38RearFirstProject,i38RearFirstCovector]
  · rw [i38_entry_rear_first_false,i38_dot_clock_slot,i38_dot_clock_slot]
    simp [i38RearCalDot,i38RearFirstProject,i38RearFirstCovector,i38RearCalKappa]
    linear_combination (g^2*moment p 0)*nil
  · rw [i38_entry_rear_first_true,i38_dot_clock_slot]
    simp [i38RearCalDot,i38RearFirstProject,i38RearFirstCovector] <;> ring
  · rw [i38_entry_rear_first_false,i38_dot_strict_slot,i38_dot_strict_slot]
    simp [i38RearCalDot,i38RearFirstProject,i38RearFirstCovector,i38RearCalAlpha]
    linear_combination (-(g^2)*moment p 0)*nil
  · rw [i38_entry_rear_first_true,i38_dot_strict_slot]
    simp [i38RearCalDot,i38RearFirstProject,i38RearFirstCovector] <;> ring

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
