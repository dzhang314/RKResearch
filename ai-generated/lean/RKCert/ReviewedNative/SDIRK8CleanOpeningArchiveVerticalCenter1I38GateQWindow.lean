module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38CofactorClip
public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveVerticalCenter1I38GateQExpr
import Mathlib.Tactic.FinCases

@[expose] public section

/-! A single clipped signed cofactor bank supplies the actual
raw gate and all four literal q windows through degree four.
The two discarded tails are paid by the known double factors. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open Polynomial ArchiveQ0 ArchiveQ0.ExteriorPencil.ReducedDeck
open VerticalCenter2Model (gateOf rawGate)
open VerticalCenter1Model (centerOneCubic)
open VerticalCenter1Sparse (centerOneRawReducedQ)

variable {R : Type*} [CommRing R]

def i38GateQModelInputs (p : Fin 3→A01Window) (r : Fin 4→A01Window) : Fin 7→A01Window :=
  let s:=i38CofactorClipWindows r
  ![p 0,p 1,p 2,s 0,s 1,s 2,s 3]

noncomputable def i38GateQActualInputs (a u w : R) (P : Fin 3→R[X])
    (r : Fin 4→A01Window) : Fin 7→R[X] :=
  let T:=archiveRawNormalizedR (P 0) (P 1) (P 2)
  let s:=i38CofactorClipPolys a u w T r
  ![P 0,P 1,P 2,s 0,s 1,s 2,s 3]

def i38GateQAtoms : Fin 4→I38Expr 7 :=
  ![.input 3,.input 4,.input 5,.input 6]

def i38RawGateWindow (p : Fin 3→A01Window) (r : Fin 4→A01Window) : A01Window :=
  i38ExprWindow (i38GateQModelInputs p r) (i38GateFromCofactors i38GateQAtoms)

def i38RawQWindow (p : Fin 3→A01Window) (r : Fin 4→A01Window) (i : Fin 4) : A01Window :=
  i38ExprWindow (i38GateQModelInputs p r)
    (i38ReducedQExpr (.input 0) (.input 1) (.input 2) i38GateQAtoms i)

private theorem i38_gate_q_inputs_fit (a u w : R) (p : Fin 3→A01Window) (P : Fin 3→R[X])
    (r : Fin 4→A01Window)
    (pf : ∀j,A01WindowFits a u w 5 (p j) (P j))
    (rf : ∀i,A01WindowFits a u w (i38CofactorWidth i) (r i)
      (archiveRawNormalizedR (P 0) (P 1) (P 2) i)) (j : Fin 7) :
    A01WindowFits a u w 5 (i38GateQModelInputs p r j) (i38GateQActualInputs a u w P r j) := by
  let T:=archiveRawNormalizedR (P 0) (P 1) (P 2)
  fin_cases j
  · exact pf 0
  · exact pf 1
  · exact pf 2
  · exact i38_cofactor_clip_fits a u w T r rf 0
  · exact i38_cofactor_clip_fits a u w T r rf 1
  · exact i38_cofactor_clip_fits a u w T r rf 2
  · exact i38_cofactor_clip_fits a u w T r rf 3

private theorem i38_gate_q_atoms_read (a u w : R) (P : Fin 3→R[X]) (r : Fin 4→A01Window) :
    (fun i=>i38ExprRead (i38GateQActualInputs a u w P r) (i38GateQAtoms i))=
      i38CofactorClipPolys a u w (archiveRawNormalizedR (P 0) (P 1) (P 2)) r := by
  funext i
  fin_cases i <;> rfl

private theorem i38_prefix_coeff_equal (P Q : R[X]) (n j : ℕ) (hj : j<n)
    (d : (X:R[X])^n∣P-Q) : P.coeff j=Q.coeff j := by
  apply sub_eq_zero.mp
  simpa only [coeff_sub] using X_pow_dvd_iff.mp d j hj

theorem i38_gate_q_windows_fit (a u w : R) (inverse : w*(1470:R)=1)
    (clean : u^2=1+2*u) (cubic : centerOneCubic u a=0)
    (p : Fin 3→A01Window) (P : Fin 3→R[X]) (r : Fin 4→A01Window)
    (pf : ∀j,A01WindowFits a u w 5 (p j) (P j))
    (rf : ∀i,A01WindowFits a u w (i38CofactorWidth i) (r i)
      (archiveRawNormalizedR (P 0) (P 1) (P 2) i))
    (r₀ : (X:R[X])^2∣archiveRawNormalizedR (P 0) (P 1) (P 2) 0)
    (r₁ : (X:R[X])^2∣archiveRawNormalizedR (P 0) (P 1) (P 2) 1)
    (gd : (X:R[X])^2∣rearGuard (P 2)) :
    A01WindowFits a u w 5 (i38RawGateWindow p r) (rawGate (P 0) (P 1) (P 2)) ∧
    ∀i,A01WindowFits a u w 5 (i38RawQWindow p r i) (centerOneRawReducedQ (P 0) (P 1) (P 2) i) := by
  let T:=archiveRawNormalizedR (P 0) (P 1) (P 2)
  let S:=i38CofactorClipPolys a u w T r
  let A:=i38GateQActualInputs a u w P r
  let M:=i38GateQModelInputs p r
  have fit:=i38_gate_q_inputs_fit a u w p P r pf rf
  have e₀ : T 0=S 0 := rfl
  have e₁ : T 1=S 1 := rfl
  have d₂ : (X:R[X])^3∣T 2-S 2 :=
    i38_cofactor_clip_tail a u w T r rf 2 (by decide)
  have d₃ : (X:R[X])^3∣T 3-S 3 :=
    i38_cofactor_clip_tail a u w T r rf 3 (by decide)
  have readGate : i38ExprRead A (i38GateFromCofactors i38GateQAtoms)=gateOf S := by
    rw [i38_gate_from_cofactors_read]
    exact congrArg gateOf (i38_gate_q_atoms_read a u w P r)
  have readQ (i : Fin 4) :
      i38ExprRead A (i38ReducedQExpr (.input 0) (.input 1) (.input 2) i38GateQAtoms i)=
        reducedCofactors (P 0) (P 1) (P 2) S i := by
    simp only [i38_reduced_q_expr_read,A,i38_read_input,i38_gate_q_atoms_read]
    rfl
  constructor
  · have f:=i38_expr_window_fits a u w inverse clean cubic 5 M A fit
      (i38GateFromCofactors i38GateQAtoms)
    rw [readGate] at f
    have h:=i38_gate_larger_cofactor_tail T S e₀ e₁ r₀ r₁ d₂ d₃
    intro j hj
    exact (f j hj).trans (i38_prefix_coeff_equal _ _ 5 j hj h).symm
  · intro i
    have f:=i38_expr_window_fits a u w inverse clean cubic 5 M A fit
      (i38ReducedQExpr (.input 0) (.input 1) (.input 2) i38GateQAtoms i)
    rw [readQ] at f
    have h:=i38_reduced_q_larger_cofactor_tail (P 0) (P 1) (P 2) T S e₀ e₁ gd d₂ d₃ i
    intro j hj
    exact (f j hj).trans (i38_prefix_coeff_equal _ _ 5 j hj h).symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
