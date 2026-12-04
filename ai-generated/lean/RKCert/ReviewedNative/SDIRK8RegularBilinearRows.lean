module

public import RKCert.ReviewedNative.GradedTwoClockMiddlePencil
public import RKCert.ReviewedNative.ThreeBilinearSegre

@[expose] public section
/-! Independent incoming and outgoing clock shifts occur at most once in each
determinant term. Coefficient rows below retain the constant and mixed terms. -/
namespace RKResearch.Certified.Graded.DepthNine.RegularClock
open SmallProjectiveCubicCut GradedPathHeight.MiddlePencil
variable {K : Type*} [CommRing K]

abbrev NineCells (K : Type*) := Fin 3 → Fin 3 → K

/-- Indices 0,1,2 denote the strict operator, the unshifted clock, and the identity.
Rows are output-side operators, columns input-side operators. -/
def shifted (m : NineCells K) (a d : K) : Two K
  | false,false => m 0 0
  | false,true  => m 0 1-a*m 0 2
  | true,false  => m 1 0-d*m 2 0
  | true,true   => m 1 1-a*m 1 2-d*m 2 1+a*d*m 2 2

/-- On the output side the local clock is the complement of the ordinary clock. -/
def reflected (m : NineCells K) : NineCells K :=fun i j=>if i=1 then m 2 j-m 1 j else m i j

def signRow (m : Two K) : Two K:=fun i j=>if i then -(m i j) else m i j

theorem reflect_shifted (m : NineCells K) (a d : K) :
    shifted (reflected m) a d=signRow (shifted m a (1-d)) := by
  funext i j
  cases i <;> cases j <;> simp [shifted,reflected,signRow] <;> ring

theorem reflect_gates (b k t : Two K) (h : Gates b k t) :
    Gates (signRow b) (signRow k) (signRow t) := by
  obtain ⟨e,f,q⟩:=h
  constructor
  · simp only [signRow,detTwo,Bool.false_eq_true,ite_false,ite_true] at *
    linear_combination -e
  · simp only [signRow,polar,Bool.false_eq_true,ite_false,ite_true] at *
    linear_combination -f
  · simp only [signRow,polar,Bool.false_eq_true,ite_false,ite_true] at *
    linear_combination -q

def corners (f : K→K→K) : Bi K:=
  ⟨f 0 0,f 1 0-f 0 0,f 0 1-f 0 0,f 1 1-f 1 0-f 0 1+f 0 0⟩

def strictForm (t : NineCells K) : Bi K := corners (fun a d=>detTwo (shifted t a d))
def mixedForm (b t : NineCells K) : Bi K := corners (fun a d=>polar (shifted b a d) (shifted t a d))

theorem strictForm_eval (t : NineCells K) (a d : K) :
    (strictForm t).eval ⟨a,1⟩ ⟨d,1⟩=detTwo (shifted t a d) := by
  simp only [strictForm,corners,Bi.eval,detTwo,shifted]
  ring

theorem mixedForm_eval (b t : NineCells K) (a d : K) :
    (mixedForm b t).eval ⟨a,1⟩ ⟨d,1⟩=polar (shifted b a d) (shifted t a d) := by
  simp only [mixedForm,corners,Bi.eval,polar,shifted]
  ring

theorem cofactor_zero (b k t : NineCells K) (a d : K)
    (paid : Gates (shifted b a d) (shifted k a d) (shifted t a d)) :
    Segre.gate (strictForm t) (mixedForm b t) (mixedForm k t)=0 := by
  apply Segre.gate_zero _ _ _ a d
  · exact (strictForm_eval t a d).trans paid.strict
  · exact (mixedForm_eval b t a d).trans paid.mixedMass
  · exact (mixedForm_eval k t a d).trans paid.mixedClock

end RKResearch.Certified.Graded.DepthNine.RegularClock
