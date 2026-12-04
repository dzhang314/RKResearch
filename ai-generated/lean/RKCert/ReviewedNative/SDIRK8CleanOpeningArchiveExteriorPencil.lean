module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveFrontExterior
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-! The three calibrated pencil readings are bilinear in the
front and rear alternating pairs. No cofactor is inverted.
The rear slot equalities are an explicit input to the physical join. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil
open SmallProjectiveCubicCut RegularClock GradedPathHeight.MiddlePencil
open FrontSlot

variable {R : Type*} [CommRing R]

abbrev Vectors (R : Type*) := Fin 4→R
abbrev Kernels (R : Type*) := Fin 4→Fin 4→R

def contract (f : Kernels R) : R :=
  f 0 1+f 0 2+f 0 3+f 1 2+f 1 3+f 2 3

def view (p q : Vectors R) : Kernels R := wedge p q

def entry (m : Kernels R) (f p : Vectors R) : R :=
  dotFour p (fun j=>dotFour f (fun i=>m i j))

def pairTable (m : Kernels R) (f p : Bool→Vectors R) : Two R :=
  fun i j=>entry m (f j) (p i)

def push (m : Kernels R) (p : Vectors R) : Vectors R :=
  fun i=>dotFour p (m i)

private theorem entry_push (m : Kernels R) (f p : Vectors R) :
    entry m f p=dotFour f (push m p) := by
  simp only [entry,push,dotFour]
  ring

private theorem cross_contract (p q a b : Vectors R) :
    crossRead p q a b=contract (fun i j=>wedge p q i j*wedge a b i j) := by
  unfold crossRead dotFour wedge contract
  ring

def pairPush (m q : Kernels R) : Kernels R :=
  fun i j=>contract (fun k l=>wedge (m i) (m j) k l*q k l)

private theorem view_push (m : Kernels R) (p q : Vectors R) (i j : Fin 4) :
    wedge (push m p) (push m q) i j=pairPush m (view p q) i j := by
  change crossRead p q (m i) (m j)=_
  rw [cross_contract]
  unfold pairPush view contract
  ring

def exteriorValue (m p q : Kernels R) : R :=
  contract (fun i j=>p i j*pairPush m q i j)

theorem det_pairTable (m : Kernels R) (f p : Bool→Vectors R) :
    detTwo (pairTable m f p)=
      exteriorValue m (view (f false) (f true)) (view (p false) (p true)) := by
  have h : detTwo (pairTable m f p)=
      crossRead (f false) (f true) (push m (p false)) (push m (p true)) := by
    simp only [detTwo,pairTable,entry_push,crossRead]
    ring
  rw [h,cross_contract]
  simp only [exteriorValue,view,view_push]

def addKernel (m t : Kernels R) : Kernels R := fun i j=>m i j+t i j

private theorem table_add (m t : Kernels R) (f p : Bool→Vectors R) :
    pairTable (addKernel m t) f p=fun i j=>pairTable m f p i j+pairTable t f p i j := by
  funext i j
  simp only [pairTable,entry,addKernel,dotFour]
  ring

private theorem polar_as_sum (m t : Two R) :
    polar m t=detTwo (fun i j=>m i j+t i j)-detTwo m-detTwo t := by
  unfold polar detTwo
  ring

def exteriorPolar (m t p q : Kernels R) : R :=
  exteriorValue (addKernel m t) p q-exteriorValue m p q-exteriorValue t p q

theorem polar_pairTable (m t : Kernels R) (f p : Bool→Vectors R) :
    polar (pairTable m f p) (pairTable t f p)=
      exteriorPolar m t (view (f false) (f true)) (view (p false) (p true)) := by
  rw [polar_as_sum,←table_add m t f p]
  simp only [det_pairTable,exteriorPolar]

def Y (g : R) (p q : Kernels R) : Segre.Col R :=
  let t:=wordBasis g [none]
  ⟨exteriorValue t p q,exteriorPolar (wordBasis g []) t p q,
    exteriorPolar (wordBasis g [some 0]) t p q⟩

def shiftedForms (g x a : R) : Bool→Vectors R
  | false=>rearHop g x
  | true=>fun i=>rearClock g x i-a*rearHead g x i

/-- Exactly the already established reflected rear-slot equalities.
They are kept explicit rather than importing a private declaration. -/
def RearSlots (g u v : R) : Prop :=
  ∀ (w : List (Option R)),w.length≤1→∀j : Fin 3,
    archiveCells g u v w 0 j=dotFour (rearHop g v) (slotRead g u w j) ∧
    archiveCells g u v w 1 j=dotFour (rearClock g v) (slotRead g u w j) ∧
    archiveCells g u v w 2 j=dotFour (rearHead g v) (slotRead g u w j)

private theorem slot_table (g u v : R) (rear : RearSlots g u v) (w : List (Option R))
    (budget : w.length≤1) (i j : Fin 3) :
    archiveCells g u v w i j=entry (wordBasis g w) (frontForm g u j) (frontForm g v i) := by
  have h : slotRead g u w j=fun k=>dotFour (frontForm g u j) (fun l=>wordBasis g w l k) :=
    funext (front_slot_read g u w j)
  obtain ⟨h0,h1,h2⟩:=rear w budget j
  rw [h] at h0 h1 h2
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem shifted_physical_pair (g u v a d : R) (rear : RearSlots g u v)
    (w : List (Option R)) (budget : w.length≤1) :
    shifted (archiveCells g u v w) a d=
      pairTable (wordBasis g w) (shiftedForms g u a) (shiftedForms g v d) := by
  funext i j
  cases i <;> cases j <;>
    simp only [shifted,slot_table g u v rear w budget,pairTable,shiftedForms,frontForm,entry,dotFour]
    <;> ring

def archivedValues (g u v a d : R) : Segre.Col R :=
  let r:=archiveBilinearRows g u v
  Segre.get (fun q=>q.eval ⟨a,1⟩ ⟨d,1⟩) (r 0) (r 1) (r 2)

/-- The three literal calibrated evaluations are one exterior pencil,
with the original ordinary and complementary clocks in order. -/
theorem archived_values_Y (g u v a d : R) (rear : RearSlots g u v) :
    archivedValues g u v a d=
      Y g (view (shiftedForms g u a false) (shiftedForms g u a true))
        (view (shiftedForms g v d false) (shiftedForms g v d true)) := by
  let T:=archiveCells g u v [none]
  let B:=archiveCells g u v []
  let K:=archiveCells g u v [some 0]
  change (⟨(strictForm T).eval ⟨a,1⟩ ⟨d,1⟩,
    (mixedForm B T).eval ⟨a,1⟩ ⟨d,1⟩,(mixedForm K T).eval ⟨a,1⟩ ⟨d,1⟩⟩ : Segre.Col R)=_
  simp only [strictForm_eval,mixedForm_eval,T,B,K,
    shifted_physical_pair g u v a d rear [] (by simp),
    shifted_physical_pair g u v a d rear [none] (by simp),
    shifted_physical_pair g u v a d rear [some 0] (by simp),
    det_pairTable,polar_pairTable,Y]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.ArchiveQ0.ExteriorPencil
