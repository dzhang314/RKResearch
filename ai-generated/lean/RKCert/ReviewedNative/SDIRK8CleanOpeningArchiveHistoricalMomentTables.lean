module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveExteriorMiddleScale
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Literal historical pencil tables, with front-index clock weights
and the same factorial masses as the stock archive. The two affine
corner variables are not swapped. This is a symbolic read of the
three short moment operators, not a generated coefficient tape. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
open SmallProjectiveCubicCut IntegralWord RegularClock GradedPathHeight.MiddlePencil
open ArchiveQ0 ArchiveQ0.FrontSlot ArchiveQ0.ExteriorPencil
open ArchiveQ0.ExteriorPencil.ConstantColumns ArchiveQ0.ExteriorPencil.ReducedDeck

inductive MomentSlot where
  | mass
  | clock
  | strict

variable {R : Type*} [CommRing R]

def historicalWord : MomentSlot→List (Option R)
  | .mass=>[]
  | .clock=>[some 0]
  | .strict=>[none]

private theorem historical_budget (s : MomentSlot) :
    (historicalWord (R:=R) s).length≤1 := by
  cases s <;> simp [historicalWord]

/-- These are I, C, N on the front polynomial in the historical
pairing (the back polynomial is the second moment index).
For C or N the shifted factorial has index i+j+2. -/
def historicalKernel (g : R) : MomentSlot→Kernels R
  | .mass=>fun i j=>(mass (i.val+j.val+1):R)
  | .clock=>fun i j=>((i.val+1:ℕ):R)*(mass ((i.val+1)+j.val+1):R)
  | .strict=>fun i j=>(mass ((i.val+1)+j.val+1):R)-g*(mass (i.val+j.val+1):R)

theorem historical_kernel_word (g : R) (s : MomentSlot) :
    historicalKernel g s=wordBasis g (historicalWord s) := by
  funext i j
  cases s <;> simp [historicalKernel,historicalWord,wordBasis,readTerminal,affine,basisMoment]

/-- The old divided-monomial head uses the full coefficients
2, −2, 2; it is not the smaller regular integral-table head. -/
def historicalHead (g x : R) : Vectors R :=
  ![2*g^2*x^2*(x-1),-2*g*x*(2*x-1)*(x-2),2*(x-1)^2*(x-2),0]

def historicalHop (g : R) (w : Vectors R) : Vectors R :=
  ![-g*w 0,w 0-g*w 1,w 1-g*w 2,w 2]

def historicalClock (w : Vectors R) : Vectors R :=
  ![0,w 0,2*w 1,3*w 2]

def historicalForms (g x n d : R) : Bool→Vectors R
  | false=>historicalHop g (historicalHead g x)
  | true=>fun i=>d*historicalClock (historicalHead g x) i-n*historicalHead g x i

theorem historical_forms_read (g x n d : R) :
    historicalForms g x n d=homogeneousForms g x n d := by
  funext b
  cases b <;> rfl

private theorem historical_affine_forms (g x n : R) :
    historicalForms g x n 1=shiftedForms g x n := by
  rw [historical_forms_read]
  funext b i
  cases b
  · rfl
  · simp only [homogeneousForms,shiftedForms,one_mul]

def historicalTable (g u v : R) (s : MomentSlot) (p q : Pair R) : Two R :=
  pairTable (historicalKernel g s) (historicalForms g u p.x p.z) (historicalForms g v q.x q.z)

theorem historical_affine_table_read (g u v a d : R) (s : MomentSlot) :
    historicalTable g u v s ⟨a,1⟩ ⟨d,1⟩=shifted (archiveCells g u v (historicalWord s)) a d := by
  change pairTable (historicalKernel g s) (historicalForms g u a 1)
    (historicalForms g v d 1)=_
  rw [historical_kernel_word,historical_affine_forms,historical_affine_forms]
  exact (shifted_physical_pair g u v a d (archive_rear_slots g u v)
    (historicalWord s) (historical_budget s)).symm

theorem historical_cofactor_table_read (g u v : R) (q : Fin 4→R) (s : MomentSlot) :
    historicalTable g u v s ⟨q 1,q 0⟩ ⟨q 2,q 0⟩=
      archiveCofactorTable g u v q (historicalWord s) := by
  change pairTable (historicalKernel g s) (historicalForms g u (q 1) (q 0))
    (historicalForms g v (q 2) (q 0))=_
  rw [historical_kernel_word,historical_forms_read,historical_forms_read]
  exact (cofactor_table_homogeneous g u v q (historicalWord s) (historical_budget s)).symm

def historicalPencil (g u v a d : R) : Segre.Col R :=
  let B:=historicalTable g u v .mass ⟨a,1⟩ ⟨d,1⟩
  let K:=historicalTable g u v .clock ⟨a,1⟩ ⟨d,1⟩
  let T:=historicalTable g u v .strict ⟨a,1⟩ ⟨d,1⟩
  ⟨detTwo T,polar B T,polar K T⟩

/-- The four unit corners produce zz, xz, zx, xx, in that order. -/
def historicalBilinearRows (g u v : R) : Fin 3→Bi R :=
  ![RegularClock.corners (fun a d=>(historicalPencil g u v a d).a),
    RegularClock.corners (fun a d=>(historicalPencil g u v a d).b),
    RegularClock.corners (fun a d=>(historicalPencil g u v a d).c)]

theorem historical_bilinear_rows_read (g u v : R) :
    historicalBilinearRows g u v=archiveBilinearRows g u v := by
  simp only [historicalBilinearRows,historicalPencil,historical_affine_table_read,historicalWord,
    archiveBilinearRows,strictForm,mixedForm]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.VerticalHistorical
