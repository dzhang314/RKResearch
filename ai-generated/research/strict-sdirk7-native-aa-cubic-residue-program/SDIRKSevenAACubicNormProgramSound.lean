module
public import SDIRKSevenAACubicNormProgram
public import SDIRKSevenAAZWComponent
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.Certified.Graded.SDIRKSeven.Border
open RKResearch.Certified.CoefficientResultant
open RKResearch.FiniteFreeResidueLift
open scoped BigOperators

noncomputable section

section ProgramSound
variable {A R : Type*} [Arithmetic A] [CommRing R]
local instance : Arithmetic R := ringArith R
variable (h : ProgramMap A R)

attribute [local simp] ProgramMap.int ProgramMap.add ProgramMap.mul ProgramMap.neg
attribute [local simp] subR sub_eq_add_neg

theorem normTapeSeed_read (s x : A) :
    h.f (normTapeSeed s x)=aaDoubleH (h.f s) (h.f x) := by
  simp [normTapeSeed,aaDoubleH]

theorem normTapeLeg_read (j : Fin 2) (z x : A) :
    h.f (normTapeLeg j z x)=aaRawLeg j (h.f z) (h.f x) := by
  unfold normTapeLeg aaRawLeg
  split_ifs <;> simp

theorem normTapeRawClock_read (s : A) (i : Fin 3) :
    h.f (normTapeRawClock s i)=aaRawClock (h.f s) i := by
  simp [normTapeRawClock,aaRawClock]

theorem normTapeClock_read (rear : Bool) (z s : A) (i : Fin 3) :
    h.f (normTapeClock rear z s i)=aaPolyClock rear (h.f z) (h.f s) i := by
  cases rear <;> simp [normTapeClock,aaPolyClock,normTapeRawClock_read h]

theorem normTapeOthers_eq : ∀ (i : Fin 3) (j : Fin 2),normTapeOthers i j=aaOthers i j := by decide
theorem normTapePair_eq : ∀ i : Fin 3,normTapePair i=aaPair i := by decide

theorem normTapeDen_read (x : Fin 3→A) (i : Fin 3) :
    h.f (normTapeDen x i)=aaPolyCardDen (fun j=>h.f (x j)) i := by
  simp [normTapeDen,aaPolyCardDen,normTapeOthers_eq]

theorem normTapeNum_read (x : Fin 3→A) (i j : Fin 3) :
    h.f (normTapeNum x i j)=aaPolyCardNum (fun k=>h.f (x k)) i j := by
  unfold normTapeNum aaPolyCardNum
  split_ifs <;> simp [normTapeOthers_eq]

theorem normTapeH0_read (s : A) :
    h.f (normTapeH0 s)=aaPolyNormalizer (h.f s) := by
  simp [normTapeH0,aaPolyNormalizer,normTapeSeed_read h]

theorem normTapeHead_read (s : A) (i : Fin 3) :
    h.f (normTapeHead s i)=aaPolySeed (h.f s) i := by
  simp only [normTapeHead,aaPolySeed,normTapeSeed_read h,normTapeRawClock_read h]

theorem normTapeBankDen_read (rear : Bool) (z s : A) :
    h.f (normTapeBankDen rear z s)=aaPolyBankDen rear (h.f z) (h.f s) := by
  simp [normTapeBankDen,aaPolyBankDen,normTapeAll,aaPolyProd,normTapeDen_read h,
    normTapeClock_read h,normTapeH0_read h,normTapeHead_read h]

def normTapeLegColumn (j : Fin 2) : Fin 3 := ⟨j.val, by have := j.isLt; omega⟩

theorem normTapeLegColumn_ne : ∀ j : Fin 2,normTapeLegColumn j≠2 := by decide
theorem normTapeLegColumn_slot : ∀ j : Fin 2,aaPolyLegSlot (normTapeLegColumn j)=j := by decide

theorem normTapeBankLeg_read (rear : Bool) (z s : A) (j : Fin 2) (k : Fin 3) :
    h.f (normTapeBankLeg rear z s j k)=aaPolyBank rear (h.f z) (h.f s) (normTapeLegColumn j) k := by
  simp [normTapeBankLeg,aaPolyBank,Fin.sum_univ_three,normTapeExcept,aaPolyExcept,
    normTapeDen_read h,normTapeClock_read h,normTapeH0_read h,normTapeHead_read h,
    normTapeNum_read h,normTapeLeg_read h,normTapeOthers_eq,normTapeLegColumn_ne,normTapeLegColumn_slot]

theorem normTapeAffine_read (z u v : A) (j : Fin 2) (k : Fin 3) :
    (h.f (normTapeAffine z u v j k).1,h.f (normTapeAffine z u v j k).2)=
      aaPolyAffine (h.f z) (h.f u) (h.f v) (normTapeLegColumn j) k := by
  simp [normTapeAffine,aaPolyAffine,normTapeLegColumn_ne,
    normTapeBankDen_read h,normTapeBankLeg_read h]

theorem normTapeAffProd_read (a b : A×A) (k : Fin 3) :
    h.f (normTapeAffProd a b k)=aaPolyAffineProduct (h.f a.1,h.f a.2) (h.f b.1,h.f b.2) k := by
  unfold normTapeAffProd aaPolyAffineProduct
  split_ifs <;> simp

theorem normTapeRow_read (z u v : A) (i j : Fin 3) :
    h.f (normTapeRow z u v i j)=aaPolyMinorCoeffs (h.f z) (h.f u) (h.f v) (0,i) j := by
  simp [normTapeRow,aaPolyMinorCoeffs,normTapePair_eq,normTapeAffProd_read h,
    normTapeAffine_read h]; rfl

theorem normTapeDet_read (z u v : A) :
    h.f (normTapeDet z u v)=aaChosenPencil (h.f z) (h.f u) (h.f v) := by
  simp [normTapeDet,aaChosenPencil,pencilMinor,normTapeRow_read h]

/-- The stock two-slot program denotes the full quadratic algebra,
including split and nonreduced specializations. -/
def normQuadRead (s w : A) :
    @ProgramMap (A×A) (QuadraticAlgebra R (-(h.f w)) (h.f s))
      (normQuadOps s w) (ringArith (QuadraticAlgebra R (-(h.f w)) (h.f s))) := by
  let Q := QuadraticAlgebra R (-(h.f w)) (h.f s)
  letI : Arithmetic (A×A) := normQuadOps s w
  letI : Arithmetic Q := ringArith Q
  refine ⟨fun x=>⟨h.f x.1,h.f x.2⟩,?_,?_,?_,?_,?_⟩
  · intro n
    ext
    · change h.f (n:A)=(n:Q).re
      rw [h.int,QuadraticAlgebra.re_intCast]
    · change h.f (numR 0:A)=(n:Q).im
      rw [QuadraticAlgebra.im_intCast,h.num]
      simp
  · intro a b
    ext <;> simp [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
  · intro a b
    ext
    · change h.f (a.1*b.1 ⊖ w*a.2*b.2)=
        ((⟨h.f a.1,h.f a.2⟩:Q)*⟨h.f b.1,h.f b.2⟩).re
      simp
    · change h.f (a.1*b.2+a.2*b.1+s*a.2*b.2)=
        ((⟨h.f a.1,h.f a.2⟩:Q)*⟨h.f b.1,h.f b.2⟩).im
      simp
  · intro a
    ext <;> simp
  · intro a
    ext
    · change h.f (numR 0:A)=(0:Q).re
      simp
    · change h.f (numR 0:A)=(0:Q).im
      simp

theorem normTapeOfChosen_read (z s w : A) :
    h.f (normTapeOfChosen z s w)=aaChosenPencilNorm (h.f z) (h.f s) (h.f w) := by
  let A' := normQuadOps s w
  let Q := QuadraticAlgebra R (-(h.f w)) (h.f s)
  let qr := normQuadRead h s w
  have image (x : A×A) : qr.f x = (⟨h.f x.1,h.f x.2⟩:Q) := rfl
  let a : A×A := @normTapeDet _ A' (z,numR 0) (numR 0,numR 1) (s,-(numR 1:A))
  have pp := @normTapeDet_read (A×A) Q A' inferInstance qr
    (z,numR 0) (numR 0,numR 1) (s,-(numR 1:A))
  simp only [image] at pp
  change (⟨h.f a.1,h.f a.2⟩:Q)=
    aaChosenPencil ⟨h.f z,h.f (numR 0)⟩ ⟨h.f (numR 0),h.f (numR 1)⟩ ⟨h.f s,h.f (-(numR 1:A))⟩ at pp
  simp only [h.num,h.neg,native_num,Nat.cast_zero,Nat.cast_one] at pp
  change (⟨h.f a.1,h.f a.2⟩:Q)=aaPencilQuadratic (h.f z) (-(h.f w)) (h.f s) at pp
  have p1 := congrArg QuadraticAlgebra.re pp
  have p2 := congrArg QuadraticAlgebra.im pp
  change h.f a.1=(aaPencilQuadratic (h.f z) (-(h.f w)) (h.f s)).re at p1
  change h.f a.2=(aaPencilQuadratic (h.f z) (-(h.f w)) (h.f s)).im at p2
  change h.f (a.1⇈2+s*a.1*a.2+w*a.2⇈2)=_
  simp only [h.add,h.mul,h.power,native_pow,p1,p2,aaChosenPencilNorm]

theorem coeffEvalTape_read (w : A) (a : List A) :
    h.f (jointNormTape.coeffEvalTape w a)=coeffEval h.f (h.f w) a := by
  induction a with
  | nil => simp [jointNormTape.coeffEvalTape,coeffEval]
  | cons x a ih =>
    change h.f (x+w*jointNormTape.coeffEvalTape w a)=h.f x+h.f w*coeffEval h.f (h.f w) a
    simp [ih]

theorem jointNormTape_read (z s w : A) :
    h.f (jointNormTape z s w)=aaCubicNormUnit (h.f z) (h.f s) (h.f w) := by
  rw [jointNormTape,h.add,normTapeOfChosen_read,coeffEvalTape_read]
  congr 1
  change coeffEval h.f (h.f w) (List.ofFn (fun i : Fin 4=>bihorner z s (bareCoeffs i)))=
    evalCoeffs (fun i=>coeffBiv (h.f z) (h.f s) (bareCoeffs i)) (h.f w)
  have reader (i : Fin 4) : h.f (bihorner z s (bareCoeffs i))=
      coeffBiv (h.f z) (h.f s) (bareCoeffs i) := by
    rw [ProgramMap.bihorner_map,←ure_bihorner,coeffBivMap_apply]
    rfl
  rw [evalCoeffs,Fin.sum_univ_four]
  simp [coeffEval,List.ofFn_succ,reader]
  ring

end ProgramSound
#print axioms normTapeDet_read
#print axioms normTapeOfChosen_read
#print axioms jointNormTape_read

end
end RKResearch.Certified.MixedResidue.AAFour
end
