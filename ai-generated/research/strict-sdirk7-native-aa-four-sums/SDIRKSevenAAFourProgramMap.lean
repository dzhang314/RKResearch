module

public import SDIRKSevenAAFourFiniteProgram
public import SDIRKSevenProgramMorphism

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

variable {A : Type u} {B : Type v} [Arithmetic A] [Arithmetic B]

attribute [local simp] ProgramMap.int ProgramMap.add ProgramMap.mul ProgramMap.neg ProgramMap.inv

@[simp] theorem pRaw_map (h : ProgramMap A B) (z u v : A) :
    h.f (pRaw z u v)=pRaw (h.f z) (h.f u) (h.f v) := by
  simp [pRaw,pD,pDet,pDoubleH,pClock,pLeg]

def pairMap (h : ProgramMap A B) (s w : A) :
    @ProgramMap (A×A) (B×B) (pairOps s w) (pairOps (h.f s) (h.f w)) := by
  letI : Arithmetic (A×A) := pairOps s w
  letI : Arithmetic (B×B) := pairOps (h.f s) (h.f w)
  refine ⟨fun p => (h.f p.1,h.f p.2),?_,?_,?_,?_,?_⟩
  · intro n
    change (h.f (n:A),h.f (numR 0))=((n:B),numR 0)
    simp
  · intro x y
    change (h.f (x.1+y.1),h.f (x.2+y.2))=(h.f x.1+h.f y.1,h.f x.2+h.f y.2)
    simp
  · intro x y
    change (h.f (x.1*y.1 ⊖ w*x.2*y.2),h.f (x.1*y.2+x.2*y.1+s*x.2*y.2))=
      (h.f x.1*h.f y.1 ⊖ h.f w*h.f x.2*h.f y.2,
        h.f x.1*h.f y.2+h.f x.2*h.f y.1+h.f s*h.f x.2*h.f y.2)
    simp
  · intro x
    change (h.f (-x.1),h.f (-x.2))=(-h.f x.1,-h.f x.2)
    simp
  · intro _
    change (h.f (numR 0),h.f (numR 0))=(numR 0,numR 0)
    simp

theorem pNorm_map (h : ProgramMap A B) (s z w : A) :
    h.f (pNorm s z w)=pNorm (h.f s) (h.f z) (h.f w) := by
  let a := @pRaw (A×A) (pairOps s w) (z,numR 0) (numR 0,numR 1) (s,-numR 1)
  let b := @pRaw (B×B) (pairOps (h.f s) (h.f w))
    (h.f z,numR 0) (numR 0,numR 1) (h.f s,-numR 1)
  have x := @pRaw_map _ _ (pairOps s w) (pairOps (h.f s) (h.f w))
    (pairMap h s w) (z,numR 0) (numR 0,numR 1) (s,-numR 1)
  change (h.f a.1,h.f a.2)=
    @pRaw (B×B) (pairOps (h.f s) (h.f w)) (h.f z,h.f (numR 0))
      (h.f (numR 0),h.f (numR 1)) (h.f s,h.f (-numR 1)) at x
  simp only [ProgramMap.num,ProgramMap.neg] at x
  change (h.f a.1,h.f a.2)=b at x
  have e₁ := congrArg Prod.fst x
  have e₂ := congrArg Prod.snd x
  change h.f a.1=b.1 at e₁
  change h.f a.2=b.2 at e₂
  change h.f ((a.1 ⇈ 2)+s*a.1*a.2+w*(a.2 ⇈ 2))=
      (b.1 ⇈ 2)+h.f s*b.1*b.2+h.f w*(b.2 ⇈ 2)
  simp only [ProgramMap.add,ProgramMap.mul,ProgramMap.power,e₁,e₂]

theorem fourGates_map (h : ProgramMap A B) (s z : A) :
    (h.f (fourGates s z).1,h.f (fourGates s z).2)=fourGates (h.f s) (h.f z) := by
  simp [fourGates,pNorm_map,wDen,wNum,wEdge,qValues,bareValues]

end RKResearch.Certified.MixedResidue.AAFour
end
