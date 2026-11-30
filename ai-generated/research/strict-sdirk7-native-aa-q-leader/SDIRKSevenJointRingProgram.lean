module
public import SDIRKSevenFiniteFractionBridge
public import SDIRKSevenAAFourProgramFields

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open RKResearch.FiniteFreeResidueLift

noncomputable section

variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]
variable (ev : A→+*K) (red : A→+*B)

/-- Ring-only subprograms can execute on joint fractions structurally.
A true inverse must go through `JointFraction.invOf` separately. -/
structure JointRead where
  exact : K
  residue : B
  linked : JointFraction ev red exact residue

@[implicit_reducible] def jointOps : Arithmetic (JointRead ev red) where
  intCast := fun n=>⟨(n:K),(n:B),JointFraction.integer ev red n⟩
  add := fun a b=>⟨a.exact+b.exact,a.residue+b.residue,JointFraction.add ev red a.linked b.linked⟩
  mul := fun a b=>⟨a.exact*b.exact,a.residue*b.residue,JointFraction.mul ev red a.linked b.linked⟩
  neg := fun a=>⟨-a.exact,-a.residue,JointFraction.neg ev red a.linked⟩
  inv := fun _=>⟨(0:K),(0:B),by simpa using JointFraction.integer ev red 0⟩

def exactProgram : @ProgramMap (JointRead ev red) K (jointOps ev red) (ringArith K) := by
  letI : Arithmetic (JointRead ev red) := jointOps ev red
  letI : Arithmetic K := ringArith K
  exact ⟨JointRead.exact,fun _=>rfl,fun _ _=>rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl⟩

def residueProgram : @ProgramMap (JointRead ev red) B (jointOps ev red) (ringArith B) := by
  letI : Arithmetic (JointRead ev red) := jointOps ev red
  letI : Arithmetic B := ringArith B
  exact ⟨JointRead.residue,fun _=>rfl,fun _ _=>rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl⟩

end
end RKResearch.Certified.MixedResidue.AAFour
end
