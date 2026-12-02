module

public import RKCert.ReviewedNative.QuadraticPairStage
public import RKCert.ReviewedNative.BlockStrictConjugation

@[expose] public section

/-! The evaluation and interpolation matrices are block diagonal. The
only nodal separations used by their inverse are within the same pair. -/
namespace RKResearch.Certified.QuadraticPairStage
open BlockStrictConjugation
open scoped Matrix

variable {S D R : Type*} [DecidableEq S] [DecidableEq D] [CommRing R]

def pairedMatrix (w : S→R) (p00 p01 p10 p11 : D→R) : Matrix (Slot S D) (Slot S D) R
  | .inl s => Pi.single (.inl s) (w s)
  | .inr (d,false) => Pi.single (.inr (d,false)) (p00 d)+Pi.single (.inr (d,true)) (p01 d)
  | .inr (d,true) => Pi.single (.inr (d,false)) (p10 d)+Pi.single (.inr (d,true)) (p11 d)

theorem paired_block (level : S⊕D→Nat) (w : S→R) (a b c e : D→R) :
    block (fun x=>level (component x)) (pairedMatrix w a b c e) := by
  intro i j ne
  rcases i with s|⟨d,k⟩ <;> rcases j with t|⟨g,l⟩
  · have hn : s≠t := fun q => ne (q ▸ rfl)
    simp [pairedMatrix,Ne.symm hn]
  · simp [pairedMatrix]
  · cases k <;> simp [pairedMatrix]
  · have hn : d≠g := fun q => ne (q ▸ rfl)
    cases k <;> cases l <;> simp [pairedMatrix,Ne.symm hn]

variable [Fintype S] [Fintype D]

theorem paired_action (w : S→R) (a b c e : D→R) (x : Slot S D→R) :
    pairedMatrix w a b c e *ᵥ x=
      fun i=>match i with
      | .inl s => w s*x (.inl s)
      | .inr (d,false) => a d*x (.inr (d,false))+b d*x (.inr (d,true))
      | .inr (d,true) => c d*x (.inr (d,false))+e d*x (.inr (d,true)) := by
  funext i
  rcases i with s|⟨d,k⟩
  · exact single_dotProduct _ _ _
  · cases k <;> simp only [Matrix.mulVec,pairedMatrix,add_dotProduct,single_dotProduct]

def evaluation (u v : D→R) : Matrix (Slot S D) (Slot S D) R :=
  pairedMatrix (fun _=>1) (fun _=>1) u (fun _=>1) v

omit [Fintype S] [Fintype D] in
theorem evaluation_block (level : S⊕D→Nat) (u v : D→R) :
    block (fun i=>level (component i)) (evaluation u v) := paired_block level _ _ _ _ _

theorem evaluation_action (u v : D→R) (x : Slot S D→R) :
    evaluation u v *ᵥ x=evalSlots u v x := by
  rw [evaluation,paired_action]
  funext i
  rcases i with s|⟨d,k⟩
  · exact one_mul _
  · cases k <;> simp [evalSlots]

variable {F : Type*} [Field F]

def interpolation (u v : D→F) : Matrix (Slot S D) (Slot S D) F :=
  pairedMatrix (fun _=>1) (fun d=>v d/(v d-u d)) (fun d=> -u d/(v d-u d))
    (fun d=> -1/(v d-u d)) (fun d=>1/(v d-u d))

omit [Fintype S] [Fintype D] in
theorem interpolation_block (level : S⊕D→Nat) (u v : D→F) :
    block (fun i=>level (component i)) (interpolation u v) := paired_block level _ _ _ _ _

theorem interpolation_action (u v : D→F) (x : Slot S D→F) :
    interpolation u v *ᵥ x=interpSlots u v x := by
  rw [interpolation,paired_action]
  funext i
  rcases i with s|⟨d,k⟩
  · exact one_mul _
  · cases k <;> rfl

end RKResearch.Certified.QuadraticPairStage
