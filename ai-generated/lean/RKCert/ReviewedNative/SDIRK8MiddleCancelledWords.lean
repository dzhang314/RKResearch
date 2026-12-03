module

public import RKCert.ReviewedNative.GradedCentralLongPower
public import RKCert.ReviewedNative.GradedStrictPowerWord
public import RKCert.ReviewedNative.SDIRK8AllAttainableMiddleWords
public import RKCert.ReviewedNative.SDIRK8ThirdFrontiersLive

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.CentralPower
open GradedPathHeight GradedPathHeight.Words ShiftedWords Accelerated
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

def middleEntry (F : Frame A b g) := ((edgeMatrix A g)^2) (F.spine.node 5) (F.spine.node 3)

structure FourZeros (g t u : K) : Prop where
  front : Accelerated.oneRead g t (strictN g 5)=0
  rear : Accelerated.oneRead g u (strictN g 5)=0
  two : trace g t u (strictN g 2)=0
  three : trace g t u (strictN g 3)=0

/-- If both actual length-two contributions through the central carrier
cancel, the two original one-ended readings vanish alongside both
two-ended reads. The two individual path products may have either sign. -/
theorem cancelled_words (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀k,A k k=g) (D : Profile (edgeMatrix A g) b 8) (at4 : D.level F.extra=4)
    (lost : middleEntry F=0) : FourZeros g F.leftShift F.rightShift := by
  obtain ⟨m,e,_,rest⟩:=F.fibres D
  have eq : m=(4:Fin 9):=Fin.ext (e.symm.trans at4)
  subst m
  have z:=rest 3 (by decide)
  have q:=rest 5 (by decide)
  have budget:=F.end_controls o lo ng hd (by decide) (by decide) D rest
  change ((edgeMatrix A g)^2) (F.spine.node 5) (F.spine.node 3)=0 at lost
  constructor
  · rw [front_five o,D.central_long_front z q _ budget.front,lost,zero_mul,mul_zero]
  · rw [rear_five o,D.central_long_rear z q _ budget.rear,lost,zero_mul,mul_zero]
  · rw [trace_two o,D.central_window z q budget.rear budget.front,lost,zero_mul,mul_zero]
  · exact F.middle_word_zero o lo ng hd (by decide) (by decide) D rest false false false (by simp [Permitted])

theorem two_live_iff_entry (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀k,A k k=g) (D : Profile (edgeMatrix A g) b 8) (at4 : D.level F.extra=4) :
    trace g F.leftShift F.rightShift (strictN g 2)≠0 ↔ middleEntry F≠0 := by
  obtain ⟨m,e,_,rest⟩:=F.fibres D
  have eq : m=(4:Fin 9):=Fin.ext (e.symm.trans at4)
  subst m
  have ends:=F.end_controls o lo ng hd (by decide) (by decide) D rest
  obtain ⟨u,v⟩:=LostHead.central_live F o lo ng hd D at4
  rw [trace_two o,D.central_window (rest 3 (by decide)) (rest 5 (by decide)) ends.rear ends.front]
  exact ⟨fun nz e=>nz (by change ((edgeMatrix A g)^2) (F.spine.node 5) (F.spine.node 3)=0 at e;rw [e,zero_mul,mul_zero]),
    fun n=>mul_ne_zero v (mul_ne_zero n u)⟩

end RKResearch.Certified.Graded.DepthEight.CentralPower
