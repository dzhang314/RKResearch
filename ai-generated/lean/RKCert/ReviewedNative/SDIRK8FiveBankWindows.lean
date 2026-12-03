module

public import RKCert.ReviewedNative.SDIRK8BilateralTrueOpening
public import RKCert.ReviewedNative.GradedDelayedBankPayment
public import RKCert.ReviewedNative.TwoSiteQuadraticMomentGate

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.Square
open GradedPathHeight GradedPathHeight.Profile ShiftedWords Bilateral
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K} {g : K}

abbrev early (F : Frame A b g) :=leftBank (edgeMatrix A g) (nodes A) b (nodes A F.five)
abbrev late (F : Frame A b g) :=rightBank (edgeMatrix A g) (nodes A) b (nodes A F.two)

theorem early_support (F : Frame A b g) {i : Fin (s+1)} (live : early F i≠0) :
    i=F.z ∨ i=F.u ∨ i=F.v ∨ i=F.two ∨ i=F.three := by
  obtain ⟨a,l⟩:=(delayed_banks F.D (nodes A) F.at2 F.at3 F.at4 F.at5).1 i live
  have e : F.D.level i=0 ∨ F.D.level i=1 ∨ F.D.level i=2 ∨ F.D.level i=3:=by omega
  rcases e with h|h|h|h
  · exact Or.inl (F.source.2.2 i a h)
  · rcases F.first.cover i a h with h|h <;> tauto
  · exact Or.inr (Or.inr (Or.inr (Or.inl (F.at2.2.2 i a h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (F.at3.2.2 i a h))))

theorem late_support (F : Frame A b g) (all : ∀ j,F.D.active j) {i : Fin (s+1)} (live : late F i≠0) :
    i=F.t ∨ i=F.p ∨ i=F.q ∨ i=F.five ∨ i=F.four := by
  have l:=(delayed_banks F.D (nodes A) F.at2 F.at3 F.at4 F.at5).2 i (all i) live
  have u:=F.D.bound i (all i)
  have e : F.D.level i=7 ∨ F.D.level i=6 ∨ F.D.level i=5 ∨ F.D.level i=4:=by omega
  rcases e with h|h|h|h
  · exact Or.inl (F.sink.2.2 i (all i) h)
  · rcases F.at6.cover i (all i) h with h|h <;> tauto
  · exact Or.inr (Or.inr (Or.inr (Or.inl (F.at5.2.2 i (all i) h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (F.at4.2.2 i (all i) h))))

end RKResearch.Certified.Graded.IntegralWord.Delayed.Square
