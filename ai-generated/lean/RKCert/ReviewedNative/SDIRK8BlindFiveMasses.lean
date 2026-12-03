module

public import RKCert.ReviewedNative.SDIRK8BlindTwoContacts
public import RKCert.ReviewedNative.SDIRK8BlindLateSquare
public import RKCert.ReviewedNative.FiveCardinalMomentGrid
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
open ShiftedWords GradedPathHeight GradedPathHeight.Profile Bilateral Phases CubicReads FrontRead
open RearRead TwoSiteSquare Square BlindMask FiveCardinal MomentWindow
open scoped Matrix BigOperators
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

abbrev stage (F : Frame A b g) := atSlot F.t F.p F.q F.five F.four
abbrev lateR (F : Frame A b g) := rcol A b g (nodes A F.two)
abbrev fiveSupport (F : Frame A b g) (v : Fin (s+1)→K) :=
  ∀ i,v i≠0 → i=F.t ∨ i=F.p ∨ i=F.q ∨ i=F.five ∨ i=F.four

omit [CharZero K] in
theorem sum_five (F : Frame A b g) (f : Fin (s+1)→K) (h : fiveSupport F f) :
    (∑ i,f i)=FiveCardinal.total (f ∘ stage F) := by
  let sites : Finset (Fin (s+1)):={F.t,F.five,F.four,F.p,F.q}
  have restricted : (∑ i∈sites,f i)=∑ i,f i:=by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ miss
    by_contra ne
    rcases h i ne with e|e|e|e|e <;> exact miss (by simp [sites,e])
  rw [←restricted]
  have ne {i j} (e : F.D.level i≠F.D.level j) : i≠j:=fun h=>e (congrArg F.D.level h)
  have d1 : F.t≠F.five ∧ F.t≠F.four ∧ F.t≠F.p ∧ F.t≠F.q ∧
      F.five≠F.four ∧ F.five≠F.p ∧ F.five≠F.q ∧ F.four≠F.p ∧ F.four≠F.q:=by
    repeat' constructor
    all_goals apply ne
    all_goals simp only [F.sink.2.1,F.at5.2.1,F.at4.2.1,F.at6.left.2,F.at6.right.2]
    all_goals decide
  obtain ⟨d01,d02,d03,d04,d12,d13,d14,d23,d24⟩:=d1
  simp [sites,FiveCardinal.total,stage,atSlot,d01,d02,d03,d04,d12,d13,d14,d23,d24,F.at6.ne,add_assoc]

theorem supports_three (F : Frame A b g) (o : HasOrder 8 A b) (w : s+1≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    (off : ∀ i,b i*D2 A i=0) :
    fiveSupport F (fun i=>b i*lateR F i) ∧ fiveSupport F (fun i=>b i*U F i) ∧
      fiveSupport F (fun i=>b i*(lateR F i)^2) := by
  have all:=cover_full o w lo nz hd F.D
  have r (i) (ne : lateR F i≠0) : i=F.t ∨ i=F.p ∨ i=F.q ∨ i=F.five ∨ i=F.four:=by
    apply late_support F all
    change (40320:K)^2 * late F i≠0 at ne
    exact right_ne_zero_of_mul ne
  obtain ⟨hu,hv,h2,h3⟩:=front_mask_zero F nz (blind_head F o w lo nz hd short off)
  have bz:=(source_Y_zero F o w lo nz hd short off).1
  refine ⟨fun i ne=>r i (right_ne_zero_of_mul ne),?_,?_⟩
  · intro i ne
    have a:=left_ne_zero_of_mul ne
    have d:=right_ne_zero_of_mul ne
    rcases frame_sites F (all i) with e|e|e|e|e|e|e|e|e|e
    · exact (a (e ▸ bz)).elim
    · exact (d (e ▸ hu)).elim
    · exact (d (e ▸ hv)).elim
    · exact (d (e ▸ h2)).elim
    · exact (d (e ▸ h3)).elim
    all_goals tauto
  · intro i ne
    apply r i
    intro z
    exact ne (by change b i*(lateR F i)^2=0; rw [z,zero_pow (by decide : 2≠0),mul_zero])

omit [CharZero K] in
theorem sample_original (F : Frame A b g) (f : Fin (s+1)→K) (supp : fiveSupport F f)
    (hs : rear A g F.t=0) (k : ℕ) :
    FiveCardinal.sample (f ∘ stage F) (sites (rear A g F.five) (rear A g F.four) (rear A g F.p) (rear A g F.q)) k=
      ∑ i,f i*rear A g i^k := by
  rw [sum_five F _ (fun i ne=>supp i (left_ne_zero_of_mul ne))]
  simp only [FiveCardinal.sample,FiveCardinal.total,sites,stage,atSlot,Function.comp_apply,hs]

end RKResearch.Certified.Graded.IntegralWord.Delayed.BlindProducts
