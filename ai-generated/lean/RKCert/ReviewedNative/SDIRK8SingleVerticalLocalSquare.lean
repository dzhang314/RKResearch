module

public import RKCert.ReviewedNative.SDIRK8LocalSquareBindings
public import RKCert.ReviewedNative.SDIRK8SingleVerticalOriginalFifth
import Mathlib.Tactic.FinCases

@[expose] public section

/-! Original necessity lives on the actual normalized 5×5 strict prefix,
with the same matrix expression in both orientations. Only the five actual
weights in that reverse prefix are inverted. -/
namespace RKResearch.Certified.Graded.FiveCoordinate.Local
open CausalFour FrontRead RearRead DepthNine GradedPathHeight ShiftedWords
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem original_local_laws (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (walk : ∃j,Steps (edgeMatrix A g) b 9 j) :
    ∃F : Frame A b g,F.Ends ∧
      (localMatrix g (F.frontChain.prefixMatrix 1) (fun i=>nodes A (firstFive F.spine.node i))).det=0 ∧
      ((F.t=g ∨ F.t=2*g) →
        (localMatrix g (F.rearChain.prefixMatrix b) (fun i=>1-nodes A (firstFive F.rearSites i))).det=0):=by
  obtain ⟨F,e,weights⟩:=Hybrid.PaidSextic.Fifth.five_original_weights o w lo ng hd walk
  obtain ⟨J,_,jf,jr⟩:=FiveCoordinate.actual_square_laws o w lo ng hd walk
  have same (i : Fin 10) : J.spine.node i=F.spine.node i:=Fin.ext ((J.index i).trans (F.index i).symm)
  have jt : J.t=F.t:=by unfold Frame.t;rw [same]
  rw [jt] at jr
  refine ⟨F,e,?_,?_⟩
  · have eq:=transport F.frontChain (mat A) (diag (nodes A)) g (1:Fin s→K) (nodes A)
      (fun _=>one_ne_zero) (FrontRead.mat_split A g) (fun _=>rfl)
    rw [←eq,ordinary_binding]
    exact jf _
  · intro side
    obtain ⟨h₅,h₆,h₇,h₈,h₉⟩:=weights side
    have live (i : Fin 5) : b (firstFive F.rearSites i)≠0:=by
      fin_cases i
      · exact h₉
      · exact h₈
      · exact h₇
      · exact h₆
      · exact h₅
    have eq:=transport F.rearChain (reverseStep A 0) (reverseMark A 0) g b (1-nodes A)
      live (signed_full A g) (signed_clock A)
    change (localMatrix g (F.rearChain.prefixMatrix b) (fun i=>(1-nodes A) (firstFive F.rearSites i))).det=0
    rw [←eq,signed_binding]
    exact jr side _

end RKResearch.Certified.Graded.FiveCoordinate.Local
