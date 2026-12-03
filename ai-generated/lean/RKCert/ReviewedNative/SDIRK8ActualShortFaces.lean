module

public import RKCert.ReviewedNative.SDIRK8ShortFaceNo1
public import RKCert.ReviewedNative.SDIRK8ShortFaceNo2

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.ShortFace
open GradedPathHeight ShiftedWords Accelerated FiveFlag CenteredRead
variable {K : Type*} [Field K] [CharZero K]

theorem ratios_not_one_two {g t u : K} (ng : g≠0) (m : rawM g t u=0)
    (f : localFlag false g t u=0) (h : localFlag true g u t=0) :
    t/g≠1 ∧ t/g≠2 := by
  have claim (a : K) (veto : rawM g (g*a) u=0 → localFlag false g (g*a) u=0 →
      localFlag true g u (g*a)=0 → False) : t/g≠a:=by
    intro eq
    have solve : g*a=t:=by rw [←eq,mul_div_cancel₀ _ ng]
    rw [solve] at veto
    exact veto m f h
  constructor
  · apply claim
    simpa only [mul_div_cancel₀ _ ng] using noFace1 g (u/g) ng
  · apply claim
    simpa only [mul_div_cancel₀ _ ng] using noFace2 g (u/g) ng

variable {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem short_at (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (long : Bool) (l : F.incoming≤(placement long).level.val)
    (r : (placement long).level.val+F.outgoing≤8) :
    let t:=if long then F.rightShift else F.leftShift
    t/g≠1 ∧ t/g≠2 := by
  have ends:=local_flags long g F.leftShift F.rightShift (attained_both F o lo ng hd long l r)
  have mid : 3≤(placement long).level.val ∧ (placement long).level.val≤5:=by cases long <;> decide
  have q:=(F.every_middle o lo ng hd _ mid.1 mid.2 l r).zeros false false false (by simp [Permitted])
  change rawM g F.leftShift F.rightShift=0 at q
  cases long
  · exact ratios_not_one_two ng q ends.1 ends.2
  · exact ratios_not_one_two ng ((flip_m g F.leftShift F.rightShift).trans q) ends.2 ends.1

/-- Both restrictions apply if both placements are attained. An
unrestricted long-side shift, a central placement, or a nine-edge
path does not satisfy either antecedent by assumption. -/
theorem physical_short_faces (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (g : K) (ng : g≠0) (hd : ∀i,A i i=g) (no : ∀i,¬Steps (edgeMatrix A g) b 9 i) :
    ∃ F : Frame A b g,
      (F.incoming≤3 → 3+F.outgoing≤8 → F.leftShift/g≠1 ∧ F.leftShift/g≠2) ∧
      (F.incoming≤5 → 5+F.outgoing≤8 → F.rightShift/g≠1 ∧ F.rightShift/g≠2) := by
  obtain ⟨F⟩:=physical_frame o w lo g ng hd no
  exact ⟨F,short_at F o lo ng hd false,short_at F o lo ng hd true⟩

end RKResearch.Certified.Graded.DepthEight.ShortFace
