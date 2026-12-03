module

public import RKCert.ReviewedNative.SDIRK8AcceleratedMiddleMasks

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight
open GradedPathHeight ShiftedWords Accelerated
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

structure Frame.MiddleReads (F : Frame A b g) (m : Fin 9) : Prop where
  ends : F.leftShift≠0 ∧ F.rightShift≠0 ∧ b (F.spine.node 7)≠0
  twice : nodes A (F.spine.node 2)-g=2*F.leftShift ∧ RearRead.rearShift A g (F.spine.node 6)=2*F.rightShift
  zeros : ∀p q r,Permitted m p q r → trace g F.leftShift F.rightShift (F.middleWord p q r)=0

/-- The scalar clocks refer to the fixed original physical spine.
Changing the admissible placement of the extra row changes only the
permitted masks, not those clocks. Thus these conditions hold jointly,
not merely for a separately selected list of scalar parameters. -/
theorem Frame.every_middle (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀i,A i i=g) (m : Fin 9) (ml : 3≤m.val) (mu : m.val≤5)
    (front : F.incoming≤m.val) (rear : m.val+F.outgoing≤8) : F.MiddleReads m := by
  obtain ⟨D,k,e,_,_,_,rest⟩:=F.interior_layout o lo nz hd m.val front rear
  have km : k=m:=Fin.ext e
  subst k
  have caps:=F.end_controls o lo nz hd ml mu D rest
  exact ⟨⟨caps.left_live,caps.right_live,caps.next_mass⟩,⟨caps.left_second,caps.right_second⟩,
    F.middle_word_zero o lo nz hd ml mu D rest⟩

/-- Exact path depth eight: the two-ended equations apply to every
attainable middle placement. If there is none then one true end height
is at least six and the opposite true end height is exactly one. -/
theorem two_ended_middle_or_terminal (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀i,A i i=g) (no : ∀i,¬Steps (edgeMatrix A g) b 9 i) :
    ∃ F : Frame A b g,
      (∀ m : Fin 9,3≤m.val → m.val≤5 → F.incoming≤m.val → m.val+F.outgoing≤8 → F.MiddleReads m) ∧
      ((6≤F.incoming ∧ F.outgoing=1) ∨ (6≤F.outgoing ∧ F.incoming=1) ∨
        ∃m : Fin 9,3≤m.val ∧ m.val≤5 ∧ F.incoming≤m.val ∧ m.val+F.outgoing≤8 ∧ F.MiddleReads m) := by
  obtain ⟨F⟩:=physical_frame o w lo g nz hd no
  have pass:=F.every_middle o lo nz hd
  have lim:=F.interior o lo nz hd
  obtain ⟨a,r⟩:=F.late_reduces_to_other_first o lo nz hd
  refine ⟨F,pass,?_⟩
  by_cases fa : 6≤F.incoming
  · exact Or.inl ⟨fa,a fa⟩
  by_cases fr : 6≤F.outgoing
  · exact Or.inr (Or.inl ⟨fr,r fr⟩)
  apply Or.inr ∘ Or.inr
  by_cases early : F.incoming≤3
  · exact ⟨3,by decide,by decide,early,by change 3+F.outgoing≤8;omega,
      pass 3 (by decide) (by decide) early (by change 3+F.outgoing≤8;omega)⟩
  · let m : Fin 9:=⟨F.incoming,by omega⟩
    have eq : m.val=F.incoming:=rfl
    exact ⟨m,by omega,by omega,by omega,by omega,pass m (by omega) (by omega) (by omega) (by omega)⟩

end RKResearch.Certified.Graded.DepthEight
