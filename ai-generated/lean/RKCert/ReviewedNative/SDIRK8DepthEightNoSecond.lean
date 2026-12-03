module

public import RKCert.ReviewedNative.SDIRK8DepthEightInterior
public import RKCert.ReviewedNative.SDIRK8SecondFeedLocked

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight
open GradedPathHeight ShiftedWords
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem Frame.incoming_ne_two (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀i,A i i=g) : F.incoming≠2 := by
  cases s with
  | zero=>have c:=F.width;omega
  | succ n=>
    intro h
    let D:=forwardProfile (H:=8) F.noNine
    obtain ⟨k,lev,p,rest⟩:=F.fibres D
    have eq : k.val=2:=lev.symm.trans h
    have z : (0 : Fin 9)≠k:=by intro e;have l:=congrArg Fin.val e;change 0=k.val at l;omega
    have j : (1 : Fin 9)≠k:=by intro e;have l:=congrArg Fin.val e;change 1=k.val at l;omega
    exact p.ne (CubicReads.singleton_second_rows o F.width.le lo g nz hd F.noNine (rest 0 z)
      (rest 1 j) p.left.1 (p.left.2.trans eq) p.right.1 (p.right.2.trans eq))

/-- Only the true *incoming* doubled level is restricted. A cover with
a retimed stage is not ruled out merely for giving that stage level 2. -/
theorem incoming_layouts (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀i,A i i=g) (no : ∀i,¬Steps (edgeMatrix A g) b 9 i) :
    ∃ F : Frame A b g,F.incoming=1 ∨ F.incoming=3 ∨ F.incoming=4 ∨
      F.incoming=5 ∨ F.incoming=6 ∨ F.incoming=7 := by
  obtain ⟨F⟩:=physical_frame o w lo g nz hd no
  have ne:=F.incoming_ne_two o lo nz hd
  have limits:=F.interior o lo nz hd
  exact ⟨F,by omega⟩

end RKResearch.Certified.Graded.DepthEight
