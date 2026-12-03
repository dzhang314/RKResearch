module

public import RKCert.ReviewedNative.SDIRK8SignedSecondSeparation
public import RKCert.ReviewedNative.SDIRK8DepthEightNoSecond

@[expose] public section
namespace RKResearch.Certified.Graded
open GradedPathHeight ShiftedWords
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem RearRead.single_rear_second {H : ℕ} (o : HasOrder 8 A b) (w : s≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀k,A k k=g)
    (D : Profile (edgeMatrix A g) b (H+2)) {z u i j}
    (last : D.Alone (H+2) z) (prev : D.Alone (H+1) u) (hi : D.level i=H) (hj : D.level j=H)
    (wi : Steps (edgeMatrix A g) b 2 i) (wj : Steps (edgeMatrix A g) b 2 j) : i=j := by
  have all:=cover_full o w lo nz hd D
  exact two_receivers_separate o w lo nz hd (top_sink D all last.2.1)
    (before_top_only o w lo nz hd D all last prev.2.1)
    (true_two_receivers D all last prev hi wi) (true_two_receivers D all last prev hj wj)

namespace DepthEight.Frame

theorem outgoing_ne_two (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀k,A k k=g) : F.outgoing≠2 := by
  intro hr
  let D:=of_no_longer (H:=8) F.noNine
  obtain ⟨k,lev,p,rest⟩:=F.fibres D
  have ex : D.level F.extra=6:=by change 8-F.outgoing=6;omega
  have eq : k.val=6:=lev.symm.trans ex
  have ma : (8 : Fin 9)≠k:=by intro e;have l:=congrArg Fin.val e;change 8=k.val at l;omega
  have pr : (7 : Fin 9)≠k:=by intro e;have l:=congrArg Fin.val e;change 7=k.val at l;omega
  have wx := outgoing_attained (H:=8) F.noNine (F.live F.extra)
  change Steps (edgeMatrix A g) b F.outgoing F.extra at wx
  rw [hr] at wx
  have wy := outgoing_attained (H:=8) F.noNine (F.live (F.spine.node k))
  rw [F.spine.rear,eq] at wy
  exact p.ne (RearRead.single_rear_second (H:=6) o F.width.le lo nz hd D (rest 8 ma) (rest 7 pr)
    ex (p.right.2.trans eq) wx wy)

theorem late_reduces_to_other_first (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀k,A k k=g) :
    (6≤F.incoming → F.outgoing=1) ∧ (6≤F.outgoing → F.incoming=1) := by
  have live:=F.interior o lo nz hd
  have na:=F.incoming_ne_two o lo nz hd
  have nr:=F.outgoing_ne_two o lo nz hd
  omega

/-- Apart from a true first split at one end, either height four is a
realizable central doubleton cover, or all physical rows lie on
some eight-edge walk and the complementary doubled heights are 3 and 5.
A central cover does not assert both true heights are four. -/
theorem central_or_rigid (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀k,A k k=g) :
    F.incoming=1 ∨ F.outgoing=1 ∨
    (∃ D : Profile (edgeMatrix A g) b 8,D.PairAt 4 F.extra (F.spine.node 4) ∧
      ∀t : Fin 9,t≠4 → D.Alone t.val (F.spine.node t)) ∨
    ((F.incoming=3 ∧ F.outgoing=5 ∨ F.incoming=5 ∧ F.outgoing=3) ∧
      ∀i,∃ k t,k+t=8 ∧ Arrives (edgeMatrix A g) k i ∧ Steps (edgeMatrix A g) b t i) := by
  have ab:=F.interior o lo nz hd
  have na:=F.incoming_ne_two o lo nz hd
  have nr:=F.outgoing_ne_two o lo nz hd
  by_cases a : F.incoming=1
  · exact Or.inl a
  by_cases r : F.outgoing=1
  · exact Or.inr (Or.inl r)
  apply Or.inr ∘ Or.inr
  by_cases middle : F.incoming≤4 ∧ 4+F.outgoing≤8
  · obtain ⟨D,k,eq,_,_,pair,others⟩:=F.interior_layout o lo nz hd 4 middle.1 middle.2
    have k4 : k=(4:Fin 9):=Fin.ext eq
    subst k
    exact Or.inl ⟨D,pair,others⟩
  · exact Or.inr ⟨by omega,F.all_rows_on_full_walk.mpr (by omega)⟩

end DepthEight.Frame
end RKResearch.Certified.Graded
