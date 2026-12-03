module

public import RKCert.ReviewedNative.SDIRK8DepthEightPhysicalFrame
public import RKCert.ReviewedNative.GradedOrderEightDistinctStrictRows

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight
open GradedPathHeight ShiftedWords
variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- Intermediate silent stages are included. Two distinct zero-level
stages would have the same entire strict row. -/
theorem pair_not_source {H : ℕ} (o : HasOrder 8 A b) (w : s≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀i,A i i=g)
    {D : Profile (edgeMatrix A g) b H} {i j} (p : D.PairAt 0 i j) : False := by
  have dead {v : Fin s} (a : D.active v) (h : D.level v=0) : edgeMatrix A g v=0:=by
    funext k
    change edgeMatrix A g v k=0
    by_contra hit
    have lt:=(D.raises v k a hit).2
    omega
  exact strict_rows_distinct o w lo g nz hd p.ne
    ((dead p.left.1 p.left.2).trans (dead p.right.1 p.right.2).symm)

theorem pair_not_sink {H : ℕ} (o : HasOrder 8 A b) (w : s≤10)
    (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀i,A i i=g)
    {D : Profile (edgeMatrix A g) b H} {i j} (p : D.PairAt H i j) : False := by
  have all:=RearRead.cover_full o w lo nz hd D
  exact p.ne (RearRead.sinks_unique o w lo g nz hd
    (RearRead.top_sink D all p.left.2) (RearRead.top_sink D all p.right.2))

namespace Frame
variable (F : Frame A b g)

theorem interior (o : HasOrder 8 A b) (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀i,A i i=g) :
    0<F.incoming ∧ 0<F.outgoing ∧ F.incoming+F.outgoing≤8 := by
  have range (D : Profile (edgeMatrix A g) b 8) : 0<D.level F.extra ∧ D.level F.extra<8:=by
    obtain ⟨k,lev,p,_⟩:=F.fibres D
    have notzero (z : k.val=0) : False:=by
      rw [z] at p
      exact pair_not_source o F.width.le lo nz hd p
    have notmax (z : k.val=8) : False:=by
      rw [z] at p
      exact pair_not_sink o F.width.le lo nz hd p
    rw [lev]
    exact ⟨Nat.pos_of_ne_zero notzero,lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) notmax⟩
  have f:=(range (forwardProfile (H:=8) F.noNine)).1
  have r:=(range (of_no_longer (H:=8) F.noNine)).2
  change 0<F.incoming at f
  change 8-F.outgoing<8 at r
  exact ⟨f,by omega,true_height_budget F.noNine (F.live F.extra)⟩

theorem interior_layout (o : HasOrder 8 A b) (lo : A.IsLowerTriangular) (nz : g≠0) (hd : ∀i,A i i=g)
    (m : ℕ) (loM : F.incoming≤m) (hiM : m+F.outgoing≤8) :
    ∃ (D : Profile (edgeMatrix A g) b 8) (k : Fin 9), k.val=m ∧ 0<m ∧ m<8 ∧
      D.PairAt m F.extra (F.spine.node k) ∧ ∀t : Fin 9,t≠k → D.Alone t.val (F.spine.node t) := by
  obtain ⟨D,hm⟩:=(F.possible_placements m).2 ⟨loM,hiM⟩
  obtain ⟨k,lev,p,rest⟩:=F.fibres D
  have eq:=lev.symm.trans hm
  have both:=F.interior o lo nz hd
  exact ⟨D,k,eq,by omega,by omega,eq ▸ p,rest⟩

end Frame
end RKResearch.Certified.Graded.DepthEight
