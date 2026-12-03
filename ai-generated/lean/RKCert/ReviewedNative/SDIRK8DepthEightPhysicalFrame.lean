module

public import RKCert.ReviewedNative.GradedPathOneExtraInterval
public import RKCert.ReviewedNative.SDIRK8ActiveEightOriginal

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight
open GradedPathHeight ShiftedWords
variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- Built from the actual coefficients. The extra row is relative to the
chosen walk, not necessarily chronologically last or absent from all full
walks. -/
structure Frame (A : Matrix (Fin s) (Fin s) K) (b : Fin s→K) (g : K) where
  width : s=10
  noNine : ∀j,¬Steps (edgeMatrix A g) b 9 j
  live : ∀i,∃t,Steps (edgeMatrix A g) b t i
  spine : FullSpine (edgeMatrix A g) b 8
  chron : StrictMono spine.node
  taps : ∀t : Fin 8,A (spine.node t.succ) (spine.node t.castSucc)≠0
  extra : Fin s
  outside : spine.Extra extra

theorem physical_frame [CharZero K] (o : HasOrder 8 A b) (w : s≤10) (lo : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀i,A i i=g) (no : ∀j,¬Steps (edgeMatrix A g) b 9 j) :
    Nonempty (Frame A b g) := by
  have sat : s=10:=by
    have enough : 10≤(NonsingularActiveStageFloor.activeSet A b).card:=
      NonsingularActiveStageFloor.active_floor_field o lo (fun i=>(hd i).trans_ne nz) (by decide)
    have upper : (NonsingularActiveStageFloor.activeSet A b).card≤s:=by
      calc
        _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = _ := by simp
    omega
  obtain ⟨j,walk⟩:=IntegralWord.Delayed.BlindProducts.eight_shifted_steps o w lo g nz hd
  obtain ⟨P,_⟩:=full_spine (H:=8) no walk
  obtain ⟨x,off,_⟩:=P.unique_extra (by simpa only [Fintype.card_fin] using sat)
  have edges (r : Fin 8):=IntegralWord.Delayed.BlindProducts.original_forward_edge lo hd (P.edge r)
  exact ⟨⟨sat,no,RearRead.cover_full o w lo nz hd (forwardProfile (H:=8) no),P,
    Fin.strictMono_iff_lt_succ.mpr (fun r=>(edges r).1),fun r=>(edges r).2,x,off⟩⟩

namespace Frame
variable (F : Frame A b g)

noncomputable abbrev incoming := longestIncoming (edgeMatrix A g) 8 F.extra
noncomputable abbrev outgoing := longestOutgoing (edgeMatrix A g) b 8 F.extra

theorem possible_placements (m : ℕ) :
    (∃ D : Profile (edgeMatrix A g) b 8,D.level F.extra=m) ↔
      F.incoming≤m ∧ m+F.outgoing≤8 := F.outside.possible_extra_levels F.noNine F.live m

theorem all_rows_on_full_walk :
    (∀ i,∃ k t,k+t=8 ∧ Arrives (edgeMatrix A g) k i ∧ Steps (edgeMatrix A g) b t i) ↔
    F.incoming+F.outgoing=8 := F.outside.all_tight_iff F.noNine F.live

theorem fibres (D : Profile (edgeMatrix A g) b 8) :
    ∃ k : Fin 9,D.level F.extra=k.val ∧ D.PairAt k.val F.extra (F.spine.node k) ∧
      ∀t : Fin 9,t≠k → D.Alone t.val (F.spine.node t) :=
  F.outside.profile_fibres F.spine F.noNine F.live D

end Frame
end RKResearch.Certified.Graded.DepthEight
