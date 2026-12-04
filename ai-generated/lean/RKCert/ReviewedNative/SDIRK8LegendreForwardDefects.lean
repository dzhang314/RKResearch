module

public import RKCert.ReviewedNative.SDIRK8LegendrePhysicalClocks
public import RKCert.ReviewedNative.SDIRK8OriginalLegendreDefectFactor

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre
open GradedPathHeight ShiftedWords CubicReads RearRead FrontRead DelayedRatio Opening Interpolation
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem forward_defects (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (e : F.Ends) :
    feed (F.t/g)≠0 ∧ ∀i,normalizedDefect A g (site F.spine.node i)=localDefect (F.t/g) i := by
  let P:=F.frontChain.window
  let v:=F.t/g
  have t : g*v=F.t:=by dsimp [v];field_simp
  have one : shift A g (F.spine.node 1)=F.t:=by change nodes A _-g*1=F.t;rw [mul_one];rfl
  have two : shift A g (F.spine.node 2)=2*F.t:=by change nodes A _-g*1=2*F.t;rw [mul_one];exact e.front_clock
  have head : rawHead (hop A g) (shift A g) 1 g F.t (F.spine.node 2)=0 := by
    rw [F.genuine_front_head]
    by_contra live
    have earlier:=e.front _ (F.alone 2).1 live
    rw [(F.alone 2).2.1] at earlier
    exact (by decide : ¬3≤(2:ℕ)) earlier
  have start:=(F.original_front_laws o lo ng hd e).seed
  have law:=weighted_opening P ng e.live_front one two start head
  have k:=feed_live e.live_front (one_ne_zero : (1:Fin s→K) (F.spine.node 2)≠0) law
  have rs:=three P g v (shift A g) (1:Fin s→K) (front_shift_zero F)
    (one.trans t.symm) (by rw [t];exact two) start (by rw [t];exact law)
  rw [Frame.original_front_defect] at rs
  let ds:=fun i : Fin 3=>D2 A (site F.spine.node i)
  have obtainValues:=normalized_three ng k (lam:=1) (fun _:Fin 3=>(1:K)) ds ds
    (fun _=>one_ne_zero) (fun _=>rfl) rs.1 rs.2.1 rs.2.2
  exact ⟨k,fun i=>by simpa only [normalizedDefect,ds,CubicReads.D2,one_mul] using obtainValues i⟩

end RKResearch.Certified.Graded.DepthNine.Legendre
