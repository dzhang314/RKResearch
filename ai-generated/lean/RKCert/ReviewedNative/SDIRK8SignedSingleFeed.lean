module

public import RKCert.ReviewedNative.SDIRK8SignedTwinReads
public import RKCert.ReviewedNative.SDIRK8SignedCover

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open ShiftedWords GradedPathHeight GradedPathHeight.Profile
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}
variable {D : Profile (edgeMatrix A g) b 7}

/-- In a fixed seven-level cover with terminal and penultimate
singletons, every height-five stage feeding the penultimate stage
has the same reflected clock. Its own output weight is not used. -/
theorem fifth_feed_clock (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ l,A l l=g) {z u i : Fin s} (top : D.Alone 7 z) (six : D.Alone 6 u)
    (five : D.level i=5) (feed : edgeMatrix A g u i≠0) :
    rearShift A g i=2*rearShift A g u := by
  let M:=reverseStep A g
  let V:=reverseMark A g
  let f:=rearShift A g
  have all:=cover_full o width low nz hd D
  have term:=top_sink D all top.2.1
  have lone:=before_top_only o width low nz hd D all top six.2.1
  obtain ⟨hu,bu⟩:=neighbor_live o width low g nz hd term lone
  have atZ (w : Fin s→K) : V w z=0:=by
    change (1-g-nodes A z)*w z=0
    rw [(sink_data o width low g nz hd term).2,sub_self,zero_mul]
  have rd (w : Fin s→K) (off : w z=0) : M w i=edgeMatrix A g u i*w u:=by
    have inc (j : Fin s) (lt : D.level i < D.level j) (live : w j≠0) : j∈({u}:Finset (Fin s)):=by
      have up:=D.bound j (all j)
      by_cases last : D.level j=7
      · exact (live ((congrArg w (top.2.2 j (all j) last)).trans off)).elim
      · exact Finset.mem_singleton.mpr (six.2.2 j (all j) (by omega))
    simpa only [Finset.sum_singleton] using sum_tail_only D all _ inc
  have c:=congrFun (actual_signed_cubic o width low g nz hd) i
  change 2*M (V (V b)) i-M (M (V b)) i-f i*M (V b) i=0 at c
  rw [rd _ (atZ _),rd _ (strict_at_sink term g (hd _) _),rd _ (atZ _)] at c
  have dead : M (V b) u=0:=by rw [strict_at_neighbor lone g (hd _),atZ,mul_zero]
  rw [dead] at c
  change 2*(edgeMatrix A g u i*(f u*(f u*b u)))-edgeMatrix A g u i*0-
    f i*(edgeMatrix A g u i*(f u*b u))=0 at c
  change f i=2*f u
  have hs : f u≠0:=hu
  apply mul_right_cancel₀ (mul_ne_zero feed (mul_ne_zero hs bu))
  linear_combination -c

end RKResearch.Certified.Graded.RearRead
