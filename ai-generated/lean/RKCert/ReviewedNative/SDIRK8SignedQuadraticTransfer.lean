module

public import RKCert.ReviewedNative.GradedPhysicalWeightedAnnihilator
public import RKCert.ReviewedNative.SDIRK8SignedHeadIdentities
public import RKCert.ReviewedNative.SDIRK8CubicShiftedCoordinates

@[expose] public section
namespace RKResearch.Certified.Graded.RearRead
open CubicReads
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- Original weighted quadratic defect and actual signed quadratic
defect are proportional. The reading holds even on each zero weight. -/
theorem weighted_quadratic_line (o : HasOrder 8 A b) (width : s≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) {z : Fin s} (sink : Sink A z) :
    ∃ a : K,∀ i,b i*D2 A i=a*signedSecond A b i := by
  have q : signedSecond A b∈silentRows A 5:=by rw [←second_combo];exact (term_membership o).2.1
  have w:=weighted_silent o (by decide : 2+5+1≤8) (monomialStageDefect_mem A 1)
  have cap:=(rank_eight_silent o width low (fun j=>(hd j).trans_ne nz)).2.1
  have h:=sink_data o width low g nz hd sink
  have live:=(second_at_sink (b:=b) sink g (hd _) h.2).trans_ne (mul_ne_zero (pow_ne_zero _ nz) h.1)
  have eq:=proportional_at_site cap q w live
  exact ⟨_,fun i=>congrFun eq i⟩

end RKResearch.Certified.Graded.RearRead
