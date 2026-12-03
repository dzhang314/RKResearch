module

public import RKCert.ReviewedNative.SDIRK8NoEarliestDoubleAtTwo
public import RKCert.ReviewedNative.SDIRK8FirstGate1234
public import RKCert.ReviewedNative.SDIRK8FirstGate1235
public import RKCert.ReviewedNative.SDIRK8FirstGate1236
public import RKCert.ReviewedNative.SDIRK8FirstGate1245
public import RKCert.ReviewedNative.SDIRK8FirstGate1246
public import RKCert.ReviewedNative.SDIRK8FirstGate1256

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FirstFeedCircuit
open SmallProjectiveCubicCut IntegerPolyRootReplay IntegerPolyRootReplay.Packing PackedCuts ShiftedWords CubicReads GradedPathHeight GradedPathHeight.Profile
open RKCert.Portable.SDIRK8DepthSevenRealDiagonals
variable {K : Type*} [Field K] [CharZero K]

variable {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/-- A true width-ten order-eight tableau of active depth below eight whose
first interior height is singleton has a singleton at heights two and
three and a root of the single explicit degree-42 diagonal polynomial.
This gives necessary conditions, not an existence claim. -/
theorem single_first_degree42 (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ t,¬Steps (edgeMatrix A g) b 8 t)
    {j : Fin (s+1)} (head : (forwardProfile short).Alone 1 j) :
    (∃ i,(forwardProfile short).Alone 2 i) ∧ (∃ k,(forwardProfile short).Alone 3 k) ∧ eval d42 g=0 := by
  let D:=forwardProfile short
  have tall : L g≠0:=by
    intro ze
    obtain ⟨i,p⟩:=eight_at_tall_root o (by simpa only [Fintype.card_fin] using width) g ze
    exact short i p
  obtain ⟨m,e,lt,n1,sm,_,census⟩:=no_earliest_two o width low g nz hd short
  have n0 : m.val≠0:=by
    intro ma
    obtain ⟨i,k,ai,li,ak,lk,dif⟩:=sm
    exact dif (congrArg (nodes A) ((head.2.2 i ai (li.trans (by omega))).trans
      (head.2.2 k ak (lk.trans (by omega))).symm))
  have ltNat : m.val<e.val:=lt
  have ml:=m.isLt
  have el:=e.isLt
  have occ (r : ℕ) (cap : r<8) (notM : r≠m.val+1) (notE : r≠e.val+1) : ∃ k,D.Alone r k:=by
    apply D.one_census
    rw [census r cap]
    simp [occupants,notM,notE]
  obtain ⟨z,hz⟩:=occ 0 (by decide) (by omega) (by omega)
  obtain ⟨i,hi⟩:=occ 2 (by decide) (by omega) (by omega)
  have f:=first_feed_model o width low g nz hd short hz head hi
  refine ⟨⟨i,hi⟩,?_⟩
  have casesD : (m.val=2 ∧ e.val=3) ∨ (m.val=2 ∧ e.val=4) ∨ (m.val=2 ∧ e.val=5) ∨ (m.val=3 ∧ e.val=4) ∨ (m.val=3 ∧ e.val=5) ∨ (m.val=4 ∧ e.val=5) := by omega
  rcases casesD with ⟨hm,he⟩|⟨hm,he⟩|⟨hm,he⟩|⟨hm,he⟩|⟨hm,he⟩|⟨hm,he⟩
  · obtain ⟨c,hc⟩:=occ 5 (by decide) (by omega) (by omega)
    obtain ⟨d,hd'⟩:=occ 6 (by decide) (by omega) (by omega)
    have rows:=five_rows_at_cuts o g (forwardProfile short) (by decide : 1<2) (by decide : 2<5)
      (by decide : 5<6) head hi hc hd'
    have result:=heightGate1256 g _ _ _ _ nz tall rows f
    exact result.elim
  · obtain ⟨c,hc⟩:=occ 4 (by decide) (by omega) (by omega)
    obtain ⟨d,hd'⟩:=occ 6 (by decide) (by omega) (by omega)
    have rows:=five_rows_at_cuts o g (forwardProfile short) (by decide : 1<2) (by decide : 2<4)
      (by decide : 4<6) head hi hc hd'
    have result:=heightGate1246 g _ _ _ _ nz tall rows f
    exact result.elim
  · obtain ⟨c,hc⟩:=occ 4 (by decide) (by omega) (by omega)
    obtain ⟨d,hd'⟩:=occ 5 (by decide) (by omega) (by omega)
    have rows:=five_rows_at_cuts o g (forwardProfile short) (by decide : 1<2) (by decide : 2<4)
      (by decide : 4<5) head hi hc hd'
    have result:=heightGate1245 g _ _ _ _ nz tall rows f
    exact result.elim
  · obtain ⟨c,hc⟩:=occ 3 (by decide) (by omega) (by omega)
    obtain ⟨d,hd'⟩:=occ 6 (by decide) (by omega) (by omega)
    have rows:=five_rows_at_cuts o g (forwardProfile short) (by decide : 1<2) (by decide : 2<3)
      (by decide : 3<6) head hi hc hd'
    have result:=heightGate1236 g _ _ _ _ nz tall rows f
    exact ⟨⟨c,hc⟩,result⟩
  · obtain ⟨c,hc⟩:=occ 3 (by decide) (by omega) (by omega)
    obtain ⟨d,hd'⟩:=occ 5 (by decide) (by omega) (by omega)
    have rows:=five_rows_at_cuts o g (forwardProfile short) (by decide : 1<2) (by decide : 2<3)
      (by decide : 3<5) head hi hc hd'
    have result:=heightGate1235 g _ _ _ _ nz tall rows f
    exact ⟨⟨c,hc⟩,result⟩
  · obtain ⟨c,hc⟩:=occ 3 (by decide) (by omega) (by omega)
    obtain ⟨d,hd'⟩:=occ 4 (by decide) (by omega) (by omega)
    have rows:=five_rows_at_cuts o g (forwardProfile short) (by decide : 1<2) (by decide : 2<3)
      (by decide : 3<4) head hi hc hd'
    have result:=heightGate1234 g _ _ _ _ nz tall rows f
    exact ⟨⟨c,hc⟩,result⟩

end RKResearch.Certified.Graded.IntegralWord.FirstFeedCircuit
