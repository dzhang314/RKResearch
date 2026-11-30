module

public import DonorTapeReplay
public import DonorPhysicalTransport

@[expose] public section

namespace ERKPhysical.Donor
open Cards ClockMesh NativeScalar Finset ERK11PrefixRank ERK11DonorSolve
open scoped Matrix
set_option maxRecDepth 7500
set_option maxHeartbeats 900000

private theorem series_range (n : Nat) (f : Nat→ℝ) :
    sumN n f=∑ j∈range n,f j := by
  induction n with
  | zero=>simp [sumN]
  | succ n ih=>rw [sumN,ih,Finset.sum_range_succ]

private theorem decodedInitial (t : Tape) (h : initialOK t=true)
    (i k : Nat) (hi:i < t.width) (hk:k ≤ t.width) :
    tFrame t 0 i k=(if k=t.width then rhsRaw i t.column else adjRaw i (t.column+1+k)) := by
  have gate := _root_.of_decide_eq_true (memberTrue (memberTrue h hi) (by omega : k < t.width+1))
  rw [tFrame,if_pos (And.intro hi hk)]
  by_cases he : k=t.width
  · have site : rhsRef i t.column=some (t.cell 0 i k) := by
      simpa only [initialRef,if_pos he] using gate
    rw [if_pos he]
    exact (rhsRepNative i t.column) _ site
  · have site : adjRef i (t.column+1+k)=some (t.cell 0 i k) := by
      simpa only [initialRef,if_neg he] using gate
    rw [if_neg he]
    exact (adjRepNative i (t.column+1+k)) _ site

theorem solvedFromTape (t : Tape) (j : Fin 17) (hj:j.val < 14)
    (hcol:t.column=j.val) (hclock:clock j=v (donorNode[j.val]!))
    (hI : initialOK t=true) (hP : pivotOK t=true) (hF : forwardOK t=true)
    (hB : backOK t=true) (hA : physicalOK t=true)
    (i : Nat) (hi:i < t.width) :
    (leftAdj i ᵥ* A) j=rightAdj i j := by
  have dim : t.width=14-(j.val+1) := by unfold Tape.width; rw [hcol]; omega
  have payout := storedAugmentedSolves t hP hF hB i hi
  have hz :
      (∑ k∈range t.width,tFrame t 0 i k*tSol t k)=tFrame t 0 i t.width := by
    simpa only [series_range] using payout
  have hr : tFrame t 0 i t.width=rightAdj i j := by
    rw [decodedInitial t hI i t.width hi (Nat.le_refl _),if_pos rfl,hcol,rhsEqNative i j hj hclock]
  have hp :
      (∑ k∈range t.width,tFrame t 0 i k*tSol t k)=
        ∑ k∈range (14-(j.val+1)),adjRaw i (j.val+1+k)*v ((idsA[j.val+1+k]!)[j.val]!) := by
    have he :
        (∑ k∈range t.width,tFrame t 0 i k*tSol t k)=
          ∑ k∈range t.width,adjRaw i (j.val+1+k)*v ((idsA[j.val+1+k]!)[j.val]!) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      have hn : k≠t.width := by omega
      have e : t.solution[k]! = (idsA[t.column+1+k]!)[t.column]! :=
        _root_.of_decide_eq_true (memberTrue hA hk')
      have q : tSol t k=v ((idsA[t.column+1+k]!)[t.column]!) := congrArg v e
      rw [decodedInitial t hI i k hi (Nat.le_of_lt hk'),if_neg hn,q,hcol]
    simpa only [dim] using he
  rw [strictSumNative i j hj,←hp,hz,hr]


#print axioms solvedFromTape
end ERKPhysical.Donor
