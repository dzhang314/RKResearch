module

public import RKCert.ReviewedNative.SDIRK8ForwardTwinReceiver
public import RKCert.ReviewedNative.GradedForwardTwinGraph
public import RKCert.ReviewedNative.SDIRK8TrueSecondHeight

import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.FrontRead
open ShiftedWords GradedPathHeight GradedPathHeight.Profile CubicReads
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

/-- In any true incoming-height profile, two distinct first-level clocks
and a singleton second height force one clock on every active
third-height receiver.  The source and the three selected early rows
need not have nonzero output weights. -/
theorem third_clock_mean {H : ℕ} (o : HasOrder 8 A b) (width : s+1≤10) (low : A.IsLowerTriangular)
    (g : K) (nz : g≠0) (hd : ∀ j,A j j=g) (short : ∀ j,¬Steps (edgeMatrix A g) b (H+1) j)
    {z u v k i : Fin (s+1)} (src : (forwardProfile short).Alone 0 z)
    (pair : (forwardProfile short).PairAt 1 u v) (dif : nodes A u≠nodes A v)
    (middle : (forwardProfile short).Alone 2 k) (ai : (forwardProfile short).active i)
    (li : (forwardProfile short).level i=3) : 2*(nodes A i-g)=3*(nodes A k-g) := by
  let D:=forwardProfile short
  let N:=edgeMatrix A g
  have arr {n : ℕ} {j : Fin (s+1)} (eq : D.level j=n) : Arrives N n j:=by
    rw [←eq]
    exact incoming_attained H j
  have W:=D.front_window src pair middle.1 middle.2.1
  have h0 : shift A g z=0:=by rw [←first_hop A g];exact W.at0 _
  have hu : shift A g u≠0:=by rw [shift_is_first_power];exact D.singleton_first_shift src pair.left.1 pair.left.2 (arr pair.left.2)
  have hv : shift A g v≠0:=by rw [shift_is_first_power];exact D.singleton_first_shift src pair.right.1 pair.right.2 (arr pair.right.2)
  have val (j : Fin (s+1)) : shift A g j=nodes A j-g:=by change nodes A j-g*1=_;rw [mul_one]
  have hne : shift A g u≠shift A g v:=by
    intro eq
    apply dif
    rw [val,val] at eq
    linear_combination eq
  have eq:=next_shift W o width low nz hd h0 hu hv hne
    (D.front_pair_feeds pair middle.1 middle.2.1 (arr middle.2.1))
    (D.previous_tap middle ai li (arr li)) (D.front_after_read src pair middle ai li)
  simpa only [val] using eq

end RKResearch.Certified.Graded.FrontRead
