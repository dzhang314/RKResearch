module

public import RKCert.ReviewedNative.SDIRK8OneTwoZeroScale

@[expose] public section
namespace RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
open ShiftedWords CubicReads RearRead FrontRead GradedPathHeight GradedPathHeight.Profile
variable {K : Type*} [Field K] [CharZero K] {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K}
variable {b : Fin (s+1)→K} {g : K}

/-- The two distinct physical height-one donor shifts are precisely the
two roots of X²−2gX−g²; no square root or ordering is required. -/
theorem first_two_donor_quadratic (o : HasOrder 8 A b) (w : s+1≤10) (low : A.IsLowerTriangular)
    (nz : g≠0) (hd : ∀ i,A i i=g) (short : ∀ i,¬Steps (edgeMatrix A g) b 8 i)
    {z u v k l : Fin (s+1)} (src : (forwardProfile short).Alone 0 z)
    (one : (forwardProfile short).PairAt 1 u v) (dOne : nodes A u≠nodes A v)
    (two : (forwardProfile short).PairAt 2 k l) (dTwo : nodes A k≠nodes A l)
    (tail : Fin 5→Fin (s+1)) (sing : ∀ j,(forwardProfile short).Alone (7-j.val) (tail j)) :
    let h:=shift A g
    Scale A g 0 ∧ D2 A z=g^2 ∧ D2 A u=0 ∧ D2 A v=0 ∧
      h u^2-2*g*h u-g^2=0 ∧ h v^2-2*g*h v-g^2=0 := by
  let D:=forwardProfile short
  let h:=shift A g
  have law:=first_two_zero_scale o w low nz hd short src one dOne two dTwo tail sing
  have arr {n : ℕ} {i : Fin (s+1)} (hi : D.level i=n) : Arrives (edgeMatrix A g) n i:=by
    rw [←hi];exact incoming_attained 7 i
  have W:=D.front_window src one two.left.1 two.left.2
  have h0 : h z=0:=by change shift A g z=0;rw [←first_hop];exact W.at0 _
  have hu : h u≠0:=by
    change shift A g u≠0
    rw [shift_is_first_power];exact D.singleton_first_shift src one.left.1 one.left.2 (arr one.left.2)
  have hv : h v≠0:=by
    change shift A g v≠0
    rw [shift_is_first_power];exact D.singleton_first_shift src one.right.1 one.right.2 (arr one.right.2)
  obtain ⟨zz,ua,va⟩:=window_scale W nz law h0 hu hv
  have eq {i : Fin (s+1)} (clean : D2 A i=0) (quiet : hop A g h i=0) :
      h i^2-2*g*h i-g^2=0:=by
    have f:=shifted_defect A g i
    change D2 A i=g^2+2*g*h i+2*hop A g h i-h i^2 at f
    rw [clean,quiet,mul_zero,add_zero] at f
    linear_combination f
  exact ⟨law,zz,ua,va,eq ua (by rw [W.left,h0,mul_zero]),eq va (by rw [W.right,h0,mul_zero])⟩

end RKResearch.Certified.Graded.IntegralWord.FiveFortyTwo
