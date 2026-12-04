module

public import RKCert.ReviewedNative.SDIRK8FourthLocalCubicCalibration

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
open DelayedRatio Interpolation MidpointFour ShiftedWords CubicReads RearRead FrontRead GradedPathHeight
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem proper_front (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (f : Fit F) :
    let u:=F.t/g;let h:=shift A g (F.spine.node 3)/g
    (k₀ g u).eval h+f.co*(k₁ g u).eval h=0 := by
  let u:=F.t/g
  let i:=F.spine.node 3
  let h:=shift A g i/g
  have c : side false (g*(1+h))=nodes A i:=by
    change g*(1+(nodes A i-g*1)/g)=nodes A i
    field_simp [ng];ring
  have r:=Primitive.original_front F o lo ng hd
  have result:=calibrated_site false (d:=D2 A i) (a:=polynomial f.a (nodes A i)) (B:=f.co) (lam:=(1:K))
    r.1 ng (div_ne_zero (F.ends o lo ng hd).live_front ng) f.front_inputs.2 f.front_inputs.1
    one_ne_zero r.2 (show (1:K)*D2 A i=1*D2 A i from rfl)
    (by rw [c];exact f.stage i) (by rw [c];simpa only [one_mul,one_pow] using poly_fit (nodes A i) f.front)
  simpa only [one_mul,one_pow] using result

theorem proper_rear (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (f : Fit F) (weight : b (F.spine.node 6)≠0) :
    let v:=F.u/g;let h:=rearShift A g (F.spine.node 6)/g
    (k₀ g v).eval h+f.lam^2*f.co*(k₁ g v).eval h=0 := by
  let v:=F.u/g
  let i:=F.spine.node 6
  let h:=rearShift A g i/g
  have c : side true (g*(1+h))=nodes A i:=by
    change 1-g*(1+(1-g-nodes A i)/g)=nodes A i
    field_simp [ng];ring
  have r:=Primitive.original_rear F o lo ng hd
  exact calibrated_site true (d:=D2 A i) (a:=polynomial f.a (nodes A i)) (B:=f.co) (lam:=f.lam)
    r.1 ng (div_ne_zero (F.ends o lo ng hd).live_rear ng) f.rear_inputs.2 f.rear_inputs.1
    weight r.2 (f.signed i) (by rw [c];exact f.stage i) (by rw [c];exact poly_fit (nodes A i) f.rear)

/-- Rank-safe, collision-safe pair of proper fourth-cubic equations. The same
original spatial quadratic, coefficient, and nonzero transport multiplier
fit both endpoints. Neither opening-ratio separation nor a nonzero individual
fourth slope is required. -/
theorem original_pair (F : Frame A b g) (o : HasOrder 8 A b) (lo : A.IsLowerTriangular)
    (ng : g≠0) (hd : ∀i,A i i=g) (dirty : ∀i,monomialStageDefect A 1 i≠0) :
    ∃f:Fit F,
      ((k₀ g (F.t/g)).eval (shift A g (F.spine.node 3)/g)+
        f.co*(k₁ g (F.t/g)).eval (shift A g (F.spine.node 3)/g)=0) ∧
      (k₀ g (F.u/g)).eval (rearShift A g (F.spine.node 6)/g)+
        f.lam^2*f.co*(k₁ g (F.u/g)).eval (rearShift A g (F.spine.node 6)/g)=0 := by
  obtain ⟨f⟩:=has_fit F o lo ng hd dirty
  exact ⟨f,proper_front F o lo ng hd f,proper_rear F o lo ng hd f
    (original_fourth_reverse_weight F o lo ng hd (dirty _) (dirty _))⟩

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
