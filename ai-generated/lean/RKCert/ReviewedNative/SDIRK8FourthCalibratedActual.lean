module

public import RKCert.ReviewedNative.SDIRK8EqualOpeningParityActual
public import RKCert.ReviewedNative.SDIRK8LegendreIndividualWeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic

open RKResearch GradedPathHeight Interpolation DelayedRatio Opening
open ShiftedWords CubicReads RearRead MidpointFour
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

/-- A paid local cubic at each actual fourth coordinate. The rear
coefficient is the square of the signed scale times the front
coefficient. Both statements retain donor collisions. -/
theorem actual_shared_deflated_cubics (T : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (dirty : ∀i,monomialStageDefect A 1 i≠0) (same : T.u/g=T.t/g) (f : Fit T) :
    let v := T.t/g
    let h := shift A g (T.spine.node 3)/g
    let k := rearShift A g (T.spine.node 6)/g
    (k₀ g v).eval h+f.co*(k₁ g v).eval h=0 ∧
      (k₀ g v).eval k+f.lam^2*f.co*(k₁ g v).eval k=0 := by
  let v := T.t/g
  let i := T.spine.node 3
  let j := T.spine.node 6
  let h := shift A g i/g
  let k := rearShift A g j/g
  have p := actual_front_opening_guards T o lo ng hd dirty
  have front_clock : side false (g*(1+h))=nodes A i := by
    change g*(1+(nodes A i-g*1)/g)=nodes A i
    field_simp [ng]
    ring
  have rear_clock : side true (g*(1+k))=nodes A j := by
    change 1-g*(1+(1-g-nodes A j)/g)=nodes A j
    field_simp [ng]
    ring
  constructor
  · obtain ⟨r,live⟩ := Primitive.original_front T o lo ng hd
    have signed : (1:K)*D2 A i=1*D2 A i := rfl
    have stage : gauss (side false (g*(1+h)))=(D2 A i/g^2)*
        (polynomial f.a (nodes A i)+f.co*(D2 A i/g^2)) := by
      rw [front_clock]
      exact f.stage i
    have fit : polynomial (coefP false g v) (side false (g*(1+h)))=
        1*mass g v*polynomial f.a (nodes A i)+
          (1:K)^2*f.co*polynomial (coefD false g v) (side false (g*(1+h))) := by
      rw [front_clock,one_mul,one_pow,one_mul]
      exact poly_fit (nodes A i) f.front
    have c := calibrated_site false r ng p.u0 p.beta p.k one_ne_zero live signed stage fit
    simpa only [one_pow,one_mul] using c
  · obtain ⟨r,live⟩ := Primitive.original_rear T o lo ng hd
    rw [same] at r
    have w := normalized_output_weights_ne o T.width.le lo ng hd dirty j
    have stage : gauss (side true (g*(1+k)))=(D2 A j/g^2)*
        (polynomial f.a (nodes A j)+f.co*(D2 A j/g^2)) := by
      rw [rear_clock]
      exact f.stage j
    have rr := f.rear
    rw [same] at rr
    have fit : polynomial (coefP true g v) (side true (g*(1+k)))=
        f.lam*mass g v*polynomial f.a (nodes A j)+
          f.lam^2*f.co*polynomial (coefD true g v) (side true (g*(1+k))) := by
      rw [rear_clock]
      exact poly_fit (nodes A j) rr
    exact calibrated_site true r ng p.u0 p.beta p.k w live (f.signed j) stage fit

end RKResearch.Certified.Graded.DepthNine.Legendre.Donor.LocalCubic
