module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticW0I3IncidenceWidthFive
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! The stock graded h₁ and 2h₂ satisfy the exact centre relation.
The five paid V reads are mapped to time zero, not re-evaluated. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

open Polynomial
open VerticalHistorical (I38JetQuotient i38JetMk)
variable {K : Type*} [Field K] [CharZero K]

theorem quadratic_I3_graded_rear_at_centre (b d : K) (hb : b^2=3) (V : Fin 6→K)
    (fit : QuadraticSharedPowerFit d ((3+b)/2) V) :
    let h:=quadraticI3GradedRearCubic d V
    h 1+(3+b)*(2*h 2)=0 := by
  let v:=(3+b)/2
  let h:=quadraticI3GradedRearCubic d V
  obtain ⟨_,h1,h2⟩:=quadratic_I3_graded_cubic_read d v V fit
  have hclock : 2*v^2-6*v+3=0 := by
    dsimp only [v]
    linear_combination (1/2:K)*hb
  have hcentre : 3+b=2*v := by dsimp only [v]; ring
  change h 1+(3+b)*(2*h 2)=0
  calc
    _=d^3*(2*v*(v-2)*(2*v^2-6*v+3)) := by
      dsimp only [h]
      rw [h1,h2,hcentre]
      simp [archiveSignedCoefficients,archiveFeed,archiveBeta]
      ring
    _=0 := by rw [hclock,mul_zero,mul_zero]

theorem actual_quadratic_I3_centre_power_head (a b : K) (ha : a^2=2) (hb : b^2=3) (n : ℕ) :
    QuadraticSharedPowerFit (quadraticW0Den:K) ((3+b)/2)
      (quadraticW0I3IncidencePowerRead (n+1) (0:K) (a+b)) := by
  let m:=i38JetMk K 0
  let e : I38JetQuotient K 0→+*K :=
    AdjoinRoot.lift (RingHom.id K) (0:K) (show ((X:K[X])^1).eval₂ (RingHom.id K) 0=0 by simp)
  have ev (P : K[X]) : e (m P)=P.eval 0 := by
    dsimp only [m,e]
    rw [i38JetMk,AdjoinRoot.lift_mk,eval₂_id]
  let p:=quadraticW0I3IncidencePowerRead 1 (m X) (m (C (a+b)))
  let V:=quadraticW0I3IncidencePowerRead (n+1) (0:K) (a+b)
  let d : K[X]:=C (quadraticW0Den:K)
  let v:=quadraticJetCentre b (quadraticLiteralJet a b)
  have D : e (m d)=(quadraticW0Den:K) := by rw [ev]; exact eval_C
  have C0 : e (m v)=(3+b)/2 := by
    simp only [ev,v,quadraticJetCentre,eval_add,eval_C,eval_mul,eval_X,zero_mul,add_zero]
  have vp (j : Fin 6) : e (p j)=V j := by
    let w:=quadraticW0PaidRemainders j
    change e (quadraticTapeRead (m X) (m (C (a+b))) (quadraticTapePrefix 1 w))=
      quadraticTapeRead 0 (a+b) (quadraticTapePrefix (n+1) w)
    simp only [quadratic_tape_map,ev,eval_X,eval_C]
    exact (quadratic_tape_prefix_read_of_nil 0 (a+b) 1 w (by simp)).trans
      (quadratic_tape_prefix_read_of_nil 0 (a+b) (n+1) w (by simp)).symm
  have fit : QuadraticSharedPowerFit (m d) (m v) p :=
    actual_quadratic_W0_I3_incidence_power_fit 0 (Nat.zero_le 32) a b ha hb
  change QuadraticSharedPowerFit (quadraticW0Den:K) ((3+b)/2) V
  exact ⟨by simpa only [map_mul,vp,D,C0] using congrArg e fit.one,
    by simpa only [map_mul,map_pow,vp,D,C0] using congrArg e fit.two,
    by simpa only [map_mul,map_pow,vp,D,C0] using congrArg e fit.three,
    by simpa only [map_mul,map_pow,vp,D,C0] using congrArg e fit.four,
    by simpa only [map_mul,map_pow,vp,D,C0] using congrArg e fit.five,
    by simpa only [map_mul,map_pow,vp,D,C0] using congrArg e fit.six⟩

theorem actual_quadratic_I3_centre_rear_head_relation (a b : K) (ha : a^2=2) (hb : b^2=3) (n : ℕ) :
    let h:=quadraticI3GradedRearCubic (quadraticW0Den:K)
      (quadraticW0I3IncidencePowerRead (n+1) (0:K) (a+b))
    h 1+(3+b)*(2*h 2)=0 :=
  quadratic_I3_graded_rear_at_centre b (quadraticW0Den:K) hb _
    (actual_quadratic_I3_centre_power_head a b ha hb n)

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
