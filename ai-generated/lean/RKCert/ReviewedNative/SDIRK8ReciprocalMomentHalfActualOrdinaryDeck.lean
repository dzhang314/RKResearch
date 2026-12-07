module

public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentDirectOrdinaryIncidence
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentHalfOrdinaryDeck
public import RKCert.ReviewedNative.SDIRK8ReciprocalMomentValuationCore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Apply the tiny half-residue determinant obstruction to literal
original clock values and the same valuation place. The first two
clocks follow from the paid actual opening and its doubled shift. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
open DelayedRatio CubicReads

private theorem residue_value_live {R : Type*} [Field R] (hp : (1031:R)=0)
    (n k q : R) (e : n*k=1+1031*q) : n≠0 := by
  intro h
  rw [h,zero_mul,hp,zero_mul,add_zero] at e
  exact zero_ne_one e

variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K} {g : K}

theorem actual_half_ordinary_deck_impossible (F : Frame A b g) (o : HasOrder 8 A b)
    (lo : A.IsLowerTriangular) (ng : g≠0) (hd : ∀i,A i i=g)
    (clean : beta (F.t/g)=0) (sourceOnly : ∀i,i≠F.spine.node 0→D2 A i=0)
    (opposite : beta (F.u/g)≠0) (T : ValuationSubring K) (x U V A3 A4 A5 A6 : T)
    (hx : (x:K)*g=1) (uvalue : (U:K)=F.t/g) (vvalue : (V:K)=F.u/g)
    (small : IsLocalRing.residue T x=0) (hp : (1031:IsLocalRing.ResidueField T)=0)
    (orientation : IsLocalRing.residue T U=559) (center : 2*IsLocalRing.residue T V=1)
    (z3 : (A3:K)=(x:K)*physicalSixClocks F 2) (z4 : (A4:K)=(x:K)*physicalSixClocks F 3)
    (z5 : (A5:K)=(x:K)*physicalSixClocks F 4) (z6 : (A6:K)=(x:K)*physicalSixClocks F 5)
    (r3 : IsLocalRing.residue T A3=1 ∨ IsLocalRing.residue T A3=2)
    (r4 : IsLocalRing.residue T A4≠0)
    (r5 : IsLocalRing.residue T A5= -1) (r6 : IsLocalRing.residue T A6= -1) : False := by
  let ρ:=IsLocalRing.residue T
  let d : Fin 6→T:=![1+U,1+2*U,A3,A4,A5,A6]
  let r : Fin 6→IsLocalRing.ResidueField T:=fun i=>ρ (d i)
  have Ug : (U:K)*g=F.t:=by rw [uvalue,div_mul_cancel₀ _ ng]
  have xT : (x:K)*F.t=(U:K):=by
    rw [←Ug]
    calc
      _=(U:K)*((x:K)*g):=by ring
      _=_:=by rw [hx,mul_one]
  have p1 : ((1+U:T):K)=(x:K)*physicalSixClocks F 0:=by
    change (1:K)+(U:K)=(x:K)*nodes A (F.spine.node 1)
    unfold Frame.t at xT
    linear_combination -xT-hx
  have p2 : ((1+2*U:T):K)=(x:K)*physicalSixClocks F 1:=by
    change (1:K)+2*(U:K)=(x:K)*nodes A (F.spine.node 2)
    have f:=(F.ends o lo ng hd).front_clock
    linear_combination -(x:K)*f-2*xT-hx
  have actual (j : Fin 6) : (d j:K)=(x:K)*physicalSixClocks F j := by
    fin_cases j
    · exact p1
    · exact p2
    · exact z3
    · exact z4
    · exact z5
    · exact z6
  have vK : ordinaryDeckMinor (T.subtype x) (T.subtype U) (T.subtype V) (fun j=>T.subtype (d j))=0:=by
    change ordinaryDeckMinor (x:K) (U:K) (V:K) (fun j=>(d j:K))=0
    rw [uvalue,vvalue]
    exact actual_direct_ordinary_deck_minor F o lo ng hd clean sourceOnly opposite (x:K)
      (fun j=>(d j:K)) hx actual
  have van:=ordinary_deck_reduction_zero T.subtype ρ (fun _ _ h=>Subtype.ext h) x U V d vK
  change ordinaryDeckMinor (ρ x) (ρ U) (ρ V) r=0 at van
  rw [small] at van
  have first : r 0=1+ρ U:=by
    change ρ (1+U)=_
    rw [map_add,map_one]
  have second : r 1=1+2*ρ U:=by
    change ρ (1+2*U)=_
    rw [map_add,map_one,map_mul,map_ofNat]
  have third : r 2=1 ∨ r 2=2:=r3
  have last : r 5= -1:=r6
  have allLive (i : Fin 6) : r i≠0:=by
    fin_cases i
    · change r 0≠0
      exact residue_value_live hp (r 0) 753 409 (by rw [first,orientation];norm_num)
    · change r 1≠0
      exact residue_value_live hp (r 1) 949 1030 (by rw [second,orientation];norm_num)
    · change r 2≠0
      rcases third with h|h
      · rw [h];exact one_ne_zero
      · rw [h]
        exact residue_value_live hp 2 516 1 (by norm_num)
    · exact r4
    · change ρ A5≠0
      rw [r5]
      exact neg_ne_zero.mpr one_ne_zero
    · change ρ A6≠0
      rw [r6]
      exact neg_ne_zero.mpr one_ne_zero
  exact half_ordinary_deck_ne (ρ U) (ρ V) r hp orientation center first second third last allLive van

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.Moment
