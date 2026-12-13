module

public import RKCert.ReviewedNative.SDIRK8CleanOpeningArchiveNearZeroQuadraticDoubleClockFace
public import RKCert.ReviewedNative.FiniteBranchSeparation
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section

/-! The old characteristic-zero quadratic double directions suggest
a second integral shift. The stock shift is conditional on one
additional exact clock slot; it does not assume the next face splits. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
open Polynomial
open RKResearch.Certified.FiniteBranchSeparation (BoundedSeparation)

section Rescale

variable {K : Type*} [Field K]

private theorem split_two_taylor_slots (P : (K[X])[X]) :
    P = C (P.coeff 0) + C (P.coeff 1)*X + X^2*P.divX.divX := by
  calc
    _ = X*P.divX + C (P.coeff 0) := (X_mul_divX_add P).symm
    _ = X*(X*P.divX.divX + C (P.divX.coeff 0)) + C (P.coeff 0) :=
      congrArg (fun Q => X*Q + C (P.coeff 0)) (X_mul_divX_add P.divX).symm
    _ = _ := by rw [coeff_divX]; ring

/-- The next diagonal face of F(t,d+tZ). Its three scalars
are reads of the original F and its centred residue. -/
theorem quadratic_double_unramified_rescale (F : (K[X])[X]) (d : K)
    (dbl : (X : K[X])^2 ∣ (F.map (evalRingHom (0 : K))).taylor d)
    (extra : (F.eval (C d)).coeff 1 = 0) :
    ∃ G : (K[X])[X], F.comp (C (C d) + C (X : K[X])*X) = C ((X : K[X])^2)*G ∧
      G.map (evalRingHom (0 : K)) = C ((F.eval (C d)).coeff 2) +
        C ((F.derivative.eval (C d)).coeff 1)*X +
        C (((F.map (evalRingHom (0 : K))).taylor d).coeff 2)*X^2 := by
  let e := evalRingHom (0 : K)
  let H := F.taylor (C d)
  have Hmap : H.map e = (F.map e).taylor d := by
    change (F.taylor (C d)).map e = _
    rw [map_taylor,show e (C d) = d from eval_C]
  have Hzero (i : ℕ) (hi : i < 2) : (H.coeff i).coeff 0 = 0 := by
    have h := X_pow_dvd_iff.mp dbl i hi
    change ((F.map e).taylor d).coeff i = 0 at h
    rw [←Hmap,coeff_map] at h
    exact (coeff_zero_eq_eval_zero _).trans h
  have h₀ : H.coeff 0 = F.eval (C d) := taylor_coeff_zero _ _
  have h₁ : H.coeff 1 = F.derivative.eval (C d) := taylor_coeff_one _ _
  obtain ⟨p,hp⟩ : (X : K[X])^2 ∣ H.coeff 0 := X_pow_dvd_iff.mpr (by
    intro i hi
    have idx : i = 0 ∨ i = 1 := by omega
    rcases idx with rfl|rfl
    · exact Hzero 0 (by decide)
    · rw [h₀]
      exact extra)
  obtain ⟨q,hq⟩ : (X : K[X]) ∣ H.coeff 1 := X_dvd_iff.mpr (Hzero 1 (by decide))
  let v : (K[X])[X] := C (X : K[X])*X
  let T := H.divX.divX.comp v
  let G := C p + C q*X + X^2*T
  have form : H.comp v = C (H.coeff 0) + C (H.coeff 1)*v + v^2*T := by
    have h := congrArg (fun P : (K[X])[X] => P.comp v) (split_two_taylor_slots H)
    simpa only [add_comp,mul_comp,C_comp,X_comp,pow_comp,T] using h
  refine ⟨G,?_,?_⟩
  · have inner : (X + C (C d) : (K[X])[X]).comp v = C (C d) + v := by
      rw [add_comp,X_comp,C_comp,add_comm]
    change F.comp (C (C d) + v) = C ((X : K[X])^2)*G
    rw [←inner,←comp_assoc,←taylor_apply,show F.taylor (C d) = H from rfl,form,hp,hq]
    dsimp only [G,v]
    simp only [map_mul,map_pow]
    ring
  · have ep : e p = (F.eval (C d)).coeff 2 := by
      rw [←h₀,hp,show e p = p.coeff 0 from (coeff_zero_eq_eval_zero p).symm]
      exact (coeff_X_pow_mul p 2 0).symm
    have eq : e q = (F.derivative.eval (C d)).coeff 1 := by
      rw [←h₁,hq,show e q = q.coeff 0 from (coeff_zero_eq_eval_zero q).symm]
      exact (coeff_X_mul q 0).symm
    have mv : v.map e = 0 := by
      simp only [v,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,e,coe_evalRingHom,eval_X,
        C_0,zero_mul]
    have high : e (H.divX.divX.coeff 0) = ((F.map e).taylor d).coeff 2 := by
      rw [coeff_divX,coeff_divX,←Hmap,coeff_map]
    have mt : T.map e = C (((F.map e).taylor d).coeff 2) := by
      change (H.divX.divX.comp v).map e = _
      rw [Polynomial.map_comp,mv,comp_zero,←coeff_zero_eq_eval_zero,coeff_map,high]
    change G.map e = _
    simp only [G,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_C,
      Polynomial.map_X,ep,eq,mt]
    ring

end Rescale

variable {K : Type*} [Field K] [CharZero K]

/-- The extra zero required by the integral second shift is
literal diagonal coefficient four at the doubled seed of S. -/
theorem quadratic_double_slot_four_read (a b : K) (F : (K[X])[X])
    (chart : quadraticClockChart a b = C ((X : K[X])^3)*F) :
    ((archiveOppositeS (X : K[X]) (C (1+a))).eval (quadraticDoubleSeed b)).coeff 4 =
      (F.eval (C (quadraticDoubleOrdinate b))).coeff 1 := by
  let P := archiveOppositeS (X : K[X]) (C (1+a))
  let d := quadraticDoubleOrdinate b
  have h := congrArg (fun Q : (K[X])[X] => Q.eval (C d)) chart
  change (P.comp (C (C ((3+b)/2)) + C (X : K[X])*X)).eval (C d) =
    (C ((X : K[X])^3)*F).eval (C d) at h
  simp only [eval_comp,eval_add,eval_C,eval_mul,eval_X] at h
  change P.eval (quadraticDoubleSeed b) = (X : K[X])^3*F.eval (C d) at h
  change (P.eval (quadraticDoubleSeed b)).coeff 4 = (F.eval (C d)).coeff 1
  rw [h]
  exact coeff_X_pow_mul (F.eval (C d)) 3 1

/-- Reattach the actual unscaled clock and its diagonal factor.
The leading quadratic coefficient is nonzero by the separate
actual double-face theorem, not by a numerical next-face fit. -/
theorem quadratic_double_original_next_face (a b : K) (F : (K[X])[X])
    (chart : quadraticClockChart a b = C ((X : K[X])^3)*F)
    (dbl : (X : K[X])^2 ∣ (F.map (evalRingHom (0 : K))).taylor (quadraticDoubleOrdinate b))
    (slotFour : ((archiveOppositeS (X : K[X]) (C (1+a))).eval (quadraticDoubleSeed b)).coeff 4 = 0) :
    ∃ G : (K[X])[X],
      (archiveOppositeS (X : K[X]) (C (1+a))).comp
        (C (quadraticDoubleSeed b) + C ((X : K[X])^2)*X) = C ((X : K[X])^5)*G ∧
      G.map (evalRingHom (0 : K)) =
        C ((F.eval (C (quadraticDoubleOrdinate b))).coeff 2) +
        C ((F.derivative.eval (C (quadraticDoubleOrdinate b))).coeff 1)*X +
        C (((F.map (evalRingHom (0 : K))).taylor (quadraticDoubleOrdinate b)).coeff 2)*X^2 := by
  let d := quadraticDoubleOrdinate b
  let P := archiveOppositeS (X : K[X]) (C (1+a))
  let v : (K[X])[X] := C (C d) + C (X : K[X])*X
  have extra : (F.eval (C d)).coeff 1 = 0 :=
    (quadratic_double_slot_four_read a b F chart).symm.trans slotFour
  obtain ⟨G,step,face⟩ := quadratic_double_unramified_rescale F d dbl extra
  refine ⟨G,?_,face⟩
  have inner : (C (C ((3+b)/2)) + C (X : K[X])*X : (K[X])[X]).comp v =
      C (quadraticDoubleSeed b) + C ((X : K[X])^2)*X := by
    simp only [add_comp,mul_comp,C_comp,X_comp,v,d,quadraticDoubleSeed,map_add,map_mul,map_pow]
    ring
  have h := congrArg (fun Q : (K[X])[X] => Q.comp v) chart
  change (P.comp (C (C ((3+b)/2)) + C (X : K[X])*X)).comp v =
    (C ((X : K[X])^3)*F).comp v at h
  rw [comp_assoc,inner,mul_comp,C_comp] at h
  have step' : F.comp v = C ((X : K[X])^2)*G := step
  rw [step',←mul_assoc,←map_mul,←pow_add] at h
  exact h

omit [CharZero K] in
/-- Different paid scalar heads after the same prefix give exact
inner order k. Take k=2 for the two next directions, or k=1
when comparing an integral double lift to the simple direction. -/
theorem quadratic_distinct_shifted_heads (seed r₀ r₁ : K[X]) (k : ℕ) (y₀ y₁ : K)
    (different : y₀ ≠ y₁)
    (fit₀ : (X : K[X])^(k+1) ∣ r₀-(seed+X^k*C y₀))
    (fit₁ : (X : K[X])^(k+1) ∣ r₁-(seed+X^k*C y₁)) :
    BoundedSeparation k r₀ r₁ := by
  obtain ⟨q₀,h₀⟩ := fit₀
  obtain ⟨q₁,h₁⟩ := fit₁
  refine ⟨k,le_rfl,C (y₁-y₀) + X*(q₁-q₀),?_,?_⟩
  · rw [sub_eq_iff_eq_add'.mp h₀,sub_eq_iff_eq_add'.mp h₁,pow_succ,map_sub]
    ring
  · simp only [coeff_add,coeff_C_zero,coeff_X_mul_zero,add_zero]
    exact sub_ne_zero.mpr different.symm

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
