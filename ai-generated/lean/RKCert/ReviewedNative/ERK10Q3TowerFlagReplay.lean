module

public import RKCert.ReviewedNative.SufficientGradedFlags
public import RKCert.ReviewedNative.ERK10Q3TowerFlagCore
public import RKCert.ReviewedNative.CubicQuadraticQuadraticReplay
public import RKResearch.ERK
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! Homogeneous integer graded flags for the literal degree-12 tableau.
Each band is certified by direct polynomial reproduction; it need not be
identified with a complete defect span or proved linearly independent. -/
namespace RKResearch.Certified.ERK10Q3TowerFlagReplay
open RKResearch Graded CubicQuadraticQuadraticReplay
open scoped Matrix BigOperators
set_option linter.unusedSectionVars false

section Sound
variable {R : Type*} [Field R] [CharZero R]
variable {P : Packet} {x y z : R}

theorem naturalDen (n : Nat) : ((n+1 : Nat) : R) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)

theorem aDen_ne (P : Packet) : (aDen P : R) ≠ 0 := naturalDen P.ad
theorem bDen_ne (P : Packet) : (bDen P : R) ≠ 0 := naturalDen P.bd
theorem cDen_ne (P : Packet) : (cDen P : R) ≠ 0 := naturalDen P.cd
theorem gDen_ne (P : Packet) (d : Nat) : (gDen P d : R) ≠ 0 := naturalDen (P.gd d)
theorem invDen_ne (P : Packet) : (invDen P : R) ≠ 0 := naturalDen P.badInvDen

theorem eval_sum {n : Nat} (f : Fin n → C12) :
    val x y z (csum f) = ∑ i, val x y z (f i) := by
  induction n with
  | zero => simp [csum]
  | succ n ih => simp only [csum,val_add,ih,Fin.sum_univ_succ]

theorem eval_pow (h : Roots P.red x y z) (u : C12) (n : Nat) :
    val x y z (power P.red u n) = (val x y z u)^n := by
  induction n with
  | zero => simp [power]
  | succ n ih => simp only [power,val_smul h,ih,pow_succ]

def ev (x y z : R) (v : V) : Fin 15 → R := fun i => val x y z (v i)
def A (P : Packet) (x y z : R) : Matrix (Fin 15) (Fin 15) R :=
  fun i j => val x y z (rawA P i j) / (aDen P : R)
def b (P : Packet) (x y z : R) : Fin 15 → R :=
  fun i => val x y z (rawB P i) / (bDen P : R)

theorem strict (P : Packet) (x y z : R) : ERK (A P x y z) := by
  intro i j hij
  simp [A,rawA,not_lt.mpr hij]

theorem ev_eq {u v : V} (h : eqV u v = true) : ev x y z u = ev x y z v := by
  funext i
  exact congrArg (val x y z) (of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i)))

theorem ev_scale (n : Nat) (u : V) :
    ev x y z (scale n u) = (n:R) • ev x y z u := by
  ext i
  simp [ev,scale,val_sc]

theorem ev_act (h : Roots P.red x y z) (v : V) :
    ev x y z (act P v) = (aDen P : R) • mat (A P x y z) (ev x y z v) := by
  ext i
  simp only [ev,act,eval_sum,val_smul h,mat_apply,Matrix.mulVec_apply_eq_sum,A,
    Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [aDen_ne (R:=R) P]

theorem ev_out (h : Roots P.red x y z) (v : V) :
    val x y z (out P v) = (bDen P : R) * row (b P x y z) (ev x y z v) := by
  simp only [out,eval_sum,val_smul h,row_apply,dotProduct,b,ev,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [bDen_ne (R:=R) P]

theorem ev_mulV (h : Roots P.red x y z) (v w : V) :
    ev x y z (mulV P v w) = ev x y z v * ev x y z w := by
  ext i
  simp only [ev,mulV,val_smul h,Pi.mul_apply]

theorem ev_subV (u v : V) : ev x y z (subV u v) = ev x y z u - ev x y z v := by
  ext i
  simp [ev,subV,val_add,val_sc,sub_eq_add_neg]

theorem ev_nodes (h : Roots P.red x y z) (cert : Receipts P) :
    ev x y z (node P) = (cDen P : R) • nodes (A P x y z) := by
  have he : ev x y z (scale (cDen P) (act P one)) =
      ev x y z (scale (aDen P) (node P)) := ev_eq cert.node
  rw [ev_scale,ev_scale,ev_act h] at he
  have j : ev x y z one = (1 : Fin 15 → R) := by ext i; simp [ev,one]
  rw [j,smul_comm] at he
  funext i
  apply mul_left_cancel₀ (aDen_ne (R:=R) P)
  have ee := congrFun he i
  simpa only [Pi.smul_apply,smul_eq_mul,mat_apply] using ee.symm

theorem ev_powC (h : Roots P.red x y z) (cert : Receipts P) (d : Nat) :
    ev x y z (powC P d) = (cDen P : R)^d • (nodes (A P x y z))^d := by
  ext i
  have he := congrFun (ev_nodes h cert) i
  simp only [ev,powC,eval_pow h,Pi.smul_apply,Pi.pow_apply,smul_eq_mul] at he ⊢
  rw [he,mul_pow]

def band (P : Packet) (x y z : R) (d : Nat) : Submodule R (Fin 15 → R) :=
  Submodule.span R (Set.range (fun i => ev x y z (gen P d i)))

omit [CharZero R] in
theorem unscale {L : Submodule R (Fin 15 → R)} {s : R} (hs : s ≠ 0)
    {v : Fin 15 → R} (hv : s • v ∈ L) : v ∈ L := by
  have t := L.smul_mem s⁻¹ hv
  rwa [smul_smul,inv_mul_cancel₀ hs,one_smul] at t

theorem combo_mem (h : Roots P.red x y z) (d : Nat) (v : V) :
    ev x y z (combo P d v) ∈ band P x y z d := by
  have hsum : ev x y z (combo P d v) =
      ∑ j : Fin (P.size d), (val x y z (v (pivot j.val))) • ev x y z (gen P d j) := by
    ext i
    simp only [ev,combo,eval_sum,val_smul h,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [hsum]
  apply Submodule.sum_mem
  intro i _
  exact (band P x y z d).smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)

theorem of_checkMember (h : Roots P.red x y z) {d : Nat} {v : V}
    (cert : checkMember P d v = true) : ev x y z v ∈ band P x y z d := by
  have he : ev x y z (scale (gDen P d) v) = ev x y z (combo P d v) := ev_eq cert
  rw [ev_scale] at he
  exact unscale (gDen_ne P d) (he.symm ▸ combo_mem h d v)

omit [CharZero R] in
theorem span_mul_mem {X Y : Set (Fin 15 → R)} {L : Submodule R (Fin 15 → R)}
    (h : ∀ a ∈ X, ∀ b ∈ Y, a*b∈L)
    {a b : Fin 15 → R} (ha : a∈Submodule.span R X) (hb : b∈Submodule.span R Y) :
    a*b∈L := by
  have H : ∀ w∈Y, a*w∈L := by
    intro w hw
    have hin : Submodule.span R X ≤ L.comap (LinearMap.mulLeft R w) := by
      apply Submodule.span_le.mpr
      intro v hv
      change w*v ∈ L
      rw [mul_comm]
      exact h v hv w hw
    have z := hin ha
    change w*a ∈ L at z
    simpa [mul_comm] using z
  have hin : Submodule.span R Y ≤ L.comap (LinearMap.mulLeft R a) := by
    apply Submodule.span_le.mpr
    exact H
  exact hin hb

theorem ev_primitive (h : Roots P.red x y z) (cert : Receipts P) (d : Nat) :
    ev x y z (primitive P d) =
    ((aDen P : R)*(cDen P : R)^(d+1)) •
      ((((d+1 : Nat) : R)) • mat (A P x y z) ((nodes (A P x y z))^d) -
       (nodes (A P x y z))^(d+1)) := by
  rw [primitive,ev_subV,ev_scale,ev_scale,ev_act h,ev_powC h cert,ev_powC h cert]
  simp only [map_smul,smul_smul,smul_sub,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  congr 1
  congr 1
  rw [pow_succ]
  ring

theorem scalar_from_check (h : Roots P.red x y z) (cert : Receipts P) (d : Nat) (hd : d<10) :
    (((d+1 : Nat) : R)) * row (b P x y z) ((nodes (A P x y z))^d) = 1 := by
  have ee := congrArg (val x y z) (of_decide_eq_true (cert.scalar d hd))
  simp only [val_sc,val_pack,Int.ofNat_eq_natCast,Int.cast_natCast,Int.cast_mul,Int.cast_pow,Nat.cast_mul,Nat.cast_pow,
    ev_out h,ev_powC h cert,map_smul,smul_eq_mul] at ee
  let k := (bDen P:R)*(cDen P:R)^d
  apply mul_left_cancel₀ (show k≠0 from mul_ne_zero (bDen_ne P) (pow_ne_zero _ (cDen_ne P)))
  calc
    _ = (((d+1 : Nat):R)) * ((bDen P:R)*
         ((cDen P:R)^d*row (b P x y z) ((nodes (A P x y z))^d))) := by dsimp [k]; ring
    _ = _ := by rw [ee,mul_one]

noncomputable def sufficient (h : Roots P.red x y z) (cert : Receipts P) :
    SufficientFlags 10 (A P x y z) (b P x y z) := by
  refine ⟨band P x y z,?_,?_,?_,?_,?_,?_⟩
  · intro d hd v hv
    have hin : band P x y z d ≤ (band P x y z (d+1)).comap (mat (A P x y z)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have he := of_checkMember h (cert.stepA d (by omega) i)
      rw [ev_act h] at he
      change mat (A P x y z) (ev x y z (gen P d i)) ∈ band P x y z (d+1)
      exact unscale (aDen_ne P) he
    exact hin hv
  · intro d hd v hv
    have hin : band P x y z d ≤ (band P x y z (d+1)).comap (diag (nodes (A P x y z))) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have he := of_checkMember h (cert.stepC d (by omega) i)
      rw [ev_mulV h,ev_nodes h cert] at he
      have hs : ((cDen P:R) • nodes (A P x y z)) * ev x y z (gen P d i) =
          (cDen P:R) • (nodes (A P x y z) * ev x y z (gen P d i)) := by
        ext j
        simp [mul_assoc]
      rw [hs] at he
      change nodes (A P x y z) * ev x y z (gen P d i) ∈ band P x y z (d+1)
      exact unscale (cDen_ne P) he
    exact hin hv
  · intro d e hd v w hv hw
    apply span_mul_mem _ hv hw
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    have he := of_checkMember h (cert.product d e hd i j)
    rwa [ev_mulV h] at he
  · intro d hd
    have he := of_checkMember h (cert.primitive d (by omega))
    rw [ev_primitive h cert] at he
    exact unscale (mul_ne_zero (aDen_ne P) (pow_ne_zero _ (cDen_ne P))) he
  · intro d hd v hv
    have hin : band P x y z d ≤ (row (b P x y z)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have he := congrArg (val x y z) (of_decide_eq_true (cert.silent d hd i))
      simp only [val_pack,Int.cast_zero,ev_out h] at he
      exact (mul_eq_zero.mp he).resolve_left (bDen_ne P)
    exact hin hv
  · intro d hd
    exact scalar_from_check h cert d hd

theorem order_ten (h : Roots P.red x y z) (cert : Receipts P) :
    HasOrder 10 (A P x y z) (b P x y z) := (sufficient h cert).hasOrder

theorem literal_bush_unit (h : Roots P.red x y z) (cert : Receipts P) :
    IsUnit ((11:R)*row (b P x y z) ((nodes (A P x y z))^10)-1) := by
  have ee := congrArg (val x y z) (of_decide_eq_true cert.bush)
  simp only [bushNumerator,val_smul h,val_add,val_sc,val_pack,ev_out h,ev_powC h cert,
    map_smul,smul_eq_mul,Int.cast_neg,Int.ofNat_eq_natCast,Int.cast_mul,Int.cast_pow,Nat.cast_mul,Nat.cast_pow,Int.cast_natCast,Int.cast_ofNat] at ee
  have hne : (11:R)*row (b P x y z) ((nodes (A P x y z))^10)-1 ≠ 0 := by
    intro hzero
    have hex : (11:R)*((bDen P:R)*((cDen P:R)^10*
         row (b P x y z) ((nodes (A P x y z))^10))) + -((bDen P:R)*(cDen P:R)^10) = 0 := by
      calc
        _ = ((bDen P:R)*(cDen P:R)^10)*((11:R)*row (b P x y z) ((nodes (A P x y z))^10)-1) := by ring
        _ = _ := by rw [hzero,mul_zero]
    rw [hex,zero_mul] at ee
    exact (mul_ne_zero (mul_ne_zero (bDen_ne P) (pow_ne_zero _ (cDen_ne P))) (invDen_ne P)) ee.symm
  exact isUnit_iff_ne_zero.mpr hne

theorem no_order_eleven (h : Roots P.red x y z) (cert : Receipts P) :
    ¬ HasOrder 11 (A P x y z) (b P x y z) := by
  intro H
  apply (literal_bush_unit h cert).ne_zero
  have e := H.hasQuadratureOrder 10 (by decide)
  change ((11:Nat):R) * (b P x y z ⬝ᵥ (nodes (A P x y z))^10) = 1 at e
  simpa only [row_apply,sub_eq_zero,Nat.cast_ofNat] using e
end Sound
end RKResearch.Certified.ERK10Q3TowerFlagReplay

#print axioms RKResearch.Certified.ERK10Q3TowerFlagReplay.order_ten
#print axioms RKResearch.Certified.ERK10Q3TowerFlagReplay.no_order_eleven
