module
public import ERK12WidthEighteenGhostIngress
public import ERK12WidthEighteenTerminalArithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.WidthEighteen

open RKResearch Module Reverse
open scoped Matrix

noncomputable section

variable {K : Type*} [Field K] [CharZero K]

/-- The exact ordinary moments of X D(X) through degree five are
constant 1/42. The integer finite receipt is used, with all its
denominators explicitly transported to the coefficient field. -/
theorem unitSix_scalar_moments (k : Fin 6) :
    (∑ j : Fin 7, (unitSixCoeff j : K) / ((k.val+j.val+1 : ℕ) : K)) = (1 : K)/42 := by
  have ints : (∑ j : Fin 7, unitSixCoeff j * Int.ofNat (27720 / (k.val+j.val+1)))=660 := by
    simpa only [unitSixMomentInt,List.sum_ofFn] using unitSixMomentInt_paid k
  have casted := congrArg (Int.castRingHom K) ints
  simp only [map_sum,map_mul,Int.coe_castRingHom,Int.ofNat_eq_natCast,Int.cast_natCast,Int.cast_ofNat] at casted
  have scale (j : Fin 7) :
      (unitSixCoeff j : K) / ((k.val+j.val+1:ℕ):K) * 27720 =
        (unitSixCoeff j : K) * ((27720 / (k.val+j.val+1:ℕ):ℕ):K) := by
    let d : ℕ := k.val+j.val+1
    let n : ℕ := 27720/d
    have dn : (d:K)≠0 := Nat.cast_ne_zero.mpr (by dsimp [d]; omega)
    have forty : (d:K)*(n:K)=27720 := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat,d,n] using
        congrArg (Nat.cast : ℕ→K) (unitSixDen_divides k j)
    change (unitSixCoeff j:K)/(d:K)*27720=(unitSixCoeff j:K)*(n:K)
    rw [←forty,←mul_assoc,div_mul_cancel₀ _ dn]
  apply mul_right_cancel₀ (show (27720:K)≠0 by norm_num)
  rw [Finset.sum_mul]
  calc
    _ = 660 := (Finset.sum_congr rfl (fun j _=>scale j)).trans casted
    _ = (1/42:K)*27720 := by norm_num

variable {s : ℕ} {A : Matrix (Fin (s+1)) (Fin (s+1)) K} {b : Fin (s+1)→K}

abbrev unitSixModel (A : Matrix (Fin (s+1)) (Fin (s+1)) K) : Fin (s+1)→K :=
  coeffEval A 6 (fun j=> (unitSixCoeff j:K))

omit [CharZero K] in
/-- Actual clock evaluation, not merely a model variable with a name. -/
theorem unitSixModel_at (i : Fin (s+1)) :
    unitSixModel A i = let c := nodes A i
      c*(132*c^5-330*c^4+300*c^3-120*c^2+20*c-1) := by
  simp only [unitSixModel,coeffEval_apply,normTree_clockTree,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Fin.sum_univ_succ,Fin.val_succ,Fin.val_zero]
  norm_num [unitSixCoeff]
  ring

theorem paid_unitSixModel_probe (ho : HasOrder 12 A b) (k : Fin 6) :
    probe A b k.val (unitSixModel A)=1/42 := by
  change probe A b k.val (coeffEval A 6 (fun j=>(unitSixCoeff j:K)))=1/42
  rw [probe_coeffEval ho (by have := k.isLt; omega)]
  exact unitSix_scalar_moments k

omit [CharZero K] in
/-- A physical vector with support only at actual unit clocks has flat
ordinary probes, regardless of cancellations or the sign of b. -/
theorem probe_unit_clock_support {T : Fin (s+1)→K}
    (support : ∀ i,nodes A i≠1 → T i=0) (k : ℕ) :
    probe A b k T=row b T := by
  change row (fun i=>b i*(nodes A i)^k) T=row b T
  simp only [row_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  by_cases one : nodes A i=1
  · simp only [one,one_pow,mul_one]
  · rw [support i one,mul_zero,mul_zero]

/-- The normalized model of any actual grade-six marker supported
on unit-clock physical rows. The marker may use arbitrarily many such
rows, and no assumption is made about the sign of their weights.
This is the delayed-marker read as well as the literal terminal read. -/
theorem actual_unit_clock_marker_model (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    {T : Fin (s+1)→K} (paid : T∈treeSpace A 6)
    (support : ∀ i,nodes A i≠1 → T i=0) :
    T-(42*row b T) • unitSixModel A ∈ zeroSpace A 6 := by
  let f := unitSixModel A
  have hf : f∈treeSpace A 6 := coeffEval_mem_treeSpace _ _ _
  have c0 : nodes A 0=0 := by
    have a0 (j : Fin (s+1)) : A 0 j=0 := ha 0 j (Fin.zero_le j)
    simp [nodes,Matrix.mulVec,dotProduct,a0]
  have t0 : T 0=0 := support 0 (by rw [c0]; exact zero_ne_one)
  have f0 : f 0=0 := by
    dsimp only [f,unitSixModel]
    rw [coeffEval_origin ha]
    norm_num [unitSixCoeff]
  apply origin_paid_probes_pure ha ho (q:=6) (by decide) (by decide)
    ((treeSpace A 6).sub_mem paid ((treeSpace A 6).smul_mem _ hf))
  · simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,t0,f0,mul_zero,sub_zero]
  · intro k hk
    have test : probe A b k f = (1:K)/42 := paid_unitSixModel_probe ho ⟨k,hk⟩
    rw [map_sub,map_smul,probe_unit_clock_support support k,test,smul_eq_mul]
    field_simp; ring

/-- Nonzero ordinary mass allows the actual delayed marker to be
normalized to X D(X), with no reconstruction of a different tableau. -/
theorem actual_unit_clock_marker_normalized (ha : ∀ i j,i≤j → A i j=0) (ho : HasOrder 12 A b)
    {T : Fin (s+1)→K} (paid : T∈treeSpace A 6)
    (support : ∀ i,nodes A i≠1 → T i=0) (mass : row b T ≠ 0) :
    (42*row b T)⁻¹ • T-unitSixModel A ∈ zeroSpace A 6 := by
  let a : K := 42*row b T
  have nz : a≠0 := mul_ne_zero (by norm_num) mass
  have h : T-a • unitSixModel A ∈ zeroSpace A 6 :=
    actual_unit_clock_marker_model ha ho paid support
  have g := (zeroSpace A 6).smul_mem a⁻¹ h
  rwa [smul_sub,smul_smul,inv_mul_cancel₀ nz,one_smul] at g

variable {A18 : Matrix (Fin 18) (Fin 18) K} {b18 : Fin 18→K}

omit [CharZero K] in
/-- True F₅ terminal-zero property paid by its mixed product with the
literal live axis. No grade-six terminal-zero claim is implicit. -/
theorem live_grade_six_axis_kills_five (ho : HasOrder 12 A18 b18)
    {t : Fin 18} (live : b18 t≠0) (axis : coordinate (K:=K) t∈treeSpace A18 6)
    {v : Fin 18→K} (hv : v∈zeroSpace A18 5) :
    v t=0 := by
  have h : diag b18 v ∈ annih (treeSpace A18 6) :=
    paid_pure_weighted_image (m:=5) (n:=6) ho (by decide) (Submodule.mem_map_of_mem hv)
  have h' := mem_annih.mp h _ axis
  rw [row_coordinate,diag_apply] at h'
  exact (mul_eq_zero.mp h').resolve_left live

/-- Terminal F₆ vanishing is concluded only on an actually flat
one-rank step; the f₅=5,f₆=7 spill is not in the premise. -/
theorem live_grade_six_axis_kills_six_of_flat (ha : ∀ i j,i≤j → A18 i j=0)
    (ho : HasOrder 12 A18 b18)
    (flat : WidthPureRank A18 6≤WidthPureRank A18 5+1)
    {t : Fin 18} (live : b18 t≠0) (axis : coordinate (K:=K) t∈treeSpace A18 6)
    {v : Fin 18→K} (hv : v∈zeroSpace A18 6) :
    v t=0 := by
  have h := zeroSpace_clock_step_of_unit (A:=A18) (n:=5) flat
    (actual_flat_five_clock_escape ha ho flat)
  change zeroSpace A18 6=zeroSpace A18 5 ⊔ (zeroSpace A18 5).map (diag (nodes A18)) at h
  rw [h] at hv
  obtain ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hv
  simp only [Pi.add_apply,diag_apply,live_grade_six_axis_kills_five ho live axis hx,
    live_grade_six_axis_kills_five ho live axis hy,mul_zero,add_zero]

/-- First sharp terminal marker, still at the earned last live row
and not automatically at the last physical index. -/
structure ActualSharpTerminalModel (A : Matrix (Fin 18) (Fin 18) K) (b : Fin 18→K)
    (t : Fin 18) : Prop where
  terminal : LastActive b t
  clock : nodes A t=1
  axis : coordinate (K:=K) t∈treeSpace A 6
  model : coordinate (K:=K) t-(42*b t) • unitSixModel A ∈ zeroSpace A 6
  fiveZero : ∀ v∈zeroSpace A 5, v t=0

theorem actual_sharp_terminal_model (ha : ∀ i j,i≤j → A18 i j=0)
    (ho : HasOrder 12 A18 b18) (f6 : WidthPureRank A18 6=7) :
    ∃ t : Fin 18, ActualSharpTerminalModel A18 b18 t := by
  obtain ⟨t,term,_,clock,_,_,tail⟩ := exists_actual_great_six_terminal ha ho f6
  have axis := tail t le_rfl
  have unitSupport (i : Fin 18) (off : nodes A18 i≠1) : coordinate (K:=K) t i=0 := by
    have ne : i≠t := by
      rintro rfl
      exact off clock
    simp [coordinate,ne]
  have h := actual_unit_clock_marker_model ha ho axis unitSupport
  rw [row_coordinate] at h
  exact ⟨t,term,clock,axis,h,fun _ hv=>live_grade_six_axis_kills_five ho term.live axis hv⟩

#print axioms unitSix_scalar_moments
#print axioms actual_unit_clock_marker_model
#print axioms actual_unit_clock_marker_normalized
#print axioms live_grade_six_axis_kills_six_of_flat
#print axioms actual_sharp_terminal_model

end
end RKResearch.Certified.Graded.ERK12.WidthEighteen
end
