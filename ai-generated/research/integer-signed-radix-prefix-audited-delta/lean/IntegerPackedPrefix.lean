module

public import RKCert.ReviewedNative.IntegerPolyPacking
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

@[expose] public section

/-! Signed radix prefix certificates. Higher coefficients may be
arbitrary: divisibility by B^m pays only the first m digits. The
explicit strict L1 bound excludes every hidden signed carry. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.Packing

theorem packed_prefix_zero (p : ZP) (B m : ℕ)
    (small : norm p<B) (packed : (B:ℤ)^m∣eval p (B:ℤ)) :
    ∀j<m,p.getD j 0=0 := by
  induction m generalizing p with
  | zero=>
    intro j h
    omega
  | succ m ih=>
    cases p with
    | nil=>
      intro j _
      rfl
    | cons a p=>
      change a.natAbs+norm p<B at small
      have tailSmall : norm p<B := by omega
      have headSmall : a.natAbs<B := by omega
      have Bne : (B:ℤ)≠0 := Int.ofNat_ne_zero.mpr (by omega)
      obtain ⟨w,hw⟩:=packed
      change a+(B:ℤ)*eval p (B:ℤ)=(B:ℤ)^(m+1)*w at hw
      have adiv : (B:ℤ)∣a := by
        refine ⟨(B:ℤ)^m*w-eval p (B:ℤ),?_⟩
        calc
          a=(a+(B:ℤ)*eval p (B:ℤ))-(B:ℤ)*eval p (B:ℤ) := by ring
          _=(B:ℤ)^(m+1)*w-(B:ℤ)*eval p (B:ℤ) := by rw [hw]
          _=_ := by rw [pow_succ]; ring
      have az : a=0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs adiv
        (by simpa only [Int.natAbs_natCast] using headSmall)
      have prod : (B:ℤ)*eval p (B:ℤ)=(B:ℤ)*((B:ℤ)^m*w) := by
        calc
          _=a+(B:ℤ)*eval p (B:ℤ) := by rw [az,zero_add]
          _=(B:ℤ)^(m+1)*w := hw
          _=_ := by rw [pow_succ]; ring
      have tail : (B:ℤ)^m∣eval p (B:ℤ) := ⟨w,mul_left_cancel₀ Bne prod⟩
      intro j hj
      cases j with
      | zero=>simpa only [List.getD_cons_zero] using az
      | succ j=>
        rw [List.getD_cons_succ]
        exact ih p tailSmall tail j (by omega)

private theorem add_getD (p q : ZP) (j : ℕ) :
    (IntegerPolyRootReplay.add p q).getD j 0=p.getD j 0+q.getD j 0 := by
  induction p generalizing q j with
  | nil=>simp [IntegerPolyRootReplay.add]
  | cons a p ih=>
    cases q with
    | nil=>simp [IntegerPolyRootReplay.add]
    | cons b q=>
      cases j with
      | zero=>rfl
      | succ j=>simpa only [IntegerPolyRootReplay.add,List.getD_cons_succ] using ih q j

private theorem scale_getD (a : ℤ) (p : ZP) (j : ℕ) :
    (IntegerPolyRootReplay.scale a p).getD j 0=a*p.getD j 0 := by
  simpa only [IntegerPolyRootReplay.scale,mul_zero] using
    (List.getD_map p (0:ℤ) (n:=j) (fun b=>a*b))

theorem sub_getD (p q : ZP) (j : ℕ) :
    (IntegerPolyRootReplay.sub p q).getD j 0=p.getD j 0-q.getD j 0 := by
  rw [IntegerPolyRootReplay.sub,add_getD,scale_getD]
  ring

/-- A congruence at one positive radix certifies a prefix, with
no assumption on the degree or the higher coefficients. -/
theorem packed_prefix_eq (p q : ZP) (B m : ℕ)
    (small : norm p+norm q<B)
    (packed : (B:ℤ)^m∣eval p (B:ℤ)-eval q (B:ℤ)) :
    ∀j<m,p.getD j 0=q.getD j 0 := by
  have hsmall : norm (IntegerPolyRootReplay.sub p q)<B := (norm_sub p q).trans_lt small
  have hp : (B:ℤ)^m∣eval (IntegerPolyRootReplay.sub p q) (B:ℤ) := by
    rwa [eval_sub]
  intro j hj
  have z:=packed_prefix_zero (IntegerPolyRootReplay.sub p q) B m hsmall hp j hj
  rw [sub_getD] at z
  exact sub_eq_zero.mp z

end RKResearch.Certified.IntegerPolyRootReplay.Packing
