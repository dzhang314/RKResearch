module
public import ERK12NativeZeroReadSmallFlagProfile
public import ERK12NativeFixedOriginMonomialSwitch
public import ERK12NativeFixedJacobiPowerNormalization
public import ERK12NativeFixedJacobiPowerSwitch
import Mathlib.Tactic.NormNum

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12
open Polynomial CardinalPair
open scoped Classical
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Once the successor really pays a full-support linear
scalar flag, none of its possible weight profiles can have
arisen from a one-free model opening followed by an affine
old read. This proves all seven exact symbolic cases. -/
theorem fixed_one_free_opening_followed_by_small_flag_false
    (M : Finset K) (five : M.card=5)
    (model : ∀ x ∈ M,originalLobattoClockD x=0)
    {γ : K} (γM : γ ∈ M)
    {a : K} {z : K→K} (nz : ∀ x ∈ M,z x ≠ 0) (F : AnchoredDerivativeFamily M a z 1)
    {f P : K[X]} (fd : f.natDegree ≤ 5) (f0 : f.eval 0=0) (Pd : P.natDegree ≤ 1)
    (value : ∀ x ∈ M,(primitive f).eval x=z x)
    (reads : ∀ x ∈ M,x ≠ γ → f.eval x=z x*P.eval x) : False := by
  let D := fixedCompletionD (K:=K)
  let S := M.erase γ
  have card : S.card=4 := by dsimp only [S]; rw [Finset.card_erase_of_mem γM,five]
  have room : 2<S.card := by rw [card]; decide
  have sub : S⊆M := Finset.erase_subset _ _
  have roots (x : K) (xm : x ∈ M) : D.eval x=0 :=
    (fixed_completion_D_is_original_root x).mpr (model x xm)
  have off (x : K) (xm : x ∈ M) : x ≠ 0 ∧ x ≠ 1 := by
    have r := model x xm
    constructor
    · intro h; rw [h] at r; norm_num [originalLobattoClockD] at r
    · intro h; rw [h] at r; norm_num [originalLobattoClockD] at r
  have x0 (x : K) (xm : x ∈ M) : x ≠ 0 := (off x xm).1
  have openRead (x : K) (xs : x ∈ S) : f.eval x=z x*P.eval x :=
    reads x (Finset.mem_of_mem_erase xs) (Finset.ne_of_mem_erase xs)
  have small : 1 ≤ (1:ℕ) ∧ 1 ≤ (2:ℕ) := by decide
  by_cases h0 : (F.liftPoly ((X:K[X])^0)).coeff 4=0
  · have vanished (i : ℕ) (hi : i<1) : (F.liftPoly ((X:K[X])^i)).coeff 4=0 := by
      have hz : i=0 := by omega
      rwa [hz]
    obtain ⟨_,k,k0,j,jp,js,shape⟩ := zero_read_small_scalar_flag_profile five D
      fixed_completion_D_monic fixed_completion_D_degree roots small (fun x hx=>⟨x0 x hx,nz x hx⟩)
      F vanished
    by_cases start : j=1
    · subst j
      simp only [pow_one] at shape
      exact fixed_origin_monomial_affine_off_one_false M five roots x0 γM fd f0 Pd k0
        (fun x hx=>(value x hx).trans (shape x hx))
        (fun x hx neq=>by rw [reads x hx neq,shape x hx])
    · exact paid_monomial_degree_ge_two_affine_false M S five sub room x0 fd f0 Pd k0
        ⟨by omega,js⟩
        (fun x hx=>(value x hx).trans (shape x hx))
        (fun x hx=>by rw [openRead x hx,shape x (sub hx)])
  · obtain ⟨_,R,Rd,rReads,k,k0,e,ed,anchor⟩ := nonzero_read_small_scalar_flag_profile five D
      fixed_completion_D_monic fixed_completion_D_degree roots off
      (fun x xm=>fixed_completion_D_simple x (roots x xm))
      (fun x xm=>fixed_completion_Jacobi_read x (roots x xm)) small nz F 0 (by decide) h0
    obtain ⟨d,dd,poly⟩ := fixed_jacobi_small_flag_normalize five Rd k0 ed anchor
    have rewrite (x : K) (hx : x ∈ M) :
        (k*(x-1)^d)*z x=x^2*D.derivative.eval x := by
      have e := rReads x hx
      rw [poly] at e
      simpa only [eval_mul,eval_pow,eval_sub,eval_X,eval_C] using e
    exact fixed_jacobi_profile_affine_false M S five sub room roots off dd k0 rewrite fd f0 Pd value openRead

#print axioms fixed_one_free_opening_followed_by_small_flag_false
end
end RKResearch.Certified.Graded.ERK12
end
