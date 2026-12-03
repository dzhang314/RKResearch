module

public import RKCert.ReviewedNative.MonicMomentDisplacement
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

@[expose] public section
/-! One exact affine parameter describes the nine pooled weights.
It is the unpaid eighth moment discrepancy, not a ninth order condition. -/
namespace RKResearch.Certified.MarkedQuadrature
open ScaledNodalQuadrature
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

def exceptSite {n : ℕ} (c : Fin (n+1)→K) (i : Fin (n+1)) :=
  List.ofFn (fun j=>c (i.succAbove j))

def corner {n : ℕ} (c : Fin (n+1)→K) (i : Fin (n+1)) :=
  prodAt 1 (c i) (exceptSite c i)

def offset {n : ℕ} (c : Fin (n+1)→K) (i : Fin (n+1)) :=
  read 1 (fun j=>(1:K)/((j+1:ℕ):K)) (exceptSite c i) 0

omit [CharZero K] in
theorem read_corner {n : ℕ} (w c : Fin (n+1)→K) (i : Fin (n+1)) :
    read 1 (MarkedQuadrature.moment w c) (exceptSite c i) 0=w i*corner c i := by
  rw [read_moments,Finset.sum_eq_single i]
  · simp [corner]
  · intro j _ apart
    obtain ⟨l,hl⟩:=Fin.exists_succAbove_eq apart
    have member : 1*c j ∈ exceptSite c i:=by
      rw [one_mul]
      exact List.mem_ofFn.mpr ⟨l,congrArg c hl⟩
    rw [prodAt_zero _ _ member,mul_zero]
  · simp

theorem Merged.mass_value {I : Type*} [Fintype I] {w h v c : I→K} (p : Merged w h v c)
    (j : ℕ) (hj : j≤7) : MarkedQuadrature.moment w c j=(1:K)/((j+1:ℕ):K) := by
  have paid:=p.mass j hj
  rw [moment_scale] at paid
  have weight : (ScaledNodalQuadrature.weight j:K)*((j+1:ℕ):K)=840:=by
    interval_cases j <;> norm_num [ScaledNodalQuadrature.weight]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (by omega : j+1≠0))).mpr
  apply mul_left_cancel₀ (show (840:K)≠0 by norm_num)
  rw [←mul_assoc,paid,weight,mul_one]

theorem Merged.nine_mass_offsets {w h v c : Fin 9→K} (p : Merged w h v c) :
    ∃theta : K,∀i,w i*corner c i=offset c i+theta := by
  refine ⟨MarkedQuadrature.moment w c 8-(1:K)/9,?_⟩
  intro i
  have sz : (exceptSite c i).length=8:=by simp [exceptSite]
  have eq:=read_top_displacement (f:=MarkedQuadrature.moment w c) (h:=fun j=>(1:K)/((j+1:ℕ):K))
    (exceptSite c i) 0 (fun j _ hi=>p.mass_value j (by omega))
  rw [read_corner,sz,zero_add] at eq
  change w i*corner c i-offset c i=MarkedQuadrature.moment w c 8-(1:K)/9 at eq
  rw [sub_eq_iff_eq_add.mp eq,add_comm (offset c i)]

end RKResearch.Certified.MarkedQuadrature
