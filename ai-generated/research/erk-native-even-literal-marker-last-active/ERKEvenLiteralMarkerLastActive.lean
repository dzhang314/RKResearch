module

public import RKCert.ReviewedNative.EndpointAdjoint
public import RKCert.ReviewedNative.GradedProducts
import Lean.Elab.Tactic.Omega

@[expose] public section

/-! # Any even measured room earns the original last-living marker -/
namespace RKResearch.Certified.Graded.Reverse

open RKResearch Module
open scoped Matrix Classical

noncomputable section

variable {K : Type*} [Field K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b : Fin s→K}

/-- At even order the genuine grade q-2 head pays on E_(q+1).
When the actual aligned low room saturates its size bound, its
weighted head belongs to the original reverse flag at q-3.
No support or nonzero-sign condition is needed. -/
theorem even_weighted_head_mem_paid_reverse
    (strict : ∀ i j,i≤j → A i j=0) {q : ℕ} (q3 : 3≤q)
    (ho : HasOrder (2*q) A b) (aligned : firstSeed A b=0)
    (room : s≤finrank K (treeSpace A (q+1))+(q-3))
    {w : Fin s→K} (head : w∈zeroSpace A (q-2)) :
    (fun i=>b i*w i)∈back A b (q-3) := by
  have ann := finrank_annih (treeSpace A (q+1))
  rw [Fintype.card_fin] at ann
  have lo := back_finrank strict ho (q-3) (by omega)
  rw [first_dim_zero aligned,zero_add] at lo
  have eq : back A b (q-3)=annih (treeSpace A (q+1)) := by
    apply Submodule.eq_of_le_of_finrank_le (back_annih ho (q+1) (q-3) (by omega))
    omega
  rw [eq]
  apply mem_annih.mpr
  intro v hv
  have hp : w*v∈zeroSpace A ((q-2)+(q+1)) :=
    zeroSpace_mul_treeSpace ho (by omega) head hv
  have pay : 0+((q-2)+(q+1))+1≤2*q := by omega
  have vanish := LinearMap.mem_ker.mp (probe_zeroSpace ho pay hp)
  simp only [probe,row_apply,dotProduct,pow_zero,mul_one,Pi.mul_apply] at vanish ⊢
  simpa only [mul_assoc] using vanish

/-- A unit-normalized original literal marker has exactly the physical
last living coordinate once the weighted head has the even-order paid
reverse bound. This theorem is over any field. A distinct floor or
trailing-row premise is still needed for physical lastness. -/
theorem even_literal_marker_is_last_active
    (strict : ∀ i j,i≤j → A i j=0) {q : ℕ} (q3 : 3≤q)
    (ho : HasOrder (2*q) A b) (aligned : firstSeed A b=0)
    (room : s≤finrank K (treeSpace A (q+1))+(q-3))
    {t : Fin s} {u w : Fin s→K} (raw : u∈(diag b).ker)
    (head : w∈zeroSpace A (q-2)) (P Q : K→K) (atOne : P 1=1)
    (marker : ∀ i,P (nodes A i)=coordinate (K:=K) t i+u i+Q (nodes A i)*w i) :
    LastActive b t := by
  classical
  obtain ⟨l,last⟩ := exists_lastActive ho (by omega)
  have paid := even_weighted_head_mem_paid_reverse strict q3 ho aligned room head
  have bw := mem_tailZero.mp (last.back_tail strict aligned (q-3) paid) l le_rfl
  have wz : w l=0 := (mul_eq_zero.mp bw).resolve_left last.live
  have bu := congrFun (LinearMap.mem_ker.mp raw) l
  change b l*u l=0 at bu
  have uz := (mul_eq_zero.mp bu).resolve_left last.live
  have e := marker l
  rw [last.node_eq_one strict aligned,atOne,uz,wz,mul_zero,add_zero,add_zero] at e
  have same : t=l := by
    by_contra off
    have cl : coordinate (K:=K) t l=0 := by simp [coordinate,Ne.symm off]
    rw [cl] at e
    exact one_ne_zero e
  simpa only [same] using last

#print axioms even_weighted_head_mem_paid_reverse
#print axioms even_literal_marker_is_last_active

end
end RKResearch.Certified.Graded.Reverse
end
