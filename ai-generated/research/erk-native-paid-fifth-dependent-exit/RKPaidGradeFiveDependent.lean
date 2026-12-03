module

public import RKPaidGradeFiveLocalizedFrame
public import RKPaidReverseUnitQuadraticRows
public import RKCert.ReviewedNative.ClockHeadFibers

import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! The first localized forward quadratic defect gives the same
two-node causal system as the reflected localized seed. In the forward
orientation separation alone rules out four covering clock labels. -/

namespace RKResearch.Certified.Graded.ForwardPaid

open RKResearch Polynomial Module RKCert.OneEscape
open RKResearch.Certified.Graded.Reverse.TwoNode
open RKResearch.Certified.Graded.Reverse.UnitQuadratic.Paid
open RKCert.ReverseTwoNode.Paid
open scoped Classical Matrix

noncomputable section

variable {K : Type*} [Field K] {s p : ℕ}
variable {A : Matrix (Fin s) (Fin s) K}

private theorem coeff_one {y d g v : (Fin s→K)}
    (hv : v∈chain (diag y) (K ∙ d) g 1) :
    ∃ a b : K, ∀ i, v i=a*d i+b*g i := by
  obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨a,b,fun i => by simp⟩

private theorem coeff_two {y d g v : (Fin s→K)}
    (hv : v∈chain (diag y) (K ∙ d) g 2) :
    ∃ a b c : K, ∀ i, v i=a*d i+(b+c*y i)*g i := by
  obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a,b,hx⟩ := coeff_one hx
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨a,b,c,fun i => by simp [hx]; ring⟩

private theorem coeff_three {y d g v : (Fin s→K)}
    (hv : v∈chain (diag y) (K ∙ d) g 3) :
    ∃ a b c e : K, ∀ i, v i=a*d i+(b+c*y i+e*(y i)^2)*g i := by
  obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨a,b,c,hx⟩ := coeff_two hx
  obtain ⟨e,rfl⟩ := Submodule.mem_span_singleton.mp hz
  exact ⟨a,b,c,e,fun i => by simp [hx]; ring⟩

private theorem localized_forward_rows (ha : ∀ i j,i≤j → A i j=0)
    (units : NaturalUnits K p) (pay : 5≤p) {i : Fin s} (H : LocalizedForwardFive A i) :
    ReverseRows (mat A) (nodes A) (1 : Fin s→K) (normalizedForwardDefect A 1)
      (mat A (normalizedForwardDefect A 1)) (nodes A i) := by
  let N := mat A
  let c := nodes A
  let C := diag c
  let a := c i
  let d := normalizedForwardDefect A 1
  let g := N d
  have pw (k : ℕ) : powerWeight c (1 : Fin s→K) k=(nodes A)^k := by
    ext j
    simp [powerWeight,c]
  have act (k : ℕ) (hk : k≤3) (j : Fin s) :
      N (powerWeight c (1 : Fin s→K) k) j=c j^(k+1)*1/((k+1:ℕ):K)+normalizedForwardDefect A k j := by
    rw [pw,mul_one,normalized_forward_defect_apply_paid units k (by omega)]
    ring
  have stop (k : ℕ) (hk : 0 < k) : N (powerWeight c (1 : Fin s→K) k) i=0 := by
    apply causal_mat ha i
    intro j hj
    simp only [powerWeight,Pi.one_apply,mul_one,c,H.clocks_early j hj,zero_pow (by omega : k≠0)]
  have g0 (j : Fin s) (hj : j ≤ i) : g j=0 := by
    apply causal_mat ha j d
    intro l hl
    exact H.defect_early l (hl.trans_le hj)
  have ng0 : N g i=0 := causal_mat ha i g (fun j hj=>g0 j hj.le)
  have ncg0 : N (C g) i=0 := causal_mat ha i (C g)
    (fun j hj=>by rw [diag_apply,g0 j hj.le,mul_zero])
  have hm2 : normalizedForwardDefect A 2∈zeroSpace A 3 := normalized_forward_defect_mem A 2
  have hm3 : normalizedForwardDefect A 3∈zeroSpace A 4 := normalized_forward_defect_mem A 3
  have hg3 : g∈zeroSpace A 3 := mat_zeroSpace_of_naturalUnits A units 2 (by omega) (normalized_forward_defect_mem A 1)
  have hng4 : N g∈zeroSpace A 4 := mat_zeroSpace_of_naturalUnits A units 3 (by omega) hg3
  have hcg4 : C g∈zeroSpace A 4 := diag_zeroSpace A 3 hg3
  have hncg5 : N (C g)∈zeroSpace A 5 := mat_zeroSpace_of_naturalUnits A units 4 (by omega) hcg4
  rw [H.shape3] at hm2
  rw [H.shape4] at hm3 hng4
  rw [H.shape5] at hncg5
  obtain ⟨c₀,c₁,cc⟩ := coeff_one hm2
  obtain ⟨q₀,q₁,q₂,qq⟩ := coeff_two hm3
  obtain ⟨n₀,n₁,n₂,nn⟩ := coeff_two hng4
  obtain ⟨p₀,p₁,p₂,p₃,pp⟩ := coeff_three hncg5
  change ∀ j, normalizedForwardDefect A 2 j=c₀*d j+c₁*g j at cc
  change ∀ j, normalizedForwardDefect A 3 j=q₀*d j+(q₁+q₂*c j)*g j at qq
  change ∀ j, N g j=n₀*d j+(n₁+n₂*c j)*g j at nn
  change ∀ j, N (C g) j=p₀*d j+(p₁+p₂*c j+p₃*c j^2)*g j at pp
  have dval : d i= -(a^2)/2 := H.defect_value
  have dn : d i≠0 := H.defect_ne
  have u2 : (2:K)≠0 := (units 2 (by decide) (by omega)).ne_zero
  have u3 : (3:K)≠0 := (units 3 (by decide) (by omega)).ne_zero
  have u4 : (4:K)≠0 := (units 4 (by decide) (by omega)).ne_zero
  have cv : c₀=2*a/3 := by
    apply mul_right_cancel₀ dn
    have e := act 2 (by decide) i
    rw [stop 2 (by decide),cc,g0 i le_rfl,mul_zero,add_zero,mul_one] at e
    change 0=a^3/3+c₀*d i at e
    calc
      c₀*d i = -(a^3/3) := by linear_combination -e
      _ = (2*a/3)*d i := by rw [dval]; field_simp [u2,u3]
  have qv : q₀=a^2/2 := by
    apply mul_right_cancel₀ dn
    have e := act 3 (by decide) i
    rw [stop 3 (by decide),qq,g0 i le_rfl,mul_zero,add_zero,mul_one] at e
    change 0=a^4/4+q₀*d i at e
    calc
      q₀*d i = -(a^4/4) := by linear_combination -e
      _ = (a^2/2)*d i := by rw [dval]; field_simp [u2,u4]; ring
  have nv : n₀=0 := by
    have e:=nn i
    rw [ng0,g0 i le_rfl,mul_zero,add_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_right dn
  have pv : p₀=0 := by
    have e:=pp i
    rw [ncg0,g0 i le_rfl,mul_zero,add_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_right dn
  have base : N (1 : Fin s→K)=C 1 := by
    ext j
    change c j=diag c (1 : Fin s→K) j
    simp
  refine ⟨H.localized,base,rfl,fun j=>act 1 (by decide) j,⟨c₁,?_⟩,⟨q₁,q₂,?_⟩,
    ⟨n₁,n₂,?_⟩,⟨p₁,p₂,p₃,?_⟩⟩
  · intro j
    change N (powerWeight c 1 2) j=c j^3*(1:K)/3+(2*a/3)*d j+c₁*g j
    rw [act 2 (by decide) j,cc,cv]
    ring
  · intro j
    change N (powerWeight c 1 3) j=c j^4*(1:K)/4+(a^2/2)*d j+(q₁+q₂*c j)*g j
    rw [act 3 (by decide) j,qq,qv]
    ring
  · simpa only [nv,zero_mul,zero_add] using nn
  · simpa only [pv,zero_mul,zero_add] using pp

/-- In the minimal-grade-five chart, a localized original quadratic line
would confine all physical clocks to four numerical labels. -/
theorem paid_grade_five_surplus_of_dependent_quadratic
    (ha : ∀ i j,i≤j → A i j=0) (units : NaturalUnits K p) (pay : 5≤p) (sep : PolySeparated A 5)
    (dep : diag (nodes A) (normalizedForwardDefect A 1) ∈ K ∙ normalizedForwardDefect A 1) :
    5≤finrank K (zeroSpace A 5) := by
  by_contra! h
  have cap : finrank K (zeroSpace A 5)≤4 := by omega
  have F := paid_minimum_fifth_frame ha units pay sep cap
  obtain ⟨i,H⟩ := paid_localized_fifth_frame ha units pay sep F dep
  have row := localized_forward_rows ha units pay H
  let c := nodes A
  let a := c i
  let d := normalizedForwardDefect A 1
  let g := mat A d
  let h := powerWeight c (1 : Fin s→K) 1+(2/a) • d
  have hv (j : Fin s) : h j=c j+(2/a)*d j := by simp [h,powerWeight]
  have hz (j : Fin s) (hj : c j=0) : h j=0 := by
    have hd : d j=0 := H.localized j (hj.trans_ne H.clock_ne.symm)
    rw [hv,hd,hj,mul_zero,zero_add]
  have u : RKCert.ReverseTwoNode.Paid.Units K :=
    ⟨(units 2 (by decide) (by omega)).ne_zero,
      (units 3 (by decide) (by omega)).ne_zero,
      (units 4 (by decide) (by omega)).ne_zero⟩
  apply two_node_confinement_paid u (Equiv.refl _) (mat A) (causal_mat ha) c h
    (a⁻¹ • g) (reduce_reverse_rows_paid u H.clock_ne row) hz
  intro t v
  let T : Finset K := {0,a,t,v}
  have card : T.card≤4 := calc
    T.card ≤ ({a,t,v}:Finset K).card+1 := Finset.card_insert_le ..
    _ ≤ (({t,v}:Finset K).card+1)+1 := Nat.add_le_add_right (Finset.card_insert_le ..) _
    _ ≤ ((({v}:Finset K).card+1)+1)+1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le ..) _) _
    _ = 4 := by simp
  have out : ∃ j, c j∉T := not_forall.mp (sep.knots_not_cover T (by omega))
  obtain ⟨j,jout⟩ := out
  have jdata : c j≠0 ∧ c j≠a ∧ c j≠t ∧ c j≠v := by
    change c j∉({0,a,t,v}:Finset K) at jout
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using jout
  have hd : d j=0 := H.localized j jdata.2.1
  exact ⟨j,by rw [hv,hd,mul_zero,add_zero]; exact jdata.1,jdata.2.2⟩

end
end RKResearch.Certified.Graded.ForwardPaid
