module
public import RKCert.ReviewedNative.RowAnnihilator
public import RKCert.ReviewedNative.GradedSeparation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # A paid coordinate is external to the actual ordinary midpoint

Subtracting later equations from the first equation of a constant
Cauchy profile leaves the same square kernel after scaling each coefficient.
No new recurrence, sign premise or distinct physical-node premise enters.
-/
namespace RKResearch.Certified.Graded.Reverse

open RKResearch Module
open scoped Matrix

noncomputable section
variable {ι K : Type*} [Fintype ι] [Field K]
variable {A : Matrix ι ι K} {b : ι → K} {p q : ℕ}

/-- A constant row profile on consecutive shifted Cauchy tests can
only be zero. The largest denominator is 2*n+d−1, and the empty
system reads its constant as zero without any budget. -/
theorem paid_shifted_constant_cauchy_of_units
    (nz : ∀ k : ℕ, 0 < k → k ≤ p → (k:K) ≠ 0) {n d : ℕ}
    (positive : 0 < d) (pay : 0 < n → 2*n+d-1 ≤ p)
    (a : Fin n → K) (B : K)
    (tests : ∀ i : Fin (n+1), (∑ j : Fin n, a j/((i.val+j.val+d:ℕ):K))=B) :
    a=0 ∧ B=0 := by
  let z : Fin n → K := fun j => a j / ((j.val+d:ℕ):K)
  have zeroth (j : Fin n) : ((j.val+d:ℕ):K) ≠ 0 := by
    have hj := j.isLt
    have room := pay (by omega)
    exact nz _ (by omega) (by omega)
  have shiftedPay (i j : Fin n) : i.val+j.val+(d+1) ≤ p := by
    have hi := i.isLt
    have hj := j.isLt
    have room := pay (by omega)
    omega
  have square (i : Fin n) :
      (∑ j : Fin n, z j/((i.val+j.val+(d+1):ℕ):K))=0 := by
    have hi := i.isLt
    have room := pay (by omega)
    apply mul_left_cancel₀ (nz (i.val+1) (by omega) (by omega))
    have term (j : Fin n) :
        ((i.val+1:ℕ):K) * (z j/((i.val+j.val+(d+1):ℕ):K)) =
          a j/((j.val+d:ℕ):K) - a j/((i.val+j.val+(d+1):ℕ):K) := by
      dsimp only [z]
      rw [div_div, ← mul_div_assoc,
        div_sub_div _ _ (zeroth j) (nz _ (by omega) (shiftedPay i j))]
      congr 1
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    have shift (j : Fin n) : i.succ.val+j.val+d=i.val+j.val+(d+1) := by
      simp only [Fin.val_succ]
      omega
    have later : (∑ j : Fin n, a j/((i.val+j.val+(d+1):ℕ):K))=B := by
      simpa only [shift] using tests i.succ
    have first : (∑ j : Fin n, a j/((j.val+d:ℕ):K))=B := by
      simpa only [Fin.val_zero, zero_add] using tests (0 : Fin (n+1))
    rw [mul_zero, Finset.mul_sum, Finset.sum_congr rfl (fun j _ => term j),
      Finset.sum_sub_distrib, first, later, sub_self]
  have small : n ≤ p+1 := by
    by_cases h : 0 < n
    · have room := pay h
      omega
    · omega
  have zz := moments_detect_of_units nz (d:=d+1) (by omega) small shiftedPay z square
  have az : a=0 := by
    funext j
    change a j=0
    by_contra h
    exact div_ne_zero h (zeroth j) (zz j)
  exact ⟨az, by simpa [az] using (tests (0 : Fin (n+1))).symm⟩

theorem paid_shifted_constant_cauchy (ho : HasOrder p A b) {n d : ℕ}
    (positive : 0 < d) (pay : 0 < n → 2*n+d-1 ≤ p)
    (a : Fin n → K) (B : K)
    (tests : ∀ i : Fin (n+1), (∑ j : Fin n, a j/((i.val+j.val+d:ℕ):K))=B) :
    a=0 ∧ B=0 :=
  paid_shifted_constant_cauchy_of_units (p:=p)
    (fun _ hn hp => (ho.natCast_isUnit hn hp).ne_zero) positive pay a B tests

theorem paid_constant_cauchy (ho : HasOrder p A b) (pay : 2*q+1≤p)
    (a : Fin q→K) (c : K)
    (test : ∀ i : Fin (q+1), (∑ j : Fin q, a j/((i.val+j.val+2:ℕ):K))=c) :
    a=0 ∧ c=0 :=
  paid_shifted_constant_cauchy ho (d:=2) (by decide) (fun _ => by omega) a c test

/-- A column with zero observed origin and constant paid probes lies
in the defect space, and the common probe value vanishes. The origin
coordinate must read the constant clock coefficient and kill defects. -/
theorem defect_of_constant_probe_at_observed_origin_of_probes
    (quad : HasQuadratureOrder p b (nodes A)) (pay : 2*q+1 ≤ p)
    {F : Submodule K (ι → K)} {o : ι}
    (clockOrigin : ∀ a : Fin (q+1) → K, coeffEval A q a o = a 0)
    (defectOrigin : ∀ f ∈ F, f o = 0)
    (defectProbes : ∀ i : Fin (q+1), F ≤ (probe A b i.val).ker)
    {x : ι → K} (hx : x ∈ (coeffEval A q).range ⊔ F) (origin : x o = 0) {c : K}
    (profile : ∀ i : Fin (q+1), probe A b i.val x = c) :
    x ∈ F ∧ c = 0 := by
  obtain ⟨v,⟨a,rfl⟩,f,hf,e⟩ := Submodule.mem_sup.mp hx
  have a0 : a 0=0 := by
    have h := congrFun e o
    rw [Pi.add_apply, clockOrigin a, defectOrigin f hf, add_zero, origin] at h
    exact h
  have tests (i : Fin (q+1)) :
      (∑ j : Fin q,a j.succ/((i.val+j.val+2:ℕ):K))=c := by
    have h := congrArg (probe A b i.val) e
    have wz : probe A b i.val f=0 := defectProbes i hf
    rw [map_add,wz,add_zero,
      probe_coeffEval_of_quadrature quad (k:=i.val) (q:=q) (by have :=i.isLt; omega),
      Fin.sum_univ_succ,a0,zero_div,zero_add,profile i] at h
    simpa only [Fin.val_succ,Nat.add_assoc] using h
  obtain ⟨tail,cz⟩ := paid_shifted_constant_cauchy_of_units
    (p:=p) (n:=q) (d:=2) (fun _ hn hp => (quad.isUnit hn hp).ne_zero)
    (by decide) (fun _ => by omega) (fun j:Fin q=>a j.succ) c tests
  have az : a=0 := funext (Fin.cases a0 (fun j=>congrFun tail j))
  rw [az,map_zero,zero_add] at e
  exact ⟨e ▸ hf,cz⟩

theorem defect_of_constant_probe_at_observed_origin
    (ho : HasOrder p A b) (pay : 2*q+1 ≤ p) {o : ι}
    (clockOrigin : ∀ a : Fin (q+1) → K, coeffEval A q a o = a 0)
    (defectOrigin : ∀ f ∈ zeroSpace A q, f o = 0)
    {x : ι → K} (hx : x ∈ treeSpace A q) (origin : x o = 0) {c : K}
    (profile : ∀ i : Fin (q+1), probe A b i.val x = c) :
    x ∈ zeroSpace A q ∧ c = 0 := by
  rw [treeSpace_coeff_sup ho (by omega)] at hx
  exact defect_of_constant_probe_at_observed_origin_of_probes ho.hasQuadratureOrder pay
    clockOrigin defectOrigin
    (fun i => probe_zeroSpace (j:=q) (k:=i.val) ho (by have := i.isLt; omega))
    hx origin profile

/-- A live coordinate at clock one is outside the clock-plus-defect
sum if a separate zero clock coordinate observes the constant term. -/
theorem endpoint_coordinate_out_of_paid_probes
    (quad : HasQuadratureOrder p b (nodes A)) (pay : 2*q+1 ≤ p)
    {F : Submodule K (ι → K)} {o t : ι} (originNode : nodes A o = 0)
    (clockOrigin : ∀ a : Fin (q+1) → K, coeffEval A q a o = a 0)
    (defectOrigin : ∀ f ∈ F, f o = 0)
    (defectProbes : ∀ i : Fin (q+1), F ≤ (probe A b i.val).ker)
    (live : b t ≠ 0) (atOne : nodes A t = 1) :
    coordinate (K:=K) t ∉ (coeffEval A q).range ⊔ F := by
  classical
  intro ht
  have nt : o ≠ t := by
    rintro rfl
    exact zero_ne_one (originNode.symm.trans atOne)
  have e0 : coordinate (K:=K) t o = 0 := by simp [coordinate,nt]
  have profile (i : Fin (q+1)) : probe A b i.val (coordinate t) = b t := by
    change row _ (coordinate t) = b t
    rw [row_coordinate,atOne,one_pow,mul_one]
  exact live (defect_of_constant_probe_at_observed_origin_of_probes quad pay
    clockOrigin defectOrigin defectProbes ht e0 profile).2

section Physical
variable {s : ℕ} {T : Matrix (Fin (s+1)) (Fin (s+1)) K} {w : Fin (s+1)→K}

/-- A real stage with nonzero weight and clock 1 is not itself a paid
column at the ordinary midpoint. Its single unit remains at that stage. -/
theorem endpoint_coordinate_out (ha : ∀ i j,i≤j → T i j=0)
    (ho : HasOrder p T w) (pay : 2*q+1≤p) (t : Fin (s+1))
    (live : w t≠0) (atOne : nodes T t=1) :
    coordinate (K:=K) t ∉ treeSpace T q := by
  have c0 : nodes T 0=0 := by
    simp only [nodes,Matrix.mulVec,dotProduct]
    exact Finset.sum_eq_zero (fun i _=>by rw [ha 0 i (Fin.zero_le i),zero_mul])
  rw [treeSpace_coeff_sup ho (by omega)]
  exact endpoint_coordinate_out_of_paid_probes ho.hasQuadratureOrder pay (o:=0)
    c0 (coeffEval_origin ha q) (fun f hf => origin_zeroSpace ha q hf)
    (fun i => probe_zeroSpace (j:=q) (k:=i.val) ho (by have := i.isLt; omega)) live atOne
end Physical
end
end RKResearch.Certified.Graded.Reverse
