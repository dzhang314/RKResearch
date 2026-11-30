
module

public import BetaPhysicalSplit
public import CloneModeClosure

@[expose] public section

namespace ERKPhysical.BetaTables
open Cards ClockMesh NativeScalar Finset
open scoped Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 140000

noncomputable def signedAtU (j : Nat) : ℝ := if j=13 then 1 else if j=12 then -1 else 0

theorem qβ_coord_named (r : Fin 3) (m : Nat) (hm:1≤m)
    (hm':m≤(if r.val=0 then 5 else 3)) (i : Fin 17) (hi:i.val<14+r.val) :
    qβ r m i=liftReal (poolAddrβ r m) i.val+signedAtU i.val*(leakAddrβ m/(2*v 6)) :=
  qβ_coord r m hm hm' i hi

theorem lift_regroupβ (r : Fin 3) (g f : Nat→ℝ) :
    (∑ j ∈ range (14+r.val),liftReal g j*f j)=
      ∑ k ∈ range (8+r.val),g k*poolNat f k := by
  have h : r=(0:Fin 3)∨r=1∨r=2 := by
    have a := r.isLt
    have t : r.val=0∨r.val=1∨r.val=2 := by omega
    rcases t with t|t|t
    · exact Or.inl (Fin.ext t)
    · exact Or.inr (Or.inl (Fin.ext t))
    · exact Or.inr (Or.inr (Fin.ext t))
  rcases h with rfl|rfl|rfl
  · exact lift_regroup 0 g f
  · exact lift_regroup 1 g f
  · change (∑ j ∈ range 16,liftReal g j*f j)=∑ k ∈ range 10,g k*poolNat f k
    rw [Finset.sum_range_succ (fun j=>liftReal g j*f j) 15,
      Finset.sum_range_succ (fun k=>g k*poolNat f k) 9]
    have e := lift_regroup (1:Fin 2) g f
    change (∑ j ∈ range 15,liftReal g j*f j)=∑ k ∈ range 9,g k*poolNat f k at e
    rw [e]
    rfl

private theorem foldSigned (N : Nat) (hN:14≤N) (f : Nat→ℝ) (L : ℝ) :
    (∑ j ∈ range N,signedAtU j*L*f j)=L*(f 13-f 12) := by
  have e (j:Nat) :
      signedAtU j*L*f j=(if j=13 then L*f j else 0)-(if j=12 then L*f j else 0) := by
    by_cases h13 : j=13

    · simp [signedAtU,h13]
    · by_cases h12 : j=12 <;> simp [signedAtU,h13,h12]
  simp_rw [e,Finset.sum_sub_distrib]
  have l12 : 12∈range N := mem_range.mpr (by omega)
  have l13 : 13∈range N := mem_range.mpr (by omega)
  simp only [Finset.sum_ite_eq',l12,l13,ite_true]
  ring

theorem qβ_dot (r : Fin 3) (m : Nat) (hm:1≤m)
    (hm':m≤(if r.val=0 then 5 else 3)) (f : Fin 17→ℝ) :
    qβ r m ⬝ᵥ f=(∑ i:Fin (nSite r),massβ r m i*pool f i.val)+
      (leakAddrβ m/(2*v 6))*(f 13-f 12) := by
  rw [cutDot _ _ (14+r.val) (by omega) (qβ_late r m)]
  let ff (j : Nat) := f (atStage j)
  have u :
      (∑ j ∈ range (14+r.val),qβ r m (atStage j)*f (atStage j)) =
        ∑ j ∈ range (14+r.val),
          (liftReal (poolAddrβ r m) j+signedAtU j*(leakAddrβ m/(2*v 6)))*ff j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hn := mem_range.mp hj
    have k : (atStage j).val=j := Nat.mod_eq_of_lt (by omega)
    have b := qβ_coord_named r m hm hm' (atStage j) (by simpa only [k] using hn)
    rw [b,k]
  rw [u]
  simp only [add_mul,Finset.sum_add_distrib]
  rw [lift_regroupβ,foldSigned _ (by omega)]
  change (∑ k ∈ range (nSite r),poolAddrβ r m k*pool f k) + _ = _
  rw [←Fin.sum_univ_eq_sum_range (fun k=>poolAddrβ r m k*pool f k) (nSite r)]
  rfl

#print axioms qβ_dot
end ERKPhysical.BetaTables

