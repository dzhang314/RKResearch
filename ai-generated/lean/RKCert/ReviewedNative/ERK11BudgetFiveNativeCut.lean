module
public import RKCert.ReviewedNative.ERK11BudgetFivePhysicalClock
public import RKCert.ReviewedNative.ERK11BudgetFiveVisibleTap

@[expose] public section

/-! # Deriving the actual `R=3` commutator cut without a basis assumption -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {s : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b v : Fin s → K}
variable {n L g p : ℕ}

abbrev topRatio (A : Matrix (Fin s) (Fin s) K) (b v : Fin s → K) (L : ℕ) : K :=
  tap A b (L-1) v / tap A b L v

abbrev reciprocalTwo (A : Matrix (Fin s) (Fin s) K) (b v : Fin s → K) (L : ℕ) : K :=
  (topRatio A b v L*tap A b (L-1) v-tap A b (L-2) v)/tap A b L v

abbrev reciprocalThree (A : Matrix (Fin s) (Fin s) K) (b v : Fin s → K) (L : ℕ) : K :=
  (topRatio A b v L*tap A b (L-2) v-tap A b (L-3) v-
    reciprocalTwo A b v L*tap A b (L-1) v)/tap A b L v

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- Three actual paid reads and their physical endpoint guard. The only
pivot is the terminal read, not the preceding tap or the clock gap. -/
theorem native_paid_R3_cut
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder p A b)
    (hn : n+L+1=s) (fee : g+L+1≤p) (hv : v∈treeSpace A g)
    (h : LateAt n v) (live : tap A b L v≠0) (i k : ℕ) (ipos : 1 ≤ i) (r : i+k+3=L) :
    PaidR3Cut (physicalY A (n+(i-1))-physicalY A (n+i))
      (reciprocalTwo A b v L) (reciprocalThree A b v L) (topRatio A b v L)
      (physicalY A (n+i+2)) (physicalY A (n+i+3)) ((k+1:ℕ):K) := by
  let T := tap A b L v
  let P := tap A b (L-1) v
  let Q := tap A b (L-2) v
  let R := tap A b (L-3) v
  let a := topRatio A b v L
  let r₂ := reciprocalTwo A b v L
  let r₃ := reciprocalThree A b v L
  let δ := physicalY A (n+(i-1))-physicalY A (n+i)
  let U := physicalY A (n+i+2)
  let W := physicalY A (n+i+3)
  let M : K := ((k+1:ℕ):K)
  let N : K := ((k+2:ℕ):K)
  let u := η A v i-a•η A v (i+1)+r₂•η A v (i+2)+r₃•η A v (i+3)
  let d := clockCommutator A (η A v (i-1))
  let e := d-δ•u
  change PaidR3Cut δ r₂ r₃ a U W M
  have aP : a*T=P := div_mul_cancel₀ _ live
  have conv₁ : P-a*T=0 := by rw [aP,sub_self]
  have conv₂ : Q-a*P+r₂*T=0 := by
    have ee : r₂*T=a*P-Q := div_mul_cancel₀ _ live
    linear_combination ee
  have conv₃ : R-a*Q+r₂*P+r₃*T=0 := by
    have ee : r₃*T=a*Q-R-r₂*P := div_mul_cancel₀ _ live
    linear_combination ee
  have die (q j : ℕ) (a : L<q+j) : tap A b q (η A v j)=0 :=
    (h.pow ha j).tap_zero ha q (by omega)
  have p₂ : tap A b (k+2) u=0 := by
    simp only [u,map_add,map_sub,map_smul,smul_eq_mul]
    rw [die (k+2) (i+2) (by omega),die (k+2) (i+3) (by omega),
      tap_then_pow (k+2) i,tap_then_pow (k+2) (i+1),
      show k+2+i=L-1 by omega,show k+2+(i+1)=L by omega]
    change P-a*T+r₂*0+r₃*0=0
    simpa only [mul_zero,add_zero] using conv₁
  have p₁ : tap A b (k+1) u=0 := by
    simp only [u,map_add,map_sub,map_smul,smul_eq_mul]
    rw [die (k+1) (i+3) (by omega),tap_then_pow (k+1) i,tap_then_pow (k+1) (i+1),
      tap_then_pow (k+1) (i+2),show k+1+i=L-2 by omega,show k+1+(i+1)=L-1 by omega,
      show k+1+(i+2)=L by omega]
    change Q-a*P+r₂*T+r₃*0=0
    simpa only [mul_zero,add_zero] using conv₂
  have p₀ : tap A b k u=0 := by
    simp only [u,map_add,map_sub,map_smul,smul_eq_mul]
    rw [tap_then_pow k i,tap_then_pow k (i+1),tap_then_pow k (i+2),tap_then_pow k (i+3),
      show k+i=L-3 by omega,show k+(i+1)=L-2 by omega,show k+(i+2)=L-1 by omega,
      show k+(i+3)=L by omega]
    exact conv₃
  have ed : LateAt (n+i+1) (d-δ•η A v i) := by
    have lead := commutator_first_physical_cut ha (j:=i-1) h (by omega)
    dsimp only at lead
    rw [show n+(i-1)+2=n+i+1 by omega,show n+(i-1)+1=n+i by omega,
      show (i-1)+1=i by omega] at lead
    exact lead
  have uLate : LateAt (n+i+1) (u-η A v i) := by
    have a1 := ((h.pow ha (i+1)).smul a)
    have a2 := ((h.pow ha (i+2)).smul r₂).mono (by omega : n+i+1≤n+(i+2))
    have a3 := ((h.pow ha (i+3)).smul r₃).mono (by omega : n+i+1≤n+(i+3))
    have eq : u-η A v i = -(a•η A v (i+1))+r₂•η A v (i+2)+r₃•η A v (i+3) := by
      dsimp only [u]
      abel
    rw [eq]
    have az : LateAt (n+i+1) (-(a•η A v (i+1))) := by
      intro j hj
      simp only [Pi.neg_apply,a1 j hj,neg_zero]
    exact (az.add a2).add a3
  have eLate : LateAt (n+i+1) e := by
    have a : e=(d-δ•η A v i)-δ•(u-η A v i) := by
      dsimp only [e]
      rw [smul_sub]
      abel
    rw [a]
    exact ed.sub (uLate.smul δ)
  have dv : η A v (i-1)∈treeSpace A (g+(i-1)) := pow_mem_tree g (i-1) hv
  have d0 (q : ℕ) (p : q≤k+2) : tap A b q d=0 :=
    tap_clock_commutator ho dv (by omega)
  have f (q : ℕ) (p : q≤k+2) (z : tap A b q u=0) : tap A b q e=0 := by
    simp only [e,map_sub,map_smul,smul_eq_mul,d0 q p,z,mul_zero,sub_zero]
  have f₂ : tap A b (L-(i+1)) e=0 := by
    rw [show L-(i+1)=k+2 by omega]
    exact f _ (by omega) p₂
  have f₁ : tap A b (L-(i+2)) e=0 := by
    rw [show L-(i+2)=k+1 by omega]
    exact f _ (by omega) p₁
  have f₀ : tap A b (L-(i+3)) e=0 := by
    rw [show L-(i+3)=k by omega]
    exact f _ (by omega) p₀
  have e2 := lateAt_promote_from_tap ha hn h live (j:=i+1) (by omega) eLate f₂
  have e3 := lateAt_promote_from_tap ha hn h live (j:=i+2) (by omega) e2 f₁
  have e4 := lateAt_promote_from_tap ha hn h live (j:=i+3) (by omega) e3 f₀
  have kill (F : (Fin s→K) →ₗ[K] K) (he : F e=0) (hd : F d=0) : δ*F u=0 := by
    rw [show e=d-δ•u from rfl,map_sub,map_smul,smul_eq_mul,hd,zero_sub,neg_eq_zero] at he
    exact he
  have wu (j q : ℕ) (lt : q+j+1≤L) :
      tap A b q (Ymap A (η A v j))=((q+1:ℕ):K)*tap A b (q+j+1) v :=
    tap_cyclic_one_clock ho hv (by omega)
  have wuu (j q : ℕ) (lt : q+j+2≤L) :
      tap A b q (Ymap A (Ymap A (η A v j)))=((q+1:ℕ):K)*((q+2:ℕ):K)*tap A b (q+j+2) v :=
    tap_cyclic_two_clocks ho hv (by omega)
  refine ⟨?_,?_,?_,Nat.cast_ne_zero.mpr (by omega),?_⟩
  · have vanish : δ*tap A b k (Ymap A u)=0 := kill ((tap A b k).comp (Ymap A))
      ((e4.diag (reflectedClock A)).tap_zero ha k (by omega))
      (tap_clock_commutator_one ho dv (by omega))
    have resp : tap A b k (Ymap A u)=(r₃*W)*T := by
      simp only [u,map_add,map_sub,map_smul,smul_eq_mul]
      rw [wu i k (by omega),wu (i+1) k (by omega),wu (i+2) k (by omega),
        tap_head_clock ha hn h (q:=k) (j:=i+3) (by omega),
        show k+i+1=L-2 by omega,show k+(i+1)+1=L-1 by omega,show k+(i+2)+1=L by omega]
      change M*Q-a*(M*P)+r₂*(M*T)+r₃*(W*T)=(r₃*W)*T
      linear_combination M*conv₂
    rw [resp,←mul_assoc] at vanish
    exact (mul_eq_zero.mp vanish).resolve_right live
  · have vanish : δ*tap A b (k+1) (Ymap A u)=0 := kill ((tap A b (k+1)).comp (Ymap A))
      ((e4.diag (reflectedClock A)).tap_zero ha (k+1) (by omega))
      (tap_clock_commutator_one ho dv (by omega))
    have z : tap A b (k+1) (Ymap A (η A v (i+3)))=0 :=
      ((h.pow ha (i+3)).diag (reflectedClock A)).tap_zero ha (k+1) (by omega)
    have resp : tap A b (k+1) (Ymap A u)=(r₂*U)*T := by
      simp only [u,map_add,map_sub,map_smul,smul_eq_mul]
      rw [z,wu i (k+1) (by omega),wu (i+1) (k+1) (by omega),
        tap_head_clock ha hn h (q:=k+1) (j:=i+2) (by omega),
        show k+1+i+1=L-1 by omega,show k+1+(i+1)+1=L by omega,
        show k+1+1=k+2 by omega]
      change N*P-a*(N*T)+r₂*(U*T)+r₃*0=(r₂*U)*T
      linear_combination N*conv₁
    rw [resp,←mul_assoc] at vanish
    exact (mul_eq_zero.mp vanish).resolve_right live
  · have vanish : δ*tap A b k (Ymap A (Ymap A u))=0 := kill
      ((tap A b k).comp ((Ymap A).comp (Ymap A)))
      (((e4.diag (reflectedClock A)).diag (reflectedClock A)).tap_zero ha k (by omega))
      (tap_clock_commutator_two ho dv (by omega))
    have resp : tap A b k (Ymap A (Ymap A u))=(r₂*(M*(U+W)-a*U*W)+r₃*W^2)*T := by
      simp only [u,map_add,map_sub,map_smul,smul_eq_mul]
      rw [wuu i k (by omega),wuu (i+1) k (by omega),
        tap_two_clock_at_penultimate ha ho hn fee hv h (q:=k) (j:=i+2) (by omega),
        tap_head_clock_two ha hn h (q:=k) (j:=i+3) (by omega),
        show k+i+2=L-1 by omega,show k+(i+1)+2=L by omega]
      change M*N*P-a*(M*N*T)+r₂*(M*(U+W)*T-U*W*P)+r₃*(W^2*T)=_
      linear_combination M*N*conv₁-r₂*U*W*(Eq.symm aP)
    rw [resp,←mul_assoc] at vanish
    exact (mul_eq_zero.mp vanish).resolve_right live
  · exact no_actual_adjacent_endpoints ha ho hn fee hv h (j:=i+2) (by omega) live

end
end RKResearch.Certified.Graded.ERK11BudgetFive
