module
public import RKCert.ReviewedNative.ERK11BudgetFivePhysicalClock
public import RKCert.ReviewedNative.ERK11BudgetFiveNativeCut
import Mathlib.Tactic.Abel

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] {s L : ℕ}
variable {A : Matrix (Fin s) (Fin s) K} {b y v : Fin s→K}

/-- Read the independently supplied clock diagonal. In a physical
slice these entries are the original reflected clocks, not row sums. -/
def rawPhysicalClock (y : Fin s→K) (i : ℕ) : K := if hi : i<s then y ⟨i,hi⟩ else 0

def rawDiagonalCommutator (A : Matrix (Fin s) (Fin s) K) (y v : Fin s→K) : Fin s→K :=
  mat A (diag y v)-diag y (mat A v)-mat A (mat A v)

theorem rawDiagonalCommutator_first_cut
    (ha : ∀ i j,i ≤ j→A i j=0) (j : ℕ) (room : j+1<s) :
    LateAt (j+2)
      (rawDiagonalCommutator A y (η A v j)-
       (rawPhysicalClock y j-rawPhysicalClock y (j+1)) • η A v (j+1)) := by
  have h0 : LateAt 0 v := fun _ absurd=>False.elim (by omega)
  have jcut : rawPhysicalClock y j=y ⟨j,by omega⟩ := dite_eq_left (by omega)
  have nextCut : rawPhysicalClock y (j+1)=y ⟨j+1,room⟩ := dite_eq_left room
  have power (k : ℕ) : LateAt k (η A v k) := by
    simpa only [Nat.zero_add] using h0.pow ha k
  have first := ((power j).diag_sub_head y (by omega)).mat ha
  have second := (power (j+1)).diag_sub_head y room
  have third := (power (j+1)).mat ha
  let u := rawPhysicalClock y j
  let w := rawPhysicalClock y (j+1)
  have eq : rawDiagonalCommutator A y (η A v j)-(u-w)•η A v (j+1) =
      mat A (diag y (η A v j)-u•η A v j)-
      (diag y (η A v (j+1))-w•η A v (j+1))-
      mat A (η A v (j+1)) := by
    rw [rawDiagonalCommutator,map_sub,map_smul,eta_step A v j]
    ext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [eq]
  change LateAt (j+2)
    (mat A (diag y (η A v j)-rawPhysicalClock y j•η A v j)-
      (diag y (η A v (j+1))-rawPhysicalClock y (j+1)•η A v (j+1))-
      mat A (η A v (j+1)))
  rw [jcut,nextCut]
  exact (first.sub second).sub third

/-- The genuine clock diagonals at equal adjacent positions give
the usual paid ratio without ordinary order for the supplied matrix.
Only the individual paid trace equality is used. -/
theorem raw_equal_adjacent_paid
    (ha : ∀ i j,i ≤ j→A i j=0) (size : L+1=s)
    (clock : ∀ j q,j+q+1 ≤ L →
      tap A b q (diag y (η A v j))=((q+1:ℕ):K)*tap A b (q+j+1) v)
    (j : ℕ) (lt : j<L) (eq : rawPhysicalClock y j=rawPhysicalClock y (j+1)) :
    ((L-j:ℕ):K)*tap A b L v=rawPhysicalClock y j*tap A b (L-1) v := by
  have h0 : LateAt 0 v := fun _ absurd=>False.elim (by omega)
  have jj : j<s := by omega
  have j1 : j+1<s := by omega
  have z : LateAt (j+2) (diag y (η A v j)-rawPhysicalClock y j•η A v j) := by
    rw [rawPhysicalClock,dite_eq_left jj] at ⊢
    have same : y ⟨j,jj⟩=y ⟨j+1,j1⟩ := by
      simpa only [rawPhysicalClock,dite_eq_left jj,dite_eq_left j1] using eq
    have lj : LateAt j (η A v j) := by simpa only [Nat.zero_add] using h0.pow ha j
    exact lj.diag_sub_head_equal _ j1 same
  have a := z.tap_zero (b:=b) ha (L-j-1) (by omega)
  rw [map_sub,map_smul,smul_eq_mul,tap_then_pow,clock j (L-j-1) (by omega),
      show L-j-1+j+1=L by omega,show L-j-1+j=L-1 by omega,
      show L-j-1+1=L-j by omega,sub_eq_zero] at a
  exact a

abbrev rawReciprocalThreeData (A : Matrix (Fin s) (Fin s) K)
    (b v : Fin s→K) (L i : ℕ) :=
  η A v i-(topRatio A b v L)•η A v (i+1)+
    (reciprocalTwo A b v L)•η A v (i+2)+
    (reciprocalThree A b v L)•η A v (i+3)

/-- Three truly paid commutator taps force exact physical chronology
of the reciprocal-row remainder. The final h-reads can then use
this residual support instead of an independent two-clock cut. -/
theorem raw_three_commutator_remainder_late
    (ha : ∀ i j,i ≤ j→A i j=0) (size : L+1=s)
    (live : tap A b L v≠0) (i k : ℕ) (ipos : 1 ≤ i) (budget : i+k+3=L)
    (pay : ∀ q ≤ k+2,tap A b q
      (rawDiagonalCommutator A y (η A v (i-1)))=0) :
    LateAt (i+4) (rawDiagonalCommutator A y (η A v (i-1))-
      (rawPhysicalClock y (i-1)-rawPhysicalClock y i)•rawReciprocalThreeData A b v L i) := by
  let T := tap A b L v
  let P := tap A b (L-1) v
  let Q := tap A b (L-2) v
  let R := tap A b (L-3) v
  let a := topRatio A b v L
  let r₂ := reciprocalTwo A b v L
  let r₃ := reciprocalThree A b v L
  let δ := rawPhysicalClock y (i-1)-rawPhysicalClock y i
  let u := rawReciprocalThreeData A b v L i
  let d := rawDiagonalCommutator A y (η A v (i-1))
  let e := d-δ•u
  change LateAt (i+4) e
  have h0 : LateAt 0 v := fun _ absurd=>False.elim (by omega)
  have aP : a*T=P := div_mul_cancel₀ _ live
  have conv₁ : P-a*T=0 := by rw [aP,sub_self]
  have conv₂ : Q-a*P+r₂*T=0 := by
    have ee : r₂*T=a*P-Q := div_mul_cancel₀ _ live
    linear_combination ee
  have conv₃ : R-a*Q+r₂*P+r₃*T=0 := by
    have ee : r₃*T=a*Q-R-r₂*P := div_mul_cancel₀ _ live
    linear_combination ee
  have die (q j : ℕ) (overflow : L<q+j) : tap A b q (η A v j)=0 :=
    (h0.pow ha j).tap_zero ha q (by omega)
  have p₂ : tap A b (k+2) u=0 := by
    simp only [u,rawReciprocalThreeData,map_add,map_sub,map_smul,smul_eq_mul]
    rw [die (k+2) (i+2) (by omega),die (k+2) (i+3) (by omega),
      tap_then_pow (k+2) i,tap_then_pow (k+2) (i+1),
      show k+2+i=L-1 by omega,show k+2+(i+1)=L by omega]
    change P-a*T+r₂*0+r₃*0=0
    simpa only [mul_zero,add_zero] using conv₁
  have p₁ : tap A b (k+1) u=0 := by
    simp only [u,rawReciprocalThreeData,map_add,map_sub,map_smul,smul_eq_mul]
    rw [die (k+1) (i+3) (by omega),tap_then_pow (k+1) i,tap_then_pow (k+1) (i+1),
      tap_then_pow (k+1) (i+2),show k+1+i=L-2 by omega,show k+1+(i+1)=L-1 by omega,
      show k+1+(i+2)=L by omega]
    change Q-a*P+r₂*T+r₃*0=0
    simpa only [mul_zero,add_zero] using conv₂
  have p₀ : tap A b k u=0 := by
    simp only [u,rawReciprocalThreeData,map_add,map_sub,map_smul,smul_eq_mul]
    rw [tap_then_pow k i,tap_then_pow k (i+1),tap_then_pow k (i+2),tap_then_pow k (i+3),
      show k+i=L-3 by omega,show k+(i+1)=L-2 by omega,show k+(i+2)=L-1 by omega,
      show k+(i+3)=L by omega]
    exact conv₃
  have ed : LateAt (i+1) (d-δ•η A v i) := by
    have lead := rawDiagonalCommutator_first_cut (y:=y) (v:=v) ha (i-1) (by omega)
    rw [show (i-1)+2=i+1 by omega,show (i-1)+1=i by omega] at lead
    exact lead
  have uLate : LateAt (i+1) (u-η A v i) := by
    have a1 := ((h0.pow ha (i+1)).smul a)
    have a2 := ((h0.pow ha (i+2)).smul r₂).mono (by omega : i+1 ≤ 0+(i+2))
    have a3 := ((h0.pow ha (i+3)).smul r₃).mono (by omega : i+1 ≤ 0+(i+3))
    have eq : u-η A v i = -(a•η A v (i+1))+r₂•η A v (i+2)+r₃•η A v (i+3) := by
      dsimp only [u,rawReciprocalThreeData,a,r₂,r₃]
      abel
    rw [eq]
    have az : LateAt (i+1) (-(a•η A v (i+1))) := by
      intro j hj
      simp only [Pi.neg_apply,a1 j (by omega),neg_zero]
    exact (az.add a2).add a3
  have eLate : LateAt (i+1) e := by
    have eq : e=(d-δ•η A v i)-δ•(u-η A v i) := by
      dsimp only [e]
      rw [smul_sub]
      abel
    rw [eq]
    exact ed.sub (uLate.smul δ)
  have read (q : ℕ) (limit : q ≤ k+2) (z : tap A b q u=0) : tap A b q e=0 := by
    simp only [e,map_sub,map_smul,smul_eq_mul,show tap A b q d=0 from pay q limit,z,
      mul_zero,sub_zero]
  have f₂ : tap A b (L-(i+1)) e=0 := by
    rw [show L-(i+1)=k+2 by omega]
    exact read _ (by omega) p₂
  have f₁ : tap A b (L-(i+2)) e=0 := by
    rw [show L-(i+2)=k+1 by omega]
    exact read _ (by omega) p₁
  have f₀ : tap A b (L-(i+3)) e=0 := by
    rw [show L-(i+3)=k by omega]
    exact read _ (by omega) p₀
  have start : LateAt (0+(i+1)) e := by simpa only [Nat.zero_add] using eLate
  have e2 := lateAt_promote_from_tap ha (n:=0) (by omega : 0+L+1=s) h0 live (j:=i+1)
    (by omega) start f₂
  rw [show 0+(i+1)+1=0+(i+2) by omega] at e2
  have e3 := lateAt_promote_from_tap ha (n:=0) (by omega : 0+L+1=s) h0 live (j:=i+2)
    (by omega) e2 f₁
  rw [show 0+(i+2)+1=0+(i+3) by omega] at e3
  have e4 := lateAt_promote_from_tap ha (n:=0) (by omega : 0+L+1=s) h0 live (j:=i+3)
    (by omega) e3 f₀
  rwa [show 0+(i+3)+1=i+4 by omega] at e4

#print axioms rawDiagonalCommutator_first_cut
#print axioms raw_equal_adjacent_paid
#print axioms raw_three_commutator_remainder_late

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
