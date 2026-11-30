module
public import ERK12ActiveDistinctMass
public import RKCert.ReviewedNative.ERK11BudgetFivePhysicalClock
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.Graded.ERK12.ProtectedPools

open RKResearch ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix BigOperators Classical
noncomputable section
variable {K : Type*} [Field K]
variable {A : Matrix (Fin 6) (Fin 6) K} {b y h v : Fin 6→K}

def retainedExteriorFrom (j : ℕ) (room : j<5) : Finset (Fin 6) :=
  Finset.Ico ⟨j,by omega⟩ (5:Fin 6)

theorem mem_retainedExteriorFrom {j : ℕ} {room : j<5} {i : Fin 6} :
    i∈retainedExteriorFrom j room ↔ j ≤ i.val ∧ i.val<5 := by
  rw [retainedExteriorFrom,Finset.mem_Ico]
  rfl

theorem retainedExteriorFrom_card (j : ℕ) (room : j<5) :
    (retainedExteriorFrom j room).card=5-j := by
  rw [retainedExteriorFrom,Fin.card_Ico]
  rfl

/-- If the first exterior advance is lost on a true five-carrier
clock bank, the immediately preceding exterior bank forces the
actual second reverse donor to have h=-bY². The proof uses only
signed finite moments and retains zero clocks or b-silent peers. -/
theorem raw_first_lost_exterior_forces_second_quadratic
    (strict : ∀ i k,i ≤ k → A i k=0)
    (active : ∀ i : Fin 6,i.val<5 → h i≠0)
    (different : ∀ i k : Fin 6,i.val<5 → k.val<5 → y i=y k → i=k)
    (ht : h 5=0) (yt : y 5=0)
    (pen : h 4=-(b 4*(y 4)^2))
    (j : ℕ) (room : j<4)
    (current : ∃ i : Fin 6,i.val<5 ∧ η A v j i≠0)
    (lost : ∀ i : Fin 6,i.val<5 → η A v (j+1) i=0)
    (hPay : ∀ k<4-j,clockMoment h y (η A v j) k=0)
    (bPay : ∀ k<4-j,clockMoment b y (η A v j) (k+2)=
        ((k+2:ℕ):K)*clockMoment b y (η A v (j+1)) (k+1)) :
    h 3=-(b 3*(y 3)^2) := by
  classical
  let S := retainedExteriorFrom j (by omega)
  let x : Fin 6→K := fun i=>if i.val<5 then η A v j i else 0
  let m : Fin 6→K := fun i=>b i*(y i)^2/h i
  have head : LateAt 0 v := fun _ bad=>(Nat.not_lt_zero _ bad).elim
  have early : LateAt j (η A v j) := by simpa only [Nat.zero_add] using head.pow strict j
  have support (i : Fin 6) (off : i∉S) : x i=0 := by
    by_cases atTerminal : i.val<5
    · have first : i.val<j := by
        by_contra! ge
        exact off (mem_retainedExteriorFrom.mpr ⟨ge,atTerminal⟩)
      simp [x,atTerminal,early i first]
    · simp [x,atTerminal]
  have nz : x≠0 := by
    obtain ⟨i,inext,live⟩ := current
    intro z
    have e := congrFun z i
    exact live (by simpa [x,inext] using e)
  have hZero (k : ℕ) (lt : k<4-j) : clockMoment h y x k=0 := by
    have same : clockMoment h y x k=clockMoment h y (η A v j) k := by
      simp only [clockMoment,row_apply,dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      by_cases exterior : i.val<5
      · simp only [x,ite_eq_left exterior]
      · have atTerminal : i=(5:Fin 6) := Fin.ext (by change i.val=5;have :=i.isLt;omega)
        rw [atTerminal,ht,zero_mul,zero_mul]
    exact same.trans (hPay k lt)
  have bZero (k : ℕ) (lt : k<4-j) : clockMoment b y (η A v j) (k+2)=0 := by
    rw [bPay k lt]
    have eq : clockMoment b y (η A v (j+1)) (k+1)=0 := by
      simp only [clockMoment,row_apply,dotProduct]
      apply Finset.sum_eq_zero
      intro i _
      by_cases exterior : i.val<5
      · rw [lost i exterior,mul_zero,mul_zero]
      · have atTerminal : i=(5:Fin 6) := Fin.ext (by change i.val=5;have :=i.isLt;omega)
        rw [atTerminal,yt,zero_pow (by omega : k+1≠0),zero_mul,mul_zero]
    rw [eq,mul_zero]
  have hmZero (k : ℕ) (lt : k<4-j) : clockMoment h y (diag m x) k=0 := by
    have read : clockMoment h y (diag m x) k=clockMoment b y (η A v j) (k+2) := by
      simp only [clockMoment,row_apply,dotProduct,diag_apply]
      apply Finset.sum_congr rfl
      intro i _
      by_cases exterior : i.val<5
      · simp only [x,ite_eq_left exterior,m,pow_add (y i) k 2]
        field_simp [active i exterior] <;> ring
      · have atTerminal : i=(5:Fin 6) := Fin.ext (by change i.val=5;have :=i.isLt;omega)
        rw [atTerminal,ht,zero_mul,yt,zero_pow (by omega : k+2≠0),zero_mul,mul_zero]
    exact read.trans (bZero k lt)
  have count : S.card-1=4-j := by
    change (retainedExteriorFrom j _).card-1=4-j
    rw [retainedExteriorFrom_card]
    omega
  have penHere : (4:Fin 6)∈S := mem_retainedExteriorFrom.mpr ⟨by omega,by decide⟩
  have nearHere : (3:Fin 6)∈S := mem_retainedExteriorFrom.mpr ⟨by omega,by decide⟩
  have inj : Set.InjOn y (S : Set (Fin 6)) :=
    fun i hi k hk same=>different i k (mem_retainedExteriorFrom.mp hi).2
      (mem_retainedExteriorFrom.mp hk).2 same
  have act (i : Fin 6) (hi : i∈S) := active i (mem_retainedExteriorFrom.mp hi).2
  have equal := distinct_supported_common_multiplier inj act support nz m
    (fun k lt=>hZero k (by rwa [count] at lt)) (fun k lt=>hmZero k (by rwa [count] at lt))
    penHere 3 nearHere
  have mh : m 4=-(1:K) := by
    change (b 4*(y 4)^2)/h 4=-(1:K)
    apply (div_eq_iff (active 4 (by decide))).mpr
    rw [pen]
    ring
  rw [mh] at equal
  change (b 3*(y 3)^2)/h 3=-(1:K) at equal
  have final := (div_eq_iff (active 3 (by decide))).mp equal
  linear_combination final

#print axioms retainedExteriorFrom_card
#print axioms raw_first_lost_exterior_forces_second_quadratic

end
end RKResearch.Certified.Graded.ERK12.ProtectedPools
end
