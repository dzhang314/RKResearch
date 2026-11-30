module
public import ERK12BetaPaidClockWords
public import RKCert.ReviewedNative.ERK11NativeNewtonFrame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.WeightedNative

open RKResearch Reverse ERK11PaidPrefix ERK11BudgetFive
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 16) (Fin 16) K} {b h u : Fin 16→K} {r : ℕ}

/-- Structural chain reads use genuine A-powers of b; its weight
shift one is not confused with taking an additional A-power. -/
theorem beta_one_newton_chain_read (N : NativeNewtonFrame A b 5 h 0 u)
    (ha : ∀ i j,i≤j→A i j=0) (k j : ℕ) :
    tap A b k (N.v j)=chainRead N.a (N.γ 0) k j := by
  simpa only [Nat.zero_add] using N.read ha 0 (Or.inl (Or.inl rfl)) k j

/-- The unmarked chain pays the true shift-one coefficient k+2.
The vector N.v j is genuine in grade 5+j, also when k is positive. -/
theorem beta_one_newton_chain_paid (N : NativeNewtonFrame A b 5 h 0 u)
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder 1 r A b) (paid : 11≤r)
    (hu : u∈treeSpace A 5) :
    chainClockPaid N.a (N.γ 0) (fun j=>physicalY A (10+j)) 1 5 := by
  intro j k fee
  have test := beta_tap_one_reflected_clock ho (k:=k) (j:=5+j) (N.v j)
    (N.paid hu (by omega)) (by omega)
  change tap A b k (Ymap A (N.v j))=_ at test
  rw [N.Yshift j (by omega),map_add,map_smul,smul_eq_mul,
    beta_one_newton_chain_read N ha k j,beta_one_newton_chain_read N ha k (j+1),
    beta_one_newton_chain_read N ha (k+1) j] at test
  exact test

/-- In the live unmarked chain, paid commutator cancellation gives
all intermediate raw scalar reads zero. No shift inverse beyond
the previously forced reciprocal equalities is taken here. -/
theorem beta_one_newton_interior_zero (N : NativeNewtonFrame A b 5 h 0 u)
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasBetaOrder 1 r A b) (paid : 11≤r)
    (hu : u∈treeSpace A 5)
    (nz : ∀ j,j<5 → N.a j≠0)
    (forced : ∀ j,j<5 → ((1+(5-j):ℕ):K)*N.a j=1) :
    ∀ k,1≤k → k<5 → N.γ 0 k=0 := by
  let y (j : ℕ) := physicalY A (10+j)
  let a := N.a
  let γ := N.γ 0
  have shiftA (j : ℕ) : mat A (N.v j)=a j•N.v (j+1) := by
    have no : N.e j=0 := N.noExtra (Or.inl rfl) j
    simpa only [a,no,zero_smul,add_zero] using N.Ashift j
  have readA (j : ℕ) : tap A b 0 (mat A (N.v j))=a j*γ (j+1) := by
    rw [shiftA,map_smul,smul_eq_mul]
  have readY (j : ℕ) (cap : j<5) :
      tap A b 0 (Ymap A (N.v j))=y j*γ j+γ (j+1) := by
    rw [N.Yshift j cap,map_add,map_smul,smul_eq_mul]
  intro k kp kl
  let j := k-1
  have jk : j+1=k := by dsimp [j];omega
  have jl : j<5 := by omega
  have jnext : j+1<5 := by omega
  have coeff : a (j+1)-a j-a j*a (j+1)=0 := by
    have p := forced j jl
    have q := forced (j+1) jnext
    let t : ℕ := 1+(5-(j+1))
    have e : ((1+(5-j):ℕ):K)=(t:K)+1 := by
      calc
        _ = ((t+1:ℕ):K) := by congr 1;dsimp [t];omega
        _ = _ := by simp only [Nat.cast_add,Nat.cast_one]
    rw [e] at p
    change ((t:K)+1)*a j=1 at p
    change (t:K)*a (j+1)=1 at q
    linear_combination a j*q-a (j+1)*p
  have AY : tap A b 0 (mat A (Ymap A (N.v j)))=
      y j*a j*γ (j+1)+a (j+1)*γ (j+2) := by
    rw [N.Yshift j jl,map_add,map_smul,map_add,map_smul,smul_eq_mul,readA,readA]
    dsimp only [y]
    ring
  have YA : tap A b 0 (Ymap A (mat A (N.v j)))=
      a j*(y (j+1)*γ (j+1)+γ (j+2)) := by
    rw [shiftA,map_smul,map_smul,smul_eq_mul,readY (j+1) jnext]
  have AA : tap A b 0 (mat A (mat A (N.v j)))=a j*a (j+1)*γ (j+2) := by
    rw [shiftA,map_smul,map_smul,smul_eq_mul,readA,mul_assoc]
  have clean := beta_tap_clock_commutator ho (k:=0) (N.paid hu jl.le) (by omega)
  rw [clockCommutator,map_sub,map_sub,AY,YA,AA] at clean
  have z : a j*(y j-y (j+1))*γ (j+1)=0 := by
    linear_combination clean-γ (j+2)*coeff
  have gap : y j-y (j+1)≠0 := by
    apply sub_ne_zero.mpr
    intro eq
    have no := N.distinct j (j+1) jl.le jnext.le eq
    omega
  have good := (mul_eq_zero.mp z).resolve_left (mul_ne_zero (nz j jl) gap)
  rwa [jk] at good

#print axioms beta_one_newton_chain_read
#print axioms beta_one_newton_chain_paid
#print axioms beta_one_newton_interior_zero

end
end RKResearch.Certified.Graded.WeightedNative
end
