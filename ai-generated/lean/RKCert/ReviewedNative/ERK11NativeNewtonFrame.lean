module
public import RKCert.ReviewedNative.ERK11NativeDetectorNewton
public import RKCert.ReviewedNative.ERK11NewtonScalar
public import RKCert.ReviewedNative.ERKWeightedNineStageFloor

@[expose] public section

/-! # Genuine native Newton-chain with the literal terminal coordinate -/
namespace RKResearch.Certified.Graded.ERK11BudgetFive
open RKResearch ERK11PaidPrefix Reverse
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
variable {A : Matrix (Fin 16) (Fin 16) K} {b u : Fin 16→K} {L : ℕ}

lemma endCoord_mat_zero (ha : ∀ i j,i≤j→A i j=0) : mat A (endCoord K)=0 :=
  (coordinate_last_late.mat ha).all_zero le_rfl

lemma endCoord_tap_zero (ha : ∀ i j,i≤j→A i j=0) {k : ℕ} (pos : 1≤k) :
    tap A b k (endCoord K)=0 := coordinate_last_late.tap_zero ha k (by omega)

lemma endCoord_Y : Ymap A (endCoord K)=reflectedClock A (Fin.last 15)•endCoord K := by
  ext i
  by_cases eq : i=Fin.last 15
  · subst i
    rfl
  · have ii : i.val<15 := by
      have h := i.isLt
      have zz : i.val≠15 := fun e=>eq (Fin.ext e)
      omega
    have z := coordinate_last_late (K:=K) (s:=15) i ii
    simp only [diag_apply,Pi.smul_apply,smul_eq_mul,z,mul_zero]

/-- A distinct detector tail extends at most by the real final column.
All other Newton vectors are literal rooted stage data. -/
structure NativeNewtonFrame (A : Matrix (Fin 16) (Fin 16) K) (b : Fin 16→K)
    (L : ℕ) (ℓ ℓ₀ u : Fin 16→K) where
  low : 4≤L
  high : L≤5
  chart : NativeClockChart A b L ℓ ℓ₀
  v : ℕ→(Fin 16→K)
  a : ℕ→K
  e : ℕ→K
  initial : v 0=u
  physical : ∀ j,j≤L → v j=detectorNewton A u j
  after : ∀ j,L<j → v j=endCoord K
  chronology : ∀ j,j≤L → LateAt (10+j) (v j)
  leading : ∀ j (h : j≤L),v j (detectorIndex L high ⟨j,by omega⟩)≠0
  distinct : ∀ i j,i≤L → j≤L → physicalY A (10+i)=physicalY A (10+j) → i=j
  Ashift : ∀ j,mat A (v j)=a j•v (j+1)+e j•endCoord K
  noExtra : L=5 ∨ ℓ₀ (Fin.last 15)≠0 → ∀ j,e j=0
  zeroFiveLast : L=5 → a L=0
  Yshift : ∀ j,j<L → Ymap A (v j)=physicalY A (10+j)•v j+v (j+1)

set_option maxHeartbeats 2500000 in
noncomputable def build_native_newton_frame
    (ha : ∀ i j,i≤j→A i j=0) (lo : 4≤L) (hi : L≤5)
    {ℓ ℓ₀ : Fin 16→K} (chart : NativeClockChart A b L ℓ ℓ₀)
    (dist : Function.Injective (fun a : Fin (L+1)=>reflectedClock A (detectorIndex L hi a)))
    (supp : ∀ i : Fin 16,10+L+1 ≤ i.val → ℓ i=0)
    (dLive : ∀ a,ℓ (detectorIndex L hi a)≠0) (uLive : ∀ a,u (detectorIndex L hi a)≠0)
    (uh : u∈treeSpace A 5) (ul : LateAt 10 u) : NativeNewtonFrame A b L ℓ ℓ₀ u := by
  classical
  let V (j : ℕ) := if j≤L then detectorNewton A u j else endCoord K
  have shift (j : ℕ) (h : j<L) := detectorNewton_actual_shift ha lo hi h chart dist supp dLive uLive uh ul
  let shiftA (j : ℕ) (h : j<L) : K := (shift j h).choose
  let shiftE (j : ℕ) (h : j<L) : K := (shift j h).choose_spec.choose
  let α (j : ℕ) := if h : j<L then shiftA j h else if j=L then (mat A (detectorNewton A u L)) (Fin.last 15) else 0
  let ϵ (j : ℕ) := if h : j<L then shiftE j h else 0
  have pos (j : ℕ) (h : j≤L) : V j=detectorNewton A u j := if_pos h
  have neg (j : ℕ) (h : L<j) : V j=endCoord K := if_neg (by omega)
  refine ⟨lo,hi,chart,V,α,ϵ,?_,pos,neg,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [pos 0 (by omega)]
    rfl
  · intro j hj
    rw [pos j hj]
    exact detectorNewton_late ul (by omega)
  · intro j hj
    rw [pos j hj]
    exact detectorNewton_live hi dist uLive j _ le_rfl
  · intro i j il jl eq
    have ip : 10+i<16 := by omega
    have jp : 10+j<16 := by omega
    rw [physicalY_at A _ ip,physicalY_at A _ jp] at eq
    have w := congrArg Fin.val (dist (a₁:=⟨i,by omega⟩) (a₂:=⟨j,by omega⟩) eq)
    exact w
  · intro j
    by_cases p : j<L
    · rw [pos j (by omega),pos (j+1) (by omega)]
      simp only [α,ϵ,dif_pos p]
      exact (shift j p).choose_spec.choose_spec.1
    · by_cases e : j=L
      · subst j
        rw [pos L le_rfl,neg (L+1) (by omega)]
        simp only [α,ϵ,dif_neg (by omega : ¬ L<L),ite_true,zero_smul,add_zero]
        exact lastCoord_repr_of_late15 (((detectorNewton_late ul (j:=L) (by omega)).mat ha).mono (by omega))
      · rw [neg j (by omega),endCoord_mat_zero ha]
        simp only [α,ϵ,dif_neg p,ite_eq_right e,zero_smul,add_zero]
  · intro alt j
    by_cases eq : j<L
    · simpa only [ϵ,dif_pos eq] using (shift j eq).choose_spec.choose_spec.2 alt
    · simp only [ϵ,dif_neg eq]
  · intro full
    simp only [α,dif_neg (by omega : ¬ L<L),ite_true]
    exact congrFun (((detectorNewton_late ul (j:=L) (by omega)).mat ha).all_zero (by omega)) (Fin.last 15)
  · intro j lj
    rw [pos j (by omega),pos (j+1) (by omega)]
    change Ymap A (detectorNewton A u j) = physicalY A (10+j)•detectorNewton A u j+
      (Ymap A (detectorNewton A u j)-physicalY A (10+j)•detectorNewton A u j)
    abel

variable {ℓ ℓ₀ : Fin 16→K}

lemma NativeNewtonFrame.paid (N : NativeNewtonFrame A b L ℓ ℓ₀ u) (uh : u∈treeSpace A 5)
    {j : ℕ} (h : j≤L) : N.v j∈treeSpace A (5+j) := by
  rw [N.physical _ h]
  exact detectorNewton_paid uh _

lemma NativeNewtonFrame.endY (N : NativeNewtonFrame A b L ℓ ℓ₀ u) (uh : u∈treeSpace A 5)
    (loc : ℓ₀ (Fin.last 15)≠0) : Ymap A (N.v L)=physicalY A (10+L)•N.v L := by
  let w := Ymap A (N.v L)-physicalY A (10+L)•N.v L
  have late : LateAt 15 w := ((N.chronology L le_rfl).Y_head (by have :=N.high;omega)).mono (by have :=N.low;omega)
  have eq : row ℓ₀ (N.v L)=0 := (N.chart.top _).mp (Submodule.mem_sup_left (N.paid uh le_rfl))
  have z : row ℓ₀ w=0 := by
    rw [show w=_ from rfl,map_sub,map_smul,N.chart.localized,eq,mul_zero,smul_zero,sub_zero]
  have repr := lastCoord_repr_of_late15 late
  rw [repr,map_smul,smul_eq_mul,row_coordinate] at z
  have died := (mul_eq_zero.mp z).resolve_right loc
  have ze : w=0 := by rw [repr,died,zero_smul]
  exact sub_eq_zero.mp ze

abbrev NativeNewtonFrame.γ (N : NativeNewtonFrame A b L ℓ ℓ₀ u) (m : ℕ) (j : ℕ) := tap A b m (N.v j)

/-- Native output of the chain agrees with its recursively retained
read even in the augmented chart. The only allowed added mode is the
literal final coordinate, which every positive tap kills. -/
theorem NativeNewtonFrame.read (N : NativeNewtonFrame A b L ℓ ℓ₀ u)
    (ha : ∀ i j,i≤j→A i j=0) (m : ℕ)
    (domain : (L=5 ∨ ℓ₀ (Fin.last 15)≠0) ∨ 1≤m) :
    ∀ k j,tap A b (m+k) (N.v j)=chainRead N.a (N.γ m) k j := by
  intro k
  induction k with
  | zero => intro j; rfl
  | succ k ih =>
    intro j
    rw [show m+(k+1)=m+k+1 by omega,tap_succ,N.Ashift,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have z : N.e j*tap A b (m+k) (endCoord K)=0 := by
      rcases domain with pure|shift
      · rw [N.noExtra pure,zero_mul]
      · rw [endCoord_tap_zero ha (by omega),mul_zero]
    rw [z,add_zero,ih,chainRead]

/-- One-clock payments for the actual sequence and original `HasOrder`.
The grade is `5+j`, and the cost is exactly `m+k+1`. -/
theorem NativeNewtonFrame.clock_paid (N : NativeNewtonFrame A b L ℓ ℓ₀ u)
    (ha : ∀ i j,i≤j→A i j=0) (ho : HasOrder 11 A b) (uh : u∈treeSpace A 5)
    (m : ℕ) (domain : (L=5 ∨ ℓ₀ (Fin.last 15)≠0) ∨ 1≤m)
    (j k : ℕ) (jl : j<L) (fee : m+j+k+1≤5) :
    physicalY A (10+j)*chainRead N.a (N.γ m) k j+chainRead N.a (N.γ m) k (j+1)=
      ((m+k+1:ℕ):K)*chainRead N.a (N.γ m) (k+1) j := by
  have e := tap_one_reflected_clock ho (k:=m+k) (j:=5+j) (N.v j) (N.paid uh (by omega)) (by omega)
  change tap A b (m+k) (Ymap A (N.v j))=_ at e
  rw [N.Yshift _ jl,map_add,map_smul,smul_eq_mul,N.read ha m domain k j,N.read ha m domain k (j+1),
    show m+k+1=m+(k+1) by omega,N.read ha m domain (k+1) j] at e
  exact e

end
end RKResearch.Certified.Graded.ERK11BudgetFive
