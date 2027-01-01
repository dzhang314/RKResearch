module
public import RKCert.ReviewedNative.MidpointTreeProfile
public import RKCert.ReviewedNative.FiniteScaledOrderCheck
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section
namespace RKResearch.Certified.MidpointTableauBridge
open RKResearch FiniteRootedTree MidpointTreeProfile
open scoped Matrix
variable {K : Type*} [Field K] [CharZero K]

/-- Unscaled stage row, including the one extra row used in endpoint
smoothing. -/
def row (i : ℕ) (j : ℕ) : K :=
  match i with
  | 0 => 0
  | 1 => if j=0 then 1 else 0
  | i+2 => row i j + if j=i+1 then 2 else 0

def U (k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) K :=
  fun i j => row i.val j.val

def w (k : ℕ) : Fin (k+1) → K :=
  fun j => row k j.val/2+(row (k-1) j.val+row (k+1) j.val)/4

noncomputable def A (k : ℕ) : Matrix (Fin (k+1)) (Fin (k+1)) K := (k:K)⁻¹ • U k
noncomputable def b (k : ℕ) : Fin (k+1) → K := (k:K)⁻¹ • w k

theorem row_zero {i j : ℕ} (h : i≤j) : row (K:=K) i j=0 := by
  induction i using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [row,show j≠0 by omega]
  | more i ih _ =>
    simp [row,ih (by omega),show j≠i+1 by omega]

theorem explicit (k : ℕ) (i j : Fin (k+1)) (h : i≤j) : A (K:=K) k i j=0 := by
  simp [A,U,row_zero (show i.val≤j.val from h)]

/-- A matrix row acts exactly like the discrete primitive on a
sequence restricted to the available stages. -/
theorem row_action (k d : ℕ) (v : ℕ → K) (i : ℕ) (hi : i≤k+1) :
    primitive d v i = (d:K) * ∑ j : Fin (k+1), row i j.val*v j.val := by
  induction i using Nat.twoStepInduction with
  | zero => simp [primitive,row]
  | one =>
    simp only [primitive,row,ite_mul,one_mul,zero_mul]
    have h : (∑ j : Fin (k+1), if j.val=0 then v j.val else 0)=v 0 := by
      rw [Finset.sum_eq_single (0:Fin (k+1))]
      · simp
      · intro j _ hj
        have hne : j.val≠0 := fun he=>hj (Fin.ext (by simpa using he))
        simp [hne]
      · simp
    rw [h]
  | more i ih _ =>
    rw [primitive,ih (by omega)]
    simp only [row,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul]
    let l : Fin (k+1) := ⟨i+1,by omega⟩
    have h : (∑ j : Fin (k+1), if j.val=i+1 then 2*v j.val else 0)=2*v (i+1) := by
      rw [Finset.sum_eq_single l]
      · simp [l]
      · intro j _ hj
        have hne : j.val≠i+1 := fun he=>hj (Fin.ext he)
        simp [hne]
      · simp
    rw [h]
    ring

theorem normalized_tree (k : ℕ) (t : FiniteRootedTree) (i : Fin (k+1)) :
    treeV (K:=K) t i.val = (t.forestFactorial:K)*Φ t (U k) i := by
  induction t generalizing i with
  | leaf => simp [treeV]
  | butcherProduct a u ha hu =>
    simp only [treeV,ha,Φ,Pi.mul_apply,forestFactorial,PNat.mul_coe,Nat.cast_mul]
    rw [row_action k (u.order:ℕ) (treeV u) i.val (by omega)]
    simp only [hu,Matrix.mulVec,dotProduct,U]
    rw [show (∑ j : Fin (k+1), row i.val j.val*((u.forestFactorial:K)*Φ u (U k) j)) =
      (u.forestFactorial:K)*∑ j : Fin (k+1), row i.val j.val*Φ u (U k) j by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring]
    ring

theorem normalized_primitive (k : ℕ) (t : FiniteRootedTree) (i : ℕ) (hi : i≤k+1) :
    treeG (K:=K) t i = (t.factorial:K)*∑ j : Fin (k+1), row i j.val*Φ t (U k) j := by
  rw [treeG,row_action k _ _ _ hi]
  simp only [normalized_tree, factorial,PNat.mul_coe,Nat.cast_mul]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem normalized_output (j : ℕ) (t : FiniteRootedTree) :
    smoothedWeight (K:=K) t j = (t.factorial:K)*(w (2*j) ⬝ᵥ Φ t (U (2*j))) := by
  unfold smoothedWeight
  rw [normalized_primitive (2*j) t _ (by omega), normalized_primitive (2*j) t _ (by omega),
      normalized_primitive (2*j) t _ (by omega)]
  simp only [dotProduct,w,add_mul,Finset.sum_add_distrib,div_mul_eq_mul_div,mul_add]
  simp_rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  ring


/-- The row recurrence is precisely the usual endpoint smoothing. -/
theorem output_row (k : ℕ) (hk : 0<k) (j : Fin (k+1)) :
    w (K:=K) k j = (row k j.val+row (k-1) j.val+(if j.val=k then 1 else 0))/2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  unfold w
  simp only [Nat.succ_sub_one,Nat.succ_eq_add_one,row]
  by_cases he : j.val=n+1 <;> simp [he] <;> ring

/-- The scaled tableau's normalized elementary weight is the
smoothed sequence divided by the substep count to the tree order. -/
theorem elementary_weight (j : ℕ) (t : FiniteRootedTree) :
    (t.factorial:K)*(b (2*j) ⬝ᵥ Φ t (A (2*j))) =
      (((2*j:ℕ):K)⁻¹)^((t.order:ℕ))*smoothedWeight t j := by
  unfold b A
  rw [RKResearch.Certified.Φ_matrix_smul,smul_dotProduct,dotProduct_smul,
    normalized_output]
  simp only [smul_eq_mul]
  have h := t.order.pos
  rw [show (t.order:ℕ)=(t.order:ℕ)-1+1 by omega,pow_succ]
  -- rewriting the exponent only also changes the translated exponent
  have hh : (t.order:ℕ)-1+1-1=(t.order:ℕ)-1 := by omega
  rw [hh]
  ring

end RKResearch.Certified.MidpointTableauBridge
