module

public import RKCert.ReviewedNative.FiniteScaledOrderCheck
public import RKResearch.ERK
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import all Init.Data.List.Basic

@[expose] public section
namespace RKResearch.Certified.FiveStageFifteen
open RKResearch RKResearch.FiniteRootedTree
open scoped Matrix BigOperators

def AInt : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0,0,0,0,0;7000,0,0,0,0;2625,7875,0,0,0;
      22176,-81648,84672,0,0;-149625,637875,-513000,56250,0]
def bInt : Fin 5→ℤ := ![35,0,162,125,14]

def A : Matrix (Fin 5) (Fin 5) ℚ :=
  Matrix.of fun i j => (AInt i j : ℚ)/31500
def b : Fin 5→ℚ := fun i=>(bInt i : ℚ)/336

theorem explicit : ERK A := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [A,AInt]

/-- Directly test every constructor presentation, retaining the two
exceptional weights as their exact rational residuals. -/
def check : Bool :=
  (List.range 5).all fun n => (treesOfOrderSucc n).all fun t =>
    let v := ((t.factorial:ℕ):ℚ) * (b ⬝ᵥ Φ t A)
    if n=4 ∧ (t.factorial:ℕ)=120 then decide (v=4/3)
    else if n=4 ∧ (t.factorial:ℕ)=30 then decide (v=11/12)
    else decide (v=1)

theorem check_true : check=true := by decide +kernel

theorem exact_conditions (t : FiniteRootedTree) (ht : (t.order:ℕ)≤5) :
    ((t.factorial:ℕ):ℚ)*(b ⬝ᵥ Φ t A)=
      if (t.order:ℕ)=5 ∧ (t.factorial:ℕ)=120 then 4/3
      else if (t.order:ℕ)=5 ∧ (t.factorial:ℕ)=30 then 11/12
      else 1 := by
  have h := check_true
  unfold check at h
  have hp := t.order.pos
  have hn : (t.order:ℕ)-1<5 := by omega
  have hm : t∈treesOfOrderSucc ((t.order:ℕ)-1) :=
    (mem_treesOfOrderSucc _ _).2 (by omega)
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_range.mpr hn)) t hm
  dsimp only at hh
  have he : (t.order:ℕ)-1=4 ↔ (t.order:ℕ)=5 := by omega
  simp only [he] at hh
  split_ifs at hh ⊢ <;> simp_all

/-- The integer row target includes a factor 12, so both exceptional
conditions can be transported without field division. -/
def target (t : FiniteRootedTree) : ℤ :=
    if (t.order:ℕ)=5 ∧ (t.factorial:ℕ)=120 then 16
    else if (t.order:ℕ)=5 ∧ (t.factorial:ℕ)=30 then 11 else 12

def checkInt : Bool :=
  (List.range 5).all fun n => (treesOfOrderSucc n).all fun t =>
    decide (12*((t.factorial:ℕ):ℤ)*(bInt ⬝ᵥ Φ t AInt) =
      target t*336*31500^((t.order:ℕ)-1))

theorem checkInt_true : checkInt=true := by decide +kernel

theorem int_exact_conditions (t : FiniteRootedTree) (ht : (t.order:ℕ)≤5) :
    12*((t.factorial:ℕ):ℤ)*(bInt ⬝ᵥ Φ t AInt) =
      target t*336*31500^((t.order:ℕ)-1) := by
  have h := checkInt_true
  unfold checkInt at h
  have hp := t.order.pos
  have hn : (t.order:ℕ)-1<5 := by omega
  have hm : t∈treesOfOrderSucc ((t.order:ℕ)-1) :=
    (mem_treesOfOrderSucc _ _).2 (by omega)
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_range.mpr hn)) t hm)

/-- The same partial-order certificate over any ring in which the
two denominators are units, without requiring rational field structure. -/
theorem transport {R : Type*} [CommRing R] (U : Matrix (Fin 5) (Fin 5) R)
    (w : Fin 5→R)
    (hA : AInt.map (Int.castRingHom R)=(31500:R) • U)
    (hb : (Int.castRingHom R) ∘ bInt=(336:R) • w)
    (hd : IsUnit (31500:R)) (he : IsUnit (336:R))
    (t : FiniteRootedTree) (ht : (t.order:ℕ)≤5) :
    12*((t.factorial:ℕ):R)*(w ⬝ᵥ Φ t U)=(target t:R) := by
  have hn := congrArg (Int.castRingHom R) (int_exact_conditions t ht)
  simp only [map_mul,map_pow,map_natCast,map_ofNat, RingHom.map_dotProduct,
    RKResearch.map_Φ,hA,hb,Φ_matrix_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul] at hn
  have regular := he.isRegular.left.mul (IsLeftRegular.pow ((t.order:ℕ)-1) hd.isRegular.left)
  apply regular
  change ((336:R)*(31500:R)^((t.order:ℕ)-1))*(12*((t.factorial:ℕ):R)*(w ⬝ᵥ Φ t U)) =
    ((336:R)*(31500:R)^((t.order:ℕ)-1))*(target t:R)
  linear_combination hn


#print axioms explicit
#print axioms check_true
#print axioms exact_conditions
#print axioms int_exact_conditions
#print axioms transport
end RKResearch.Certified.FiveStageFifteen
