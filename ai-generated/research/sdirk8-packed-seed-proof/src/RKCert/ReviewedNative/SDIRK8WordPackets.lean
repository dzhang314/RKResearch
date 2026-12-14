module

public import RKCert.ReviewedNative.ACWordOrder
public import RKCert.ReviewedNative.PairedWordCut
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.GroupWithZero.Units.Basic

@[expose] public section

/-! Compare short reflected stage pairings to scalar monomial moments.
No witness arithmetic or polynomial representation enters the cut. -/
namespace RKResearch.Certified.SDIRK8WordPackets

open RKResearch FiniteRootedTree Graded
open RKResearch.Certified.PairedWordCut
open scoped FiniteRootedTree Matrix BigOperators

variable {K : Type _} [Field K]

def step (B : Matrix (Fin 10) (Fin 10) K) (x : Fin 10 → K) :
    Bool → (Fin 10 → K) → Fin 10 → K
  | false, v => B *ᵥ v
  | true, v => v * x

def pull (B : Matrix (Fin 10) (Fin 10) K) (x : Fin 10 → K) (z : K) :
    (Fin 10 → K) → Bool → Fin 10 → K
  | u, false => B *ᵥ u
  | u, true => u * (fun i => z - x i)

def read (b u v : Fin 10 → K) : K :=
  (fun i => b i * u i.rev) ⬝ᵥ v

/-- Order and forest factorial, without storing polynomial coefficients. -/
def modelStep : Bool → ℕ × ℕ → ℕ × ℕ
  | false, (n,f) => (n+1,n*f)
  | true, (n,f) => (n+1,f)

def modelPull (m : ℕ → K) : Bool → ℕ → K
  | false, n => m (n+1) / (n : K)
  | true, n => m (n+1)

def modelRead (m : ℕ → K) (v : ℕ × ℕ) : K := m v.1 / (v.2 : K)

def modelSeed (z : K) (n : ℕ) : K := z^(n-1) / (n : K)

/-- A scalar test on two ends of length at most three, with at most
one middle letter. Neither adjoint nor row sums are built into this test. -/
def EndPacketMatch (B : Matrix (Fin 10) (Fin 10) K)
    (b x : Fin 10 → K) (z : K) : Prop :=
  ∀ (l r : List Bool) (m : Option Bool), l.length ≤ 3 → r.length ≤ 3 →
    read b (l.foldl (pull B x z) 1)
      (m.elim (r.foldr (step B x) 1) (fun a => step B x a (r.foldr (step B x) 1))) =
    modelRead (l.foldl modelPull (modelSeed z))
      (m.elim (r.foldr modelStep (1,1)) (fun a => modelStep a (r.foldr modelStep (1,1))))

variable {B : Matrix (Fin 10) (Fin 10) K} {b x : Fin 10 → K} {z : K}

/-- Only the primitive needs a weighted adjoint check. The reflected
clock pulls through the pairing by pointwise complementation. -/
theorem weighted_adjoint
    (clockMirror : ∀ i, x i + x i.rev = z)
    (primitiveAdjoint : ∀ u v, read b u (B *ᵥ v) = read b (B *ᵥ u) v)
    (u : Fin 10 → K) (a : Bool) (v : Fin 10 → K) :
    read b u (step B x a v) = read b (pull B x z u a) v := by
  cases a with
  | false => exact primitiveAdjoint u v
  | true =>
    change (∑ i, b i*u i.rev*(v i*x i)) = ∑ i, b i*(u i.rev*(z-x i.rev))*v i
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_eq_iff_eq_add.mpr (clockMirror i).symm]
    simp only [mul_assoc, mul_comm (v i) (x i)]

theorem model_adjoint (m : ℕ → K) (a : Bool) (v : ℕ × ℕ) :
    modelRead m (modelStep a v) = modelRead (modelPull m a) v := by
  obtain ⟨n,f⟩ := v
  cases a with
  | false => simp only [modelStep, modelRead, modelPull, Nat.cast_mul, div_div]
  | true => rfl

/-- Lift the tree to both folds at once. The two constructors choose
the letter; there is no auxiliary syntax map or canonical-form assumption. -/
theorem paired_word_of_tree (rowSum : B *ᵥ (1 : Fin 10 → K) = x)
    {t : FiniteRootedTree} (ht : ACWordTree t) :
    ∃ w : List Bool, (t.order : ℕ) = w.length+1 ∧
      w.foldr (step B x) 1 = Φ t B ∧
      w.foldr modelStep (1,1) = ((t.order : ℕ), (t.forestFactorial : ℕ)) := by
  induction ht with
  | leaf => exact ⟨[], rfl, rfl, rfl⟩
  | clock _ ih =>
    obtain ⟨w, ho, hv, hm⟩ := ih
    refine ⟨true :: w, ?_, ?_, ?_⟩ <;>
      simp only [order, forestFactorial, PNat.one_coe, PNat.add_coe, mul_one,
        List.length_cons, List.foldr_cons, hm, hv, ho, step, modelStep, Φ, rowSum]
  | primitive _ ih =>
    obtain ⟨w, ho, hv, hm⟩ := ih
    refine ⟨false :: w, ?_, ?_, ?_⟩ <;>
      simp only [order, forestFactorial, PNat.one_coe, PNat.add_coe, PNat.mul_coe, one_mul,
        List.length_cons, List.foldr_cons, hm, hv, ho, step, modelStep, Φ, Nat.add_comm 1]

/-- The terminal normalized integral contributes the root-order factor. -/
theorem model_tree_weight (z : K) (t : FiniteRootedTree) :
    modelRead (modelSeed z) ((t.order : ℕ), (t.forestFactorial : ℕ)) =
      z^((t.order : ℕ)-1) / ((t.factorial : ℕ) : K) := by
  simp only [modelRead, modelSeed, factorial, PNat.mul_coe, Nat.cast_mul, div_div]

/-- Two length-three packets and the two adjoints recover every scaled
affine word condition through order eight, not unrestricted rooted order. -/
theorem scaled_word_weight_eight [CharZero K]
    {B : Matrix (Fin 10) (Fin 10) K} {b x : Fin 10 → K} {z : K}
    (rowSum : B *ᵥ (1 : Fin 10 → K) = x)
    (clockMirror : ∀ i, x i + x i.rev = z)
    (primitiveAdjoint : ∀ u v, read b u (B *ᵥ v) = read b (B *ᵥ u) v)
    (packet : EndPacketMatch B b x z)
    (t : FiniteRootedTree) (ht : ACWordTree t) (h8 : (t.order : ℕ) ≤ 8) :
    ((t.factorial : ℕ) : K) * (b ⬝ᵥ Φ t B) = z^((t.order : ℕ)-1) := by
  obtain ⟨w, ho, hv, hm⟩ := paired_word_of_tree rowSum ht
  rw [ho] at h8
  have h := read_eq_of_middle_slot (step B x) (pull B x z) (read b)
    modelStep modelPull modelRead (weighted_adjoint clockMirror primitiveAdjoint)
    model_adjoint 1 1 (modelSeed z) (1,1) 3 packet w (Nat.le_of_succ_le_succ h8)
  rw [hv, hm, model_tree_weight] at h
  have hf : ((t.factorial : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt t.factorial.pos)
  rw [mul_comm]
  apply (eq_div_iff hf).mp
  simpa only [read, Pi.one_apply, mul_one] using h

end RKResearch.Certified.SDIRK8WordPackets
