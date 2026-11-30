module
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Fixed-size resultants on finite coefficient lists

A finite root evaluates the literal shifted rows to zero. No exact degree
or leading-coefficient requirement is built into this implication. A
separate nonzero residue determinant can instead forbid all common roots
after an injective scalar extension. -/
namespace RKResearch.Certified.CoefficientResultant

open scoped Matrix BigOperators

variable {R S K : Type*} [CommRing R]

/-- Ascending coefficient list, with its length and degree bound in the type. -/
def evalCoeffs {n : ℕ} (a : Fin (n+1) → R) (x : R) : R :=
  ∑ i : Fin (n+1), a i*x^i.val

/-- Value of an ascending coefficient at the specified shift. -/
def shiftedCoeff {n : ℕ} (a : Fin (n+1) → R) (shift j : ℕ) : R :=
  if h : shift ≤ j ∧ j ≤ shift+n then a ⟨j-shift,by omega⟩ else 0

/-- Literal shifted rows; this is the transpose orientation of the
standard ascending Sylvester matrix. Both bounds remain fixed. -/
def fixedSylvester {d e : ℕ} (a : Fin (d+1) → R) (b : Fin (e+1) → R) :
    Matrix (Fin (d+e)) (Fin (d+e)) R :=
  fun i j => i.addCases (fun t : Fin d => shiftedCoeff b t.val j.val)
    (fun t : Fin e => shiftedCoeff a t.val j.val)

def fixedResultant {d e : ℕ} (a : Fin (d+1) → R) (b : Fin (e+1) → R) : R :=
  (fixedSylvester a b).det

lemma shifted_eval {n len : ℕ} (a : Fin (n+1) → R) (x : R) (s : ℕ)
    (hs : s+n<len) :
    (∑ j : Fin len, shiftedCoeff a s j.val*x^j.val)=x^s*evalCoeffs a x := by
  classical
  let emb : Fin (n+1) ↪ Fin len :=
    ⟨fun i => ⟨s+i.val,by have := i.isLt; omega⟩,fun i j e =>
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩
  let f : Fin len → R := fun j => shiftedCoeff a s j.val*x^j.val
  have outside (j : Fin len) (notmem : j∉Finset.univ.map emb) : f j=0 := by
    have hn : ¬ (s≤j.val ∧ j.val≤s+n) := by
      rintro ⟨l,r⟩
      let i : Fin (n+1) := ⟨j.val-s,by omega⟩
      have eq : emb i=j := Fin.ext (by change s+(j.val-s)=j.val; omega)
      exact notmem (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,eq⟩)
    change shiftedCoeff a s j.val*x^j.val=0
    rw [shiftedCoeff,dite_eq_right hn,zero_mul]
  have trimmed : (∑ j ∈ Finset.univ.map emb, f j)=(∑ j : Fin len, f j) :=
    Finset.sum_subset (Finset.subset_univ _) (fun j _ h => outside j h)
  change (∑ j : Fin len, f j)=_
  rw [←trimmed,Finset.sum_map,evalCoeffs,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have k : s≤s+i.val ∧ s+i.val≤s+n := by have := i.isLt; omega
  have v : f (emb i)=a i*x^(s+i.val) := by
    change shiftedCoeff a s (s+i.val)*x^(s+i.val)=_
    rw [shiftedCoeff,dite_eq_left k]
    congr 2
    exact Fin.ext (by change s+i.val-s=i.val; omega)
  rw [v,pow_add]
  ring

theorem det_zero_of_kernel_coordinate_one {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (y : Fin n → R) (i : Fin n)
    (hi : y i=1) (ker : M *ᵥ y=0) : M.det=0 := by
  calc
    M.det=(M.det • y) i := by simp [hi]
    _=((M.det • (1:Matrix (Fin n) (Fin n) R)) *ᵥ y) i := by
      rw [Matrix.smul_mulVec,Matrix.one_mulVec]
    _=((M.adjugate*M) *ᵥ y) i := by rw [Matrix.adjugate_mul]
    _=(M.adjugate *ᵥ (M *ᵥ y)) i := by rw [Matrix.mulVec_mulVec]
    _=0 := by rw [ker,Matrix.mulVec_zero]; rfl

/-- A true common finite root kills the fixed determinant even with degree
drops. The nonempty fixed size only excludes the empty determinant case. -/
theorem fixedResultant_eq_zero_of_common_root {d e : ℕ}
    (a : Fin (d+1) → R) (b : Fin (e+1) → R) (hs : 0<d+e) (x : R)
    (ha : evalCoeffs a x=0) (hb : evalCoeffs b x=0) :
    fixedResultant a b=0 := by
  let M := fixedSylvester a b
  let y : Fin (d+e) → R := fun j => x^j.val
  have ker : M *ᵥ y=0 := by
    funext i
    change ((fixedSylvester a b) *ᵥ fun j : Fin (d+e) => x^j.val) i=0
    induction i using Fin.addCases with
    | left i =>
      simp only [Matrix.mulVec,dotProduct,fixedSylvester,Fin.addCases_left]
      rw [shifted_eval b x i.val (by have := i.isLt; omega),hb,mul_zero]
    | right i =>
      simp only [Matrix.mulVec,dotProduct,fixedSylvester,Fin.addCases_right]
      rw [shifted_eval a x i.val (by have := i.isLt; omega),ha,mul_zero]
  exact det_zero_of_kernel_coordinate_one M y ⟨0,hs⟩ (pow_zero x) ker

variable [CommRing S]

lemma shiftedCoeff_map {n : ℕ} (φ : R →+* S) (a : Fin (n+1) → R) (s j : ℕ) :
    shiftedCoeff (fun i => φ (a i)) s j=φ (shiftedCoeff a s j) := by
  unfold shiftedCoeff
  split <;> simp_all

theorem fixedResultant_map {d e : ℕ} (φ : R →+* S)
    (a : Fin (d+1) → R) (b : Fin (e+1) → R) :
    fixedResultant (fun i => φ (a i)) (fun i => φ (b i))=φ (fixedResultant a b) := by
  have h : fixedSylvester (fun i => φ (a i)) (fun i => φ (b i))=
      φ.mapMatrix (fixedSylvester a b) := by
    ext i j
    induction i using Fin.addCases <;>
      simp only [fixedSylvester,RingHom.mapMatrix_apply,Matrix.map_apply,Fin.addCases_left,Fin.addCases_right,
        shiftedCoeff_map]
  unfold fixedResultant
  rw [h,←RingHom.map_det]

variable [CommRing K]

/-- Reusable finite coefficient transfer: a nonzero determinant in a
residue ring certifies absence of common roots over any injective
coefficient extension. The candidate root is never specialized. -/
theorem no_common_root_of_residue_resultant {d e : ℕ}
    (a : Fin (d+1) → R) (b : Fin (e+1) → R) (hs : 0<d+e)
    (residue : R →+* S) (embed : R →+* K) (emb : Function.Injective embed)
    (cert : fixedResultant (fun i => residue (a i)) (fun i => residue (b i))≠0)
    (x : K) :
    ¬ (evalCoeffs (fun i => embed (a i)) x=0 ∧ evalCoeffs (fun i => embed (b i)) x=0) := by
  rintro ⟨ha,hb⟩
  have target := fixedResultant_eq_zero_of_common_root
    (fun i => embed (a i)) (fun i => embed (b i)) hs x ha hb
  rw [fixedResultant_map,←map_zero embed] at target
  have zero := emb target
  exact cert (by rw [fixedResultant_map,zero,map_zero])

#print axioms fixedResultant_eq_zero_of_common_root
#print axioms no_common_root_of_residue_resultant

end RKResearch.Certified.CoefficientResultant
end
