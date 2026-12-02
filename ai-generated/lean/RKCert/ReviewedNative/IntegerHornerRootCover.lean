module

public import RKCert.ReviewedNative.IntegerPolyRootReplay
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.NormNum

@[expose] public section
/-! A finite characteristic-zero root cover for an explicit family of
Horner polynomials, using only the summed padded degrees. -/
namespace RKResearch.Certified.IntegerPolyRootReplay
namespace RootCover

variable {K : Type*} [Field K]

noncomputable def asPoly (K : Type*) [Field K] : ZP→Polynomial K
  | [] => 0
  | a::p => Polynomial.C (a:K)+Polynomial.X*asPoly K p

theorem read_asPoly (g : K) (p : ZP) :
    (asPoly K p).eval g=eval p g := by
  induction p with
  | nil => simp [asPoly,eval]
  | cons a p ih => simp only [asPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,ih,eval]

theorem asPoly_degree (p : ZP) : (asPoly K p).natDegree≤p.length-1 := by
  induction p with
  | nil => simp [asPoly]
  | cons a p ih =>
    cases p with
    | nil => simp [asPoly]
    | cons b s =>
      rw [asPoly,Polynomial.natDegree_C_add]
      apply (Polynomial.natDegree_mul_le ..).trans
      rw [Polynomial.natDegree_X]
      simp only [List.length_cons] at ih ⊢
      omega

noncomputable def product (K : Type*) [Field K] : List ZP→Polynomial K
  | [] => 1
  | p::ps => asPoly K p*product K ps

def sumBudget (ps : List ZP) := (ps.map (fun p:ZP=>p.length-1)).sum

theorem product_degree (ps : List ZP) : (product K ps).natDegree≤sumBudget ps := by
  induction ps with
  | nil => simp [product,sumBudget]
  | cons p ps ih =>
    exact (Polynomial.natDegree_mul_le ..).trans (Nat.add_le_add (asPoly_degree p) ih)

theorem product_root (g : K) (ps : List ZP) :
    (product K ps).IsRoot g ↔ ∃ p∈ps,eval p g=0 := by
  induction ps with
  | nil => simp [product,Polynomial.IsRoot]
  | cons p ps ih =>
    rw [Polynomial.IsRoot,product,Polynomial.eval_mul,mul_eq_zero,read_asPoly,← Polynomial.IsRoot,ih]
    simp

def headNonzero : ZP→Bool
  | [] => false
  | a::_ => decide (a≠0)

theorem root_finset [CharZero K] (ps : List ZP) (hn : ps.all headNonzero=true) :
    ∃ S : Finset K,S.card≤sumBudget ps ∧ ∀ g,g∈S ↔ ∃ p∈ps,eval p g=0 := by
  classical
  have nz : product K ps ≠ 0 := by
    intro z
    have zr : (product K ps).IsRoot 0 := by simp [z,Polynomial.IsRoot]
    obtain ⟨p,m,e⟩ := (product_root 0 ps).mp zr
    have v:=List.all_eq_true.mp hn p m
    cases p with
    | nil => contradiction
    | cons a p =>
      have aa : a≠0 := of_decide_eq_true v
      have ca : (a:K)≠0 := by exact_mod_cast aa
      exact ca (by simpa only [eval,zero_mul,add_zero] using e)
  refine ⟨(product K ps).roots.toFinset,?_,?_⟩
  · apply (Polynomial.card_le_degree_of_subset_roots (p:=product K ps)
      (Z:=(product K ps).roots.toFinset) ?_).trans (product_degree ps)
    intro x mem
    exact Multiset.mem_toFinset.mp mem
  · intro g
    rw [Multiset.mem_toFinset,Polynomial.mem_roots nz,product_root]

end RootCover
end RKResearch.Certified.IntegerPolyRootReplay
