module
public import RKCert.NearOrder.ExactSpineThirteen
public import RKCert.ReviewedNative.RationalBallContraction
public import RKCert.ReviewedNative.RationalGaussianCheck
import Mathlib.Tactic.FinCases

@[expose] public section
namespace RKCert.NearOrder.ThirteenBallModel

open RKResearch.Certified.RationalBallSecant
open Expr
open scoped Matrix

/-- The thirteen trees in moment-table order. -/
def treeAt : Fin 13 → Tree :=
  ![spineTree 0 0 1,spineTree 0 1 1,spineTree 0 2 1,spineTree 0 3 1,
    spineTree 0 0 2,spineTree 0 1 2,spineTree 0 2 2,
    spineTree 1 1 1,spineTree 1 2 1,spineTree 1 0 2,spineTree 1 1 2,
    spineTree 2 1 1,spineTree 2 0 2]

theorem treeAt_mem (i : Fin 13) : treeAt i ∈ thirteenSpineTrees 5 := by
  fin_cases i <;> decide

theorem mem_treeAt (t : Tree) (h : t∈thirteenSpineTrees 5) : ∃ i,treeAt i=t := by
  simp only [thirteenSpineTrees,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ |
    exact ⟨3,by decide⟩ | exact ⟨4,by decide⟩ | exact ⟨5,by decide⟩ |
    exact ⟨6,by decide⟩ | exact ⟨7,by decide⟩ | exact ⟨8,by decide⟩ |
    exact ⟨9,by decide⟩ | exact ⟨10,by decide⟩ | exact ⟨11,by decide⟩ | exact ⟨12,by decide⟩

def stageExpr {n : ℕ} (A : Matrix (Fin 5) (Fin 5) (Expr n)) : Tree→Fin 5→Expr n
  | .leaf,_ => .const 1
  | .attach child root,i =>
    .mul (sumExpr 5 (fun j=>.mul (A i j) (stageExpr A child j))) (stageExpr A root i)

theorem eval_stage {n : ℕ} (A : Matrix (Fin 5) (Fin 5) (Expr n)) (x : Fin n→ℝ)
    (t : Tree) (i : Fin 5) :
    eval x (stageExpr A t i)=stageWeight (fun i j=>eval x (A i j)) t i := by
  induction t generalizing i with
  | leaf => simp [stageExpr,eval,stageWeight]
  | attach child root hc hr =>
    simp [stageExpr,eval,eval_sumExpr,stageWeight,hc,hr]

def tableau (z : Fin 14→Expr 12) : Matrix (Fin 5) (Fin 5) (Expr 12) :=
  !![0,0,0,0,0;z 0,0,0,0,0;z 1,z 2,0,0,0;
     z 3,z 4,z 5,0,0;z 6,z 7,z 8,z 9,0]

def weights (z : Fin 14→Expr 12) : Fin 5→Expr 12 :=
  ![.add (.const 1) (.neg (sumExpr 4 (fun i=>z (Fin.natAdd 10 i)))),z 10,z 11,z 12,z 13]

def residual (z : Fin 14→Expr 12) (t : Tree) : Expr 12 :=
  .add (sumExpr 5 (fun i=>.mul (weights z i) (stageExpr (tableau z) t i)))
    (.const (-(1/(t.density:ℚ))))

theorem eval_residual (z : Fin 14→Expr 12) (x : Fin 12→ℝ) (t : Tree) :
    eval x (residual z t) =
      weight (fun i j=>eval x (tableau z i j)) (fun i=>eval x (weights z i)) t -
        1/(t.density:ℝ) := by
  simp only [residual,eval,eval_sumExpr,eval_stage,weight,Rat.cast_neg,Rat.cast_div,
    Rat.cast_one,Rat.cast_natCast,sub_eq_add_neg]

def system (dropped : Fin 13) (z : Fin 14→Expr 12) (i : Fin 12) : Expr 12 :=
  residual z (treeAt (dropped.succAbove i))

/-- A zero of the twelve residuals is a genuine five-stage explicit tableau
satisfying the twelve undeleted tree conditions. -/
theorem realization (dropped : Fin 13) (z : Fin 14→Expr 12) (x : Fin 12→ℝ)
    (h : evalMap (system dropped z) x=0) :
    ∃ A : Fin 5→Fin 5→ℝ, ∃ b : Fin 5→ℝ,
      StrictLower A ∧ (∑ i,b i)=1 ∧
      ∀ i : Fin 13,i≠dropped→((treeAt i).density:ℝ)*weight A b (treeAt i)=1 := by
  refine ⟨fun i j=>eval x (tableau z i j),fun i=>eval x (weights z i),?_,?_,?_⟩
  · intro i j hij
    have ez : eval x (0:Expr 12)=0 := by change ((0:ℚ):ℝ)=0; simp
    fin_cases i <;> fin_cases j <;> simp_all [tableau,ez]
  · simp [Fin.sum_univ_succ,weights,eval,eval_sumExpr]
    ring
  · intro i hi
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
    have he := congrFun h j
    change eval x (residual z (treeAt (dropped.succAbove j)))=0 at he
    rw [eval_residual,sub_eq_zero] at he
    rw [he]
    have hpos : (0:ℝ)<(treeAt (dropped.succAbove j)).density := by
      exact_mod_cast Tree.density_pos _
    field_simp

end RKCert.NearOrder.ThirteenBallModel
