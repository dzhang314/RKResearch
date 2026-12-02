module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Field.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! Block coordinates at singleton roots and split monic quadratics.
Multiplication is performed modulo each actual quadratic. The inverse
coordinate change divides only the difference within the same pair. -/
namespace RKResearch.Certified.QuadraticPairStage

abbrev Slot (S D : Type*) := S⊕(D×Bool)

variable {S D R : Type*} [CommRing R]

def component : Slot S D→S⊕D
  | .inl s => .inl s
  | .inr (d,_) => .inr d

def unitSlots : Slot S D→R
  | .inl _ => 1
  | .inr (_,false) => 1
  | .inr (_,true) => 0

def timesSlots (p s : D→R) (x y : Slot S D→R) : Slot S D→R
  | .inl i => x (.inl i)*y (.inl i)
  | .inr (d,false) => x (.inr (d,false))*y (.inr (d,false))-p d*x (.inr (d,true))*y (.inr (d,true))
  | .inr (d,true) => x (.inr (d,true))*y (.inr (d,false))+x (.inr (d,false))*y (.inr (d,true))+
      s d*x (.inr (d,true))*y (.inr (d,true))

theorem times_comm (p s : D→R) (x y : Slot S D→R) :
    timesSlots p s x y=timesSlots p s y x := by
  funext i
  rcases i with i|⟨d,b⟩
  · exact mul_comm _ _
  · cases b <;> simp only [timesSlots] <;> ring

theorem times_add_left (p s : D→R) (x y z : Slot S D→R) :
    timesSlots p s (x+y) z=timesSlots p s x z+timesSlots p s y z := by
  funext i
  rcases i with i|⟨d,b⟩
  · exact add_mul _ _ _
  · cases b <;> simp only [timesSlots,Pi.add_apply] <;> ring

theorem times_smul_left (p s : D→R) (r : R) (x y : Slot S D→R) :
    timesSlots p s (r • x) y=r • timesSlots p s x y := by
  funext i
  rcases i with i|⟨d,b⟩
  · exact mul_assoc _ _ _
  · cases b <;> simp only [timesSlots,Pi.smul_apply,smul_eq_mul] <;> ring

theorem times_add_right (p s : D→R) (x y z : Slot S D→R) :
    timesSlots p s x (y+z)=timesSlots p s x y+timesSlots p s x z := by
  rw [times_comm p s x (y+z),times_add_left,times_comm p s y x,times_comm p s z x]

theorem times_smul_right (p s : D→R) (r : R) (x y : Slot S D→R) :
    timesSlots p s x (r • y)=r • timesSlots p s x y := by
  rw [times_comm p s x (r • y),times_smul_left,times_comm p s y x]

def evalSlots (u v : D→R) (x : Slot S D→R) : Slot S D→R
  | .inl s => x (.inl s)
  | .inr (d,b) => x (.inr (d,false))+(if b then v d else u d)*x (.inr (d,true))

theorem eval_unit (u v : D→R) : evalSlots u v (unitSlots (S:=S))=1 := by
  funext i
  rcases i with i|⟨d,b⟩
  · rfl
  · simp [evalSlots,unitSlots]

theorem eval_times (p s u v : D→R) (hp : ∀ d,u d*v d=p d) (hs : ∀ d,u d+v d=s d)
    (x y : Slot S D→R) :
    evalSlots u v (timesSlots p s x y)=evalSlots u v x*evalSlots u v y := by
  funext i
  rcases i with i|⟨d,b⟩
  · rfl
  · cases b <;> simp only [evalSlots,Bool.false_eq_true,ite_false,ite_true,
      timesSlots,Pi.mul_apply,← hp d,← hs d] <;> ring

variable {F : Type*} [Field F]

def interpSlots (u v : D→F) (x : Slot S D→F) : Slot S D→F
  | .inl s => x (.inl s)
  | .inr (d,false) => (v d/(v d-u d))*x (.inr (d,false))+(-u d/(v d-u d))*x (.inr (d,true))
  | .inr (d,true) => (-1/(v d-u d))*x (.inr (d,false))+(1/(v d-u d))*x (.inr (d,true))

theorem interp_eval (u v : D→F) (live : ∀ d,u d≠v d) (x : Slot S D→F) :
    interpSlots u v (evalSlots u v x)=x := by
  funext i
  rcases i with i|⟨d,b⟩
  · rfl
  · have hd : v d-u d≠0 := sub_ne_zero.mpr (Ne.symm (live d))
    cases b <;> simp only [interpSlots,evalSlots,Bool.false_eq_true,ite_false,ite_true] <;>
      field_simp [hd] <;> ring

theorem eval_interp (u v : D→F) (live : ∀ d,u d≠v d) (x : Slot S D→F) :
    evalSlots u v (interpSlots u v x)=x := by
  funext i
  rcases i with i|⟨d,b⟩
  · rfl
  · have hd : v d-u d≠0 := sub_ne_zero.mpr (Ne.symm (live d))
    cases b <;> simp only [interpSlots,evalSlots,Bool.false_eq_true,ite_false,ite_true] <;>
      field_simp [hd] <;> ring

end RKResearch.Certified.QuadraticPairStage
