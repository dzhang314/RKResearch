module

public import SDIRKSevenAAPrimaryCoeffProgram
public import SDIRKSevenAAFourProgramFields
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

/-- Evaluate an ascending polynomial coefficient list, allowing the
coefficients themselves to be interpreted by another evaluation. -/
def coeffEval {A K : Type*} [CommRing K] (f : A→K) (x : K) (p : List A) : K :=
  p.foldr (fun a t=>f a+x*t) 0

section Generic
variable {A K : Type*} [Arithmetic A] [CommRing K]
local instance : Arithmetic K := ringArith K

attribute [local simp] ProgramMap.int ProgramMap.add ProgramMap.mul ProgramMap.neg

theorem ev_add (h : ProgramMap A K) (x : K) (p q : List A) :
    coeffEval h.f x (addCoeffs p q)=coeffEval h.f x p+coeffEval h.f x q := by
  induction p generalizing q with
  | nil => simp [addCoeffs,coeffEval]
  | cons a p ih =>
    cases q with
    | nil => simp [addCoeffs,coeffEval]
    | cons b q =>
      change h.f (a+b)+x*coeffEval h.f x (addCoeffs p q)=
        (h.f a+x*coeffEval h.f x p)+(h.f b+x*coeffEval h.f x q)
      rw [ih,h.add]
      ring

theorem ev_neg (h : ProgramMap A K) (x : K) (p : List A) :
    coeffEval h.f x (p.map (fun a=>-a))= -coeffEval h.f x p := by
  induction p with
  | nil => simp [coeffEval]
  | cons a p ih =>
    change h.f (-a)+x*coeffEval h.f x (p.map (fun b=>-b))= -(h.f a+x*coeffEval h.f x p)
    rw [ih,h.neg]
    ring

private theorem ev_scale (h : ProgramMap A K) (x : K) (c : A) (p : List A) :
    coeffEval h.f x (p.map (fun a=>c*a))=h.f c*coeffEval h.f x p := by
  induction p with
  | nil => simp [coeffEval]
  | cons a p ih =>
    change h.f (c*a)+x*coeffEval h.f x (p.map (fun b=>c*b))=h.f c*(h.f a+x*coeffEval h.f x p)
    rw [ih,h.mul]
    ring

theorem ev_product (h : ProgramMap A K) (x : K) (p q : List A) :
    coeffEval h.f x (coeffProduct p q)=coeffEval h.f x p*coeffEval h.f x q := by
  induction p with
  | nil => simp [coeffProduct,coeffEval]
  | cons a p ih =>
    change coeffEval h.f x (addCoeffs (q.map (fun b=>a*b)) (numR 0::coeffProduct p q))=
      (h.f a+x*coeffEval h.f x p)*coeffEval h.f x q
    rw [ev_add,ev_scale]
    change h.f a*coeffEval h.f x q+(h.f (numR 0)+x*coeffEval h.f x (coeffProduct p q))=
      (h.f a+x*coeffEval h.f x p)*coeffEval h.f x q
    rw [ih,h.num]
    have zero : (numR 0:K)=0 := Int.cast_zero
    rw [zero]
    ring

/-- The evaluator is sound for the list-program operations. The
unused total inverse in this program and in its carrier is zero. -/
def coeffListMap (h : ProgramMap A K) (x : K) :
    @ProgramMap (List A) K (listArith A) (ringArith K) := by
  letI : Arithmetic (List A) := listArith A
  refine ⟨coeffEval h.f x,?_,ev_add h x,ev_product h x,ev_neg h x,?_⟩
  · intro n
    change h.f (n:A)+x*0=(n:K)
    rw [h.int,mul_zero,add_zero]
  · intro _
    rfl

end Generic

variable {K : Type*} [CommRing K]

def coeffIntMap (K : Type*) [CommRing K] :
    @ProgramMap Int K coeffIntArith (ringArith K) := by
  letI : Arithmetic Int := coeffIntArith
  letI : Arithmetic K := ringArith K
  refine ⟨fun a=> (a:K),?_,?_,?_,?_,?_⟩
  · intro n
    rfl
  · intro a b
    exact Int.cast_add a b
  · intro a b
    exact Int.cast_mul a b
  · intro a
    exact Int.cast_neg a
  · intro _
    exact Int.cast_zero

def coeffBivMap (z s : K) : @ProgramMap BivCoeff K bivArith (ringArith K) := by
  letI : Arithmetic Int := coeffIntArith
  letI : Arithmetic (List Int) := listArith Int
  exact coeffListMap (coeffListMap (coeffIntMap K) z) s

abbrev coeffBiv (z s : K) (p : BivCoeff) : K :=
  @ProgramMap.f BivCoeff K bivArith (ringArith K) (coeffBivMap z s) p

theorem coeffBivMap_apply (z s : K) (p : BivCoeff) :
    coeffBiv z s p=coeffEval (coeffEval (fun c : Int => (c:K)) z) s p := rfl

theorem coeffEval_of_zero {A : Type*} (f : A→K) (x : K) (p : List A)
    (b : A→Bool) (h : p.all b=true) (zero : ∀ a,b a=true→f a=0) :
    coeffEval f x p=0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    have hb : b a=true ∧ p.all b=true := by simpa only [List.all_cons,Bool.and_eq_true] using h
    change f a+x*coeffEval f x p=0
    rw [zero a hb.1,ih hb.2,mul_zero,add_zero]

theorem coeffBivMap_zero (z s : K) (p : BivCoeff)
    (h : p.all (fun r=>r.all (fun c=>c==0))=true) : coeffBiv z s p=0 := by
  rw [coeffBivMap_apply]
  apply coeffEval_of_zero _ _ _ _ h
  intro row hr
  apply coeffEval_of_zero _ _ _ _ hr
  intro c he
  have : c=0 := beq_iff_eq.mp he
  rw [this,Int.cast_zero]

#print axioms coeffListMap
#print axioms coeffBivMap_zero

end RKResearch.Certified.MixedResidue.AAFour
end
