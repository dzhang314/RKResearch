module
public import SDIRKSevenTowerVector
public import SDIRKSevenAAFourProgramFields
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MixedResidue.TowerVector

open RKResearch.Certified.MixedResidue.AAFour

variable {R B : Type*} [Arithmetic R] [CommRing B]

/-- Coefficientwise Horner interpretation into any common target ring. -/
def ure (h : R→B) (y : B) (a : List R) : B :=
  a.foldr (fun c t=>h c+y*t) 0

omit [Arithmetic R] in
theorem ure_cons (h : R→B) (y : B) (c : R) (a : List R) :
    ure h y (c::a)=h c+y*ure h y a := rfl

theorem ure_append_zero (h : R→B) (hz : h (numR 0)=0) (y : B) (a : List R) (n : Nat) :
    ure h y (a++List.replicate n (numR 0))=ure h y a := by
  induction a generalizing n with
  | nil =>
    simp only [List.nil_append]
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,ure_cons,hz,ih]; simp [ure]
  | cons c a ih => simp only [List.cons_append,ure_cons,ih]

section
local instance : Arithmetic B := ringArith B

variable (h : ProgramMap R B) (y : B)

theorem map_zero_num : h.f (numR 0)=0 := by
  exact (h.int 0).trans Int.cast_zero

theorem ure_add (a b : List R) : ure h.f y (addCoeffs a b)=ure h.f y a+ure h.f y b := by
  induction a generalizing b with
  | nil => simp [addCoeffs,ure]
  | cons c a ih =>
    cases b with
    | nil => simp [addCoeffs,ure]
    | cons e b => rw [addCoeffs,ure_cons,ure_cons,ure_cons,h.add,ih]; ring

theorem ure_scale (c : R) (b : List R) :
    ure h.f y (b.map (fun e=>c*e))=h.f c*ure h.f y b := by
  induction b with
  | nil => simp [ure]
  | cons e b ih => rw [List.map_cons,ure_cons,ure_cons,h.mul,ih]; ring

theorem ure_neg (a : List R) : ure h.f y (a.map (fun x=> -x))= -ure h.f y a := by
  induction a with
  | nil => simp [ure]
  | cons e a ih => rw [List.map_cons,ure_cons,ure_cons,h.neg,ih]; ring

theorem ure_split (d : Nat) (a : List R) (hbd : a.length≤d+1) :
    ure h.f y a=ure h.f y (splitTop d a).1+y^d*h.f (splitTop d a).2 := by
  induction d generalizing a with
  | zero =>
    cases a with
    | nil => simp [ure,splitTop,map_zero_num h]
    | cons c a =>
      have e : a=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hbd; omega)
      simp [e,ure,splitTop]
  | succ d ih =>
    cases a with
    | nil => simp [ure,splitTop,map_zero_num h]
    | cons c a =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at hbd
      simp only [splitTop,ure_cons,pow_succ]
      rw [ih a hbd]
      ring

variable (zero : R→Bool) (zero_ok : ∀ a,zero a=true→h.f a=0)

include zero_ok in
theorem ure_gScale {d : Nat} (c : R) (b : Vec R d) :
    ure h.f y (gScale zero c b).val=h.f c*ure h.f y b.val := by
  unfold gScale
  split
  · rename_i hh
    simp [gEmpty,ure,zero_ok c hh]
  · exact ure_scale h y c b.val

include zero_ok in
theorem ure_shift {d : Nat} (rel a : Vec R d) (relEq : ure h.f y rel.val=y^(d+1)) :
    ure h.f y (gShift zero rel a).val=y*ure h.f y a.val := by
  unfold gShift
  split
  · rename_i hh
    simp [gEmpty,ure,List.isEmpty_iff.mp hh]
  · change ure h.f y (addCoeffs (numR 0::(splitTop d a.val).1)
      (gScale zero (splitTop d a.val).2 rel).val)=_
    rw [ure_add,ure_cons,ure_gScale h y zero zero_ok,map_zero_num h,zero_add,relEq]
    rw [ure_split h y d a.val a.property,pow_succ]
    ring

include zero_ok in
theorem ure_mul {d : Nat} (rel a b : Vec R d) (relEq : ure h.f y rel.val=y^(d+1)) :
    ure h.f y (gMul zero rel a b).val=ure h.f y a.val*ure h.f y b.val := by
  rcases a with ⟨a,ha⟩
  change ure h.f y (a.foldr (fun c t=>gAdd (gScale zero c b) (gShift zero rel t)) (gEmpty d)).val=
    ure h.f y a*ure h.f y b.val
  clear ha
  induction a with
  | nil => simp [gEmpty,ure]
  | cons c a ih =>
    rw [List.foldr_cons,ure_cons]
    change ure h.f y (addCoeffs (gScale zero c b).val (gShift zero rel _).val)=_
    rw [ure_add,ure_gScale h y zero zero_ok,ure_shift h y zero zero_ok _ _ relEq,ih]
    ring

/-- Sound interpretation of the monic vector program. It composes without
any extra proof for higher towers by using the preceding level as `h`. -/
def vectorRead {d : Nat} (rel : Vec R d) (relEq : ure h.f y rel.val=y^(d+1)) :
    @ProgramMap (Vec R d) B (gOps zero rel) (ringArith B) := by
  letI : Arithmetic (Vec R d) := gOps zero rel
  refine ⟨fun a=>ure h.f y a.val,?_,?_,?_,?_,?_⟩
  · intro n
    change ure h.f y [(n:R)]=(n:B)
    simp [ure,h.int]
  · exact fun a b=>ure_add h y a.val b.val
  · exact fun a b=>ure_mul h y zero zero_ok rel a b relEq
  · exact fun a=>ure_neg h y a.val
  · intro a
    change ure h.f y [numR 0]=0
    simp [ure,map_zero_num h]

end

/-- Fixed-length vector equality is checked after zero padding. Interpretation
is unaffected, including when the coefficient is itself a normal form. -/
theorem read_fill {d : Nat} (h : R→B) (hz : h (numR 0)=0) (y : B) (a : Vec R d) :
    ure h y (fill a)=ure h y a.val := ure_append_zero h hz y a.val _

#print axioms vectorRead

end RKResearch.Certified.MixedResidue.TowerVector
end
