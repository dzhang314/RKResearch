module

public import RKCert.ReviewedNative.ScalarFibrePresentedSubring
public import RKCert.ReviewedNative.ScalarFibreRepresentedNumerator

@[expose] public section

/-! A small integer polynomial in named measured inputs. Each input may be
an arbitrary represented field value, not necessarily a lift of a scalar in
the residue ring. Substitution by its already checked univariate residue
produces an ordinary packed integer-polynomial expression. -/
namespace RKResearch.Certified.Graded.ScalarFibreReduction.Guarded
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing

inductive Term (n : ℕ) where
  | var (i : Fin n)
  | const (z : ℤ)
  | add (x y : Term n)
  | sub (x y : Term n)
  | mul (x y : Term n)

namespace Term
variable {n : ℕ}

def value {R : Type*} [CommRing R] (x : Fin n→R) : Term n→R
  | .var i=>x i
  | .const z=>(z:R)
  | .add a b=>value x a+value x b
  | .sub a b=>value x a-value x b
  | .mul a b=>value x a*value x b

def substitute (x : Fin n→ZP) : Term n→Expr
  | .var i=>.atom (x i)
  | .const z=>.atom [z]
  | .add a b=>.plus (substitute x a) (substitute x b)
  | .sub a b=>.minus (substitute x a) (substitute x b)
  | .mul a b=>.times (substitute x a) (substitute x b)

theorem at_residue {R : Type*} [CommRing R] (g : R) (a : Fin n→ZP) (e : Term n) :
    Packing.read g (substitute a e)=value (fun i=>IntegerPolyRootReplay.eval (a i) g) e:=by
  induction e with
  | var i=>rfl
  | const z=>change (z:R)+g*0=(z:R);rw [mul_zero,add_zero]
  | add a b ha hb=>simp only [substitute,Packing.read,value,ha,hb]
  | sub a b ha hb=>simp only [substitute,Packing.read,value,ha,hb]
  | mul a b ha hb=>simp only [substitute,Packing.read,value,ha,hb]

theorem paired {A K Q : Type*} [CommRing A] [CommRing K] [CommRing Q]
    {f : A→+*K} {q : A→+*Q} {x : Fin n→K} {z : Fin n→Q}
    (h : ∀i,Presented f q (x i) (z i)) (e : Term n) :
    Presented f q (value x e) (value z e):=by
  induction e with
  | var i=>exact h i
  | const j=>exact Paired.integer f q j
  | add a b ha hb=>exact ha.add hb
  | sub a b ha hb=>exact Paired.sub ha hb
  | mul a b ha hb=>exact ha.mul hb

end Term

/-- Reconstruct a normalized quotient from a checked whole-algebra inverse
and one checked cross-product. No homomorphism from the physical field to
the finite residue ring is postulated. -/
theorem ratio {A K Q : Type*} [CommRing A] [Field K] [CommRing Q]
    {f : A→+*K} {q : A→+*Q} (reflects : ∀a,IsUnit (q a)→f a≠0)
    {x y : K} {z u inv result : Q} (num : Presented f q x z) (den : Presented f q y u)
    (inverse : inv*u=1) (cross : result*u=z) : Presented f q (x/y) result:=by
  have hi:=den.inv reflects inverse
  have identity : z*inv=result:=by
    rw [←cross,mul_assoc,mul_comm u inv,inverse,mul_one]
  simpa only [div_eq_mul_inv,identity] using num.mul hi

end RKResearch.Certified.Graded.ScalarFibreReduction.Guarded
