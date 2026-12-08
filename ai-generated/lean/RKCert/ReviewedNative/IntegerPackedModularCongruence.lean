module
 
public import Mathlib.Algebra.Group.Units.Basic

public import RKCert.ReviewedNative.IntegerPackedExprEquality
public import RKCert.ReviewedNative.IntegerPackedQuotientDecode

@[expose] public section

/-! A computed polynomial residue is accepted only after a single
exact packed identity. Neither the radix decoder, modular reduction,
nor any supplied quotient is a trusted assumption. -/
namespace RKResearch.Certified.IntegerPolyRootReplay.Packing

structure ModWitness where
  residue : ZP
  quotient : ZP
  carry : ZP

def modularRhs (p : Int) (D : ZP) (w : ModWitness) : Expr :=
  .plus (.atom w.residue) (.plus (.times (.atom D) (.atom w.quotient)) (.coeff p (.atom w.carry)))

def modCongruenceCheck (p : Int) (D : ZP) (e : Expr) (w : ModWitness) : Bool :=
  let y:=modularRhs p D w
  equalCheck (bound e+bound y+1) e y

theorem read_mod_congruence {R : Type*} [CommRing R] (x : R) {p : Int} {D : ZP}
    {e : Expr} {w : ModWitness} (root : eval D x=0) (char : (p:R)=0)
    (checked : modCongruenceCheck p D e w=true) :
    read x e=eval w.residue x := by
  have h:=eq_of_packed x (show equalCheck (bound e+bound (modularRhs p D w)+1)
    e (modularRhs p D w)=true from checked)
  simpa only [modularRhs,read,root,char,zero_mul,add_zero] using h

def binomialMod (k : Nat) (a : Int) : ZP :=
  sub (shift [1] k) [a]

theorem eval_binomialMod {R : Type*} [CommRing R] (x : R) (k : Nat) (a : Int) :
    eval (binomialMod k a) x=x^k-(a:R) := by
  simp [binomialMod,eval_sub,eval_shift,eval]

/-- An untrusted reduction candidate. If more than two blocks
occur, they are folded successively using x^k=a. -/
def foldBinomial (k : Nat) (a : Int) : Nat→ZP→ZP×ZP
  | 0, xs => (xs,[])
  | fuel+1, xs =>
    if xs.length≤k then (xs,[])
    else
      let q:=xs.drop k
      let y:=add (xs.take k) (scale a q)
      let r:=foldBinomial k a fuel y
      (r.1,add q r.2)

def trimTrailingZeros (xs : ZP) : ZP :=
  (xs.reverse.dropWhile (fun x=>decide (x=0))).reverse

/-- Compute the candidate via signed radix decoding. No output
of this routine is used without the independent identity check. -/
def binomialCandidate (p a : Int) (k slots : Nat) (e : Expr) : ModWitness :=
  let B:=2*bound e+2
  let raw:=trimTrailingZeros (signedDigits B slots (read (B:Int) e))
  let r:=foldBinomial k a (slots/k+1) raw
  ⟨trimTrailingZeros (r.1.map (fun c=>c%p)),trimTrailingZeros r.2,
    trimTrailingZeros (r.1.map (fun c=>c/p))⟩

def binomialCheck (p a : Int) (k slots : Nat) (e : Expr) : Bool :=
  let w:=binomialCandidate p a k slots e
  (decide (w.residue.length≤k) && w.residue.all (fun c=>decide (0≤c ∧ c<p))) &&
    modCongruenceCheck p (binomialMod k a) e w

theorem read_checked_binomial {R : Type*} [CommRing R] (x : R)
    {p a : Int} {k slots : Nat} {e : Expr}
    (root : x^k=(a:R)) (char : (p:R)=0) (checked : binomialCheck p a k slots e=true) :
    read x e=eval (binomialCandidate p a k slots e).residue x := by
  have h : modCongruenceCheck p (binomialMod k a) e (binomialCandidate p a k slots e)=true :=
    (Bool.and_eq_true_iff.mp checked).2
  have hz : eval (binomialMod k a) x=0:=by rw [eval_binomialMod,root,sub_self]
  exact read_mod_congruence x hz char h

/-- A checked product with residue exactly one is a genuine
unit in every target that satisfies the two stated relations. -/
theorem isUnit_checked_binomial_product {R : Type*} [CommRing R] (x : R)
    {p a : Int} {k slots : Nat} {A B : ZP}
    (root : x^k=(a:R)) (char : (p:R)=0)
    (checked : binomialCheck p a k slots (.times (.atom A) (.atom B))=true)
    (one : (binomialCandidate p a k slots (.times (.atom A) (.atom B))).residue=[1]) :
    IsUnit (eval A x) := by
  have h:=read_checked_binomial x root char checked
  rw [one] at h
  have e : eval A x*eval B x=1 := by
    simpa only [read,eval,Int.cast_one,mul_zero,add_zero] using h
  exact isUnit_iff_exists_inv.mpr ⟨eval B x,e⟩

end RKResearch.Certified.IntegerPolyRootReplay.Packing
