module

public import RKCert.ReviewedNative.IntegerPolyPacking

@[expose] public section
namespace RKResearch.Certified.IntegerPolyRootReplay.SmallResidue

open Packing
local notation "val" => IntegerPolyRootReplay.eval

/-- Trim only trailing zero coefficients. Leading and interior zeros
in the ascending representation are not discarded. -/
def trimTail : ZP→ZP
  | [] => []
  | a::p => match trimTail p with
    | [] => if a=0 then [] else [a]
    | b::q => a::b::q

def reduceCoeffs (p : ℤ) (d : ZP) : ZP := d.map (· % p)

def normalize (p : ℤ) (H : ZP) (d : ℕ) (f : ZP) : ZP :=
  trimTail (reduceCoeffs p (reduce H d (f.length-d) (reduceCoeffs p f)))

def compute (p : ℤ) (H : ZP) (d : ℕ) : Expr→ZP
  | .atom f => normalize p H d f
  | .plus f g => normalize p H d (add (compute p H d f) (compute p H d g))
  | .minus f g => normalize p H d (sub (compute p H d f) (compute p H d g))
  | .times f g => normalize p H d (mul (compute p H d f) (compute p H d g))
  | .coeff a f => normalize p H d (scale a (compute p H d f))

variable {R : Type*} [CommRing R]

theorem eval_trim (x : R) (f : ZP) : val (trimTail f) x=val f x := by
  induction f with
  | nil => rfl
  | cons a p ih =>
    cases he : trimTail p with
    | nil =>
      have z : val p x=0 := by
        simpa only [he,IntegerPolyRootReplay.eval] using ih.symm
      by_cases ha : a=0
      · simp only [trimTail,he,ha,ite_true,IntegerPolyRootReplay.eval,Int.cast_zero,z,mul_zero,add_zero]
      · simp only [trimTail,he,ha,ite_false,IntegerPolyRootReplay.eval,z,mul_zero,add_zero]
    | cons b q =>
      have z : val (b::q) x=val p x := by simpa only [he] using ih
      have e : trimTail (a::p)=a::b::q := by rw [trimTail,he]
      rw [e]
      change (a:R)+x*val (b::q) x=(a:R)+x*val p x
      rw [z]

theorem cast_emod (p a : ℤ) (char : (p:R)=0) : (((a%p):ℤ):R)=(a:R) := by
  have e : ((a%p+p*(a/p):ℤ):R)=(a:R) :=
    congrArg (fun k : ℤ=>(k:R)) (Int.emod_add_mul_ediv a p)
  simpa only [Int.cast_add,Int.cast_mul,char,zero_mul,add_zero] using e

theorem eval_coefficients (p : ℤ) (char : (p:R)=0) (f : ZP) (x : R) :
    val (reduceCoeffs p f) x=val f x := by
  induction f with
  | nil => rfl
  | cons a q ih =>
    change (((a%p):ℤ):R)+x*val (reduceCoeffs p q) x=(a:R)+x*val q x
    rw [cast_emod p a char,ih]

theorem eval_normalize (p : ℤ) (char : (p:R)=0) {H : ZP} {x : R}
    (root : val H x=0) (d : ℕ) (f : ZP) :
    val (normalize p H d f) x=val f x := by
  unfold normalize
  rw [eval_trim,eval_coefficients p char,eval_reduce root,eval_coefficients p char]

/-- Valid for any supplied modulus relation; monicity is an efficiency
property of the concrete residues, not a hidden hypothesis of soundness. -/
theorem correct (p : ℤ) (char : (p:R)=0) {H : ZP} {x : R}
    (root : val H x=0) (d : ℕ) (f : Expr) :
    val (compute p H d f) x=Packing.read x f := by
  induction f <;> simp_all only [compute,Packing.read,eval_normalize p char root,
    IntegerPolyRootReplay.eval_add,IntegerPolyRootReplay.eval_sub,
    IntegerPolyRootReplay.eval_mul,IntegerPolyRootReplay.eval_scale]

end RKResearch.Certified.IntegerPolyRootReplay.SmallResidue
