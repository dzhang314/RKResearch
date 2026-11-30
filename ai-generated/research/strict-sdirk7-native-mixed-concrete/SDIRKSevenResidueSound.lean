module

public import SDIRKSevenResidueCompute
public import SDIRKSevenFiniteFractionBridge
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Soundness of the executable finite vector checker -/
namespace RKResearch.Certified.MixedResidue

open RKResearch.FiniteFreeResidueLift

section Vector

variable {B : Type*} [CommRing B] {p : Nat}

def read (y : B) (v : Vec) : B := v.foldr (fun (c : Nat) t=>(c:B)+y*t) 0

private theorem cast_mod (φ : ZMod p→+*B) (a : Nat) :
    ((a%p:Nat):B)=(a:B) := by
  simpa only [map_natCast] using congrArg φ (ZMod.natCast_mod a p)

theorem cast_fromInt (φ : ZMod p→+*B) (hp : 0<p) (a : Int) :
    ((fromInt p a:Nat):B)=(a:B) := by
  have h : (p:Int)≠0 := by exact_mod_cast Nat.ne_of_gt hp
  have hn : (Int.ofNat (fromInt p a))=a%p := Int.toNat_of_nonneg (Int.emod_nonneg _ h)
  have hr : ((a % p : Int):B)=(a:B) := by
    simpa only [map_intCast] using congrArg φ (ZMod.intCast_mod a p)
  rw [←hn,Int.ofNat_eq_natCast,Int.cast_natCast] at hr
  exact hr

theorem addR_le (p d : Nat) (a b : Vec) (ha : a.length≤d) (hb : b.length≤d) :
    (addR p a b).length≤d := by
  induction a generalizing b d with
  | nil => exact hb
  | cons c a ih =>
    cases b with
    | nil => exact ha
    | cons e b =>
      cases d with
      | zero => simp at ha
      | succ d =>
        simp only [addR,List.length_cons,Nat.succ_le_succ_iff] at *
        exact ih d b ha hb

private theorem len_scaleR (p c : Nat) (a : Vec) :
    (scaleR p c a).length≤a.length := by
  unfold scaleR
  split <;> simp

private theorem len_splitTop (d : Nat) (a : Vec) :
    (splitTop d a).1.length≤d := by
  induction d generalizing a with
  | zero => simp [splitTop]
  | succ d ih =>
    cases a with
    | nil => simp [splitTop]
    | cons c a =>
      simp only [splitTop,List.length_cons,Nat.succ_le_succ_iff]
      exact ih a

private theorem len_mulR (p d : Nat) (rel a b : Vec)
    (hr : rel.length≤d+1) (hb : b.length≤d+1) :
    (mulR p d rel a b).length≤d+1 := by
  have ls (x : Vec) : (shiftR p d rel x).length≤d+1 := by
    unfold shiftR
    split
    · simp
    · apply addR_le
      · simpa only [List.length_cons,Nat.succ_le_succ_iff] using len_splitTop d x
      · exact (len_scaleR p _ _).trans hr
  induction a with
  | nil => simp [mulR]
  | cons c a ih =>
    unfold mulR
    rw [List.foldr_cons]
    exact addR_le _ _ _ _ ((len_scaleR p _ _).trans hb) (ls _)

private theorem read_addR (φ : ZMod p→+*B) (y : B) (a b : Vec) :
    read y (addR p a b)=read y a+read y b := by
  induction a generalizing b with
  | nil => simp [addR,read]
  | cons c a ih =>
    cases b with
    | nil => simp [addR,read]
    | cons d b =>
      change ((c+d)%p:Nat)+y*read y (addR p a b)=
        ((c:Nat):B)+y*read y a+(((d:Nat):B)+y*read y b)
      rw [cast_mod φ,Nat.cast_add,ih]
      ring

private theorem read_scaleR (φ : ZMod p→+*B) (y : B) (c : Nat) (a : Vec) :
    read y (scaleR p c a)=(c:B)*read y a := by
  by_cases hc : c=0
  · subst c; simp [scaleR,read]
  simp only [scaleR,ite_eq_right hc]
  induction a with
  | nil => simp [read]
  | cons d a ih =>
    change ((c*d)%p:Nat)+y*read y (List.map (fun i=>(c*i)%p) a)=
      (c:B)*((d:B)+y*read y a)
    rw [cast_mod φ,Nat.cast_mul,ih]
    ring

private theorem read_nil (y : B) : read y []=0 := rfl

private theorem read_cons (y : B) (c : Nat) (t : Vec) : read y (c::t)=(c:B)+y*read y t := rfl

private theorem read_splitTop (y : B) (d : Nat) (a : Vec) (h : a.length≤d+1) :
    read y a=read y (splitTop d a).1+y^d*((splitTop d a).2:Nat) := by
  induction d generalizing a with
  | zero =>
    cases a with
    | nil => simp [splitTop,read]
    | cons c a =>
      have ha : a=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h; omega)
      simp [ha,splitTop,read]
  | succ d ih =>
    cases a with
    | nil => simp [splitTop,read]
    | cons c a =>
      simp only [List.length_cons,Nat.succ_le_succ_iff] at h
      simp only [splitTop,read_cons,pow_succ]
      rw [ih a h]
      ring

private theorem read_shiftR (φ : ZMod p→+*B) (y : B) (d : Nat) (rel a : Vec)
    (href : read y rel=y^(d+1)) (ha : a.length≤d+1) :
    read y (shiftR p d rel a)=y*read y a := by
  cases a with
  | nil => simp [shiftR,read]
  | cons c a =>
    rw [shiftR,ite_eq_right (by simp),read_addR φ,read_cons,read_scaleR φ,href,Nat.cast_zero,zero_add]
    rw [read_splitTop y d (c::a) ha,pow_succ]
    ring

theorem read_mulR (φ : ZMod p→+*B) (y : B) (d : Nat) (rel a b : Vec)
    (href : read y rel=y^(d+1)) (hr : rel.length≤d+1) (hb : b.length≤d+1) :
    read y (mulR p d rel a b)=read y a*read y b := by
  induction a with
  | nil => simp [mulR,read]
  | cons c a ih =>
    change read y (addR p (scaleR p c b) (shiftR p d rel (mulR p d rel a b)))=
      read y (c::a)*read y b
    rw [read_addR φ,read_scaleR φ,read_shiftR φ _ _ _ _ href (len_mulR p d rel a b hr hb),ih,
      read_cons]
    ring

private theorem read_append_zero (y : B) (a : Vec) (n : Nat) :
    read y (a++List.replicate n 0)=read y a := by
  induction a with
  | nil => induction n <;> simp_all [read,List.replicate_succ]
  | cons c a ih => simp only [List.cons_append,read_cons,ih]

theorem read_pad (y : B) (d : Nat) (v : Vec) : read y (pad d v)=read y v := read_append_zero _ _ _

private theorem read_neg (φ : ZMod p→+*B) (hp : 0<p) (y : B) (a : Vec) :
    read y (a.map (fun (n : Nat)=>fromInt p (-Int.ofNat n)))= -read y a := by
  induction a with
  | nil => simp [read]
  | cons c a ih =>
    simp only [Int.ofNat_eq_natCast] at ih
    simp only [List.map_cons,read_cons,cast_fromInt φ hp,Int.cast_neg,Int.ofNat_eq_natCast,Int.cast_natCast,ih]
    ring

end Vector

section Sound

variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]

structure SoundConfig (c : Config) (y : B) where
  scalar : ZMod c.prime→+*B
  prime_pos : 0<c.prime
  width_ge_two : 2≤c.width
  rel_len : c.rel.length≤c.width
  rel_val : read y c.rel=y^c.width

variable {c : Config} {y : B} (S : SoundConfig c y) (ev : A→+*K) (red : A→+*B)

/-- Computational flags are the only extra premise of a valid joint fraction.
The exact field element is not evaluated by the residue program. -/
structure Lifted (c : Config) (y : B) (ev : A→+*K) (red : A→+*B) where
  exact : K
  finite : Value
  correct : finite.passed=true → finite.coeffs.length≤c.width ∧
    JointFraction ev red exact (read y finite.coeffs)

def liftedInt (n : Int) : Lifted c y ev red where
  exact := (n:K)
  finite := iConst c n
  correct := fun _ => by
    refine ⟨by simp [iConst,Config.width],?_⟩
    simpa only [iConst,read_cons,read_nil,mul_zero,add_zero,cast_fromInt S.scalar S.prime_pos] using
      JointFraction.integer ev red n

def liftedRoot (x : K) (h : JointFraction ev red x y) : Lifted c y ev red where
  exact := x
  finite := vRoot c
  correct := fun _ => ⟨by simpa [vRoot] using S.width_ge_two,by
    simpa [vRoot,read] using h⟩

def liftedAdd (a b : Lifted c y ev red) : Lifted c y ev red where
  exact := a.exact+b.exact
  finite := vAdd c a.finite b.finite
  correct := fun h => by
    have hh : a.finite.passed=true ∧ b.finite.passed=true := by
      simpa only [vAdd,Bool.and_eq_true] using h
    obtain ⟨la,ha⟩:=a.correct hh.1
    obtain ⟨lb,hb⟩:=b.correct hh.2
    refine ⟨addR_le _ _ _ _ la lb,?_⟩
    simpa only [vAdd,read_addR S.scalar] using JointFraction.add ev red ha hb

def liftedNeg (a : Lifted c y ev red) : Lifted c y ev red where
  exact := -a.exact
  finite := vNeg c a.finite
  correct := fun h => by
    obtain ⟨la,ha⟩:=a.correct h
    refine ⟨by simpa [vNeg] using la,?_⟩
    rw [vNeg,read_neg S.scalar S.prime_pos]
    exact JointFraction.neg ev red ha

def liftedMul (a b : Lifted c y ev red) : Lifted c y ev red where
  exact := a.exact*b.exact
  finite := vMul c a.finite b.finite
  correct := fun h => by
    have hh : a.finite.passed=true ∧ b.finite.passed=true := by
      simpa only [vMul,Bool.and_eq_true] using h
    obtain ⟨_,ha⟩:=a.correct hh.1
    obtain ⟨lb,hb⟩:=b.correct hh.2
    refine ⟨len_mulR _ _ _ _ _ S.rel_len lb,?_⟩
    simpa only [vMul,read_mulR S.scalar _ _ _ _ _ S.rel_val S.rel_len lb] using
      JointFraction.mul ev red ha hb

include S in
private theorem inverse_reads (a : Lifted c y ev red) (h : (vInv c a.finite).passed=true) :
    a.finite.passed=true ∧ (vInv c a.finite).coeffs.length≤c.width ∧
    read y a.finite.coeffs*read y (vInv c a.finite).coeffs=1 := by
  simp only [vInv,Bool.and_eq_true,beq_iff_eq] at h ⊢
  refine ⟨h.1.1,h.1.2.le,?_⟩
  have e := congrArg (read y) h.2
  simpa only [read_pad,read_mulR S.scalar _ _ _ _ _ S.rel_val S.rel_len h.1.2.le,
    read_cons,read_nil,mul_zero,add_zero,Nat.cast_one] using e

variable (detect : ∀ a : A,IsUnit (red a)→ev a≠0)

def liftedInv (a : Lifted c y ev red) : Lifted c y ev red where
  exact := a.exact⁻¹
  finite := vInv c a.finite
  correct := fun h => by
    obtain ⟨good,len,proof⟩ := inverse_reads S ev red a h
    exact ⟨len,JointFraction.invOf ev red (a.correct good).2 detect proof⟩

@[implicit_reducible] def liftedOps : Arithmetic (Lifted c y ev red) where
  intCast := liftedInt S ev red
  add := liftedAdd S ev red
  neg := liftedNeg S ev red
  mul := liftedMul S ev red
  inv := liftedInv S ev red detect

@[implicit_reducible] def fieldOps (K : Type*) [Field K] : Arithmetic K where
  toIntCast := inferInstance
  toAdd := inferInstance
  toMul := inferInstance
  toNeg := inferInstance
  toInv := inferInstance

include S detect in
theorem exact_ne_zero_of_inverse_verified (a : Lifted c y ev red)
    (h : (vInv c a.finite).passed=true) : a.exact≠0 := by
  obtain ⟨good,_,proof⟩ := inverse_reads S ev red a h
  exact JointFraction.nonzero ev red (a.correct good).2 detect (isUnit_iff_exists_inv.mpr ⟨_,proof⟩)

#print axioms read_mulR
#print axioms exact_ne_zero_of_inverse_verified

end Sound
end RKResearch.Certified.MixedResidue
end
