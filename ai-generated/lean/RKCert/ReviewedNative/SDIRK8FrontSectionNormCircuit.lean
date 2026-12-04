module

public import RKCert.ReviewedNative.SDIRK8FrontSectionRawGate
public import RKCert.ReviewedNative.SDIRK8FrontSectionClockGate
public import RKCert.ReviewedNative.IntegerPackedBlockComparison
public import RKCert.ReviewedNative.SDIRK8FixedSectionSymmetricGate

@[expose] public section
namespace RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
open IntegerPolyRootReplay IntegerPolyRootReplay.Packing Legendre
local infixl:65 " ⊞ " => Expr.plus
local infixl:65 " ⊟ " => Expr.minus
local infixl:70 " ⊠ " => Expr.times

def powE (a : Expr) : ℕ→Expr
  | 0=>.atom [1]
  | n+1=>powE a n ⊠ a

def reduceE (a b c : Expr) : ℕ→Expr×Expr
  | 0=>(.atom [1],.atom [])
  | n+1=>let t:=reduceE a b c n;((.atom [] ⊟ a) ⊠ c ⊠ t.2,t.1 ⊟ b ⊠ t.2)

def sumE (t : Fin 7→Expr) :=
  t 0 ⊞ (t 1 ⊞ (t 2 ⊞ (t 3 ⊞ (t 4 ⊞ (t 5 ⊞ t 6)))))
def sideE (second : Bool) (a b c : Expr) (f : Fin 7→Expr) := sumE (fun i=>
  f i ⊠ powE c (6-(i:ℕ)) ⊠ if second then (reduceE a b c i).2 else (reduceE a b c i).1)
def normExpr (a b c : Expr) (f : Fin 7→Expr) :=
  let r:=sideE false a b c f;let s:=sideE true a b c f
  powE r 2 ⊟ b ⊠ r ⊠ s ⊞ a ⊠ c ⊠ powE s 2

def fromParts := normExpr (.atom (core 0)) (.atom (core 1)) (.atom (core 2)) (fun i=>.atom (kcoef i))

variable {R : Type*} [CommRing R]
theorem power_read (u : R) (a : Expr) (n : ℕ) : Packing.read u (powE a n)=(Packing.read u a)^n := by
  induction n with
  | zero=>simp [powE,Packing.read,IntegerPolyRootReplay.eval]
  | succ n ih=>simp only [powE,Packing.read,pow_succ,ih]

theorem pair_read (u : R) (a b c : Expr) (n : ℕ) :
    (Packing.read u (reduceE a b c n).1,Packing.read u (reduceE a b c n).2)=
      QuadraticClockNorm.pair (Packing.read u a) (Packing.read u b) (Packing.read u c) n := by
  induction n with
  | zero=>simp [reduceE,QuadraticClockNorm.pair,Packing.read,IntegerPolyRootReplay.eval]
  | succ n ih=>
    have f : Packing.read u (reduceE a b c n).1=_:=congrArg Prod.fst ih
    have s : Packing.read u (reduceE a b c n).2=_:=congrArg Prod.snd ih
    simp only [reduceE,Packing.read,IntegerPolyRootReplay.eval,zero_sub,QuadraticClockNorm.pair,f,s]

theorem sum_value (u : R) (t : Fin 7→Expr) : Packing.read u (sumE t)=∑i:Fin 7,Packing.read u (t i) := by
  simp [sumE,Packing.read,Fin.sum_univ_succ]

theorem side_value (u : R) (q : Bool) (a b c : Expr) (f : Fin 7→Expr) :
    Packing.read u (sideE q a b c f)=∑i:Fin 7,Packing.read u (f i)*Packing.read u c^(6-(i:ℕ))*
      (if q then (QuadraticClockNorm.pair (Packing.read u a) (Packing.read u b) (Packing.read u c) i).2
       else (QuadraticClockNorm.pair (Packing.read u a) (Packing.read u b) (Packing.read u c) i).1) := by
  rw [sideE,sum_value]
  apply Finset.sum_congr rfl
  intro i _
  have f:=congrArg Prod.fst (pair_read u a b c i)
  have s:=congrArg Prod.snd (pair_read u a b c i)
  cases q <;>simp only [Packing.read,power_read,Bool.false_eq_true,ite_false,ite_true] <;>
    first | rw [show Packing.read u (reduceE a b c i).1=_ from f] | rw [show Packing.read u (reduceE a b c i).2=_ from s]

theorem native_norm_read [Nontrivial R] (u : R) : Packing.read u fromParts=FullFourth.norm (3:R) u u := by
  have a:=original_clock_coefficient u 0
  have b:=original_clock_coefficient u 1
  have c:=original_clock_coefficient u 2
  simp only [clockComponents] at a b c
  change constant _ _=_ at a
  change linear _ _ _=_ at b
  change square _ _ _=_ at c
  simp only [fromParts,normExpr,Packing.read,power_read,side_value,←a,←b,←c,FullFourth.norm,
    QuadraticClockNorm.norm,QuadraticClockNorm.coord,original_sextic_coeff]

end RKResearch.Certified.Graded.DepthNine.RegularClock.FrontClock.Section3
