module

public import RKCert.ReviewedNative.GradedPolynomialMomentWindow
public import RKCert.ReviewedNative.GradedContactSites
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.MomentWindow
open TwoSiteSquare Graded.IntegralWord.Delayed.Square
variable {K : Type*} [Field K]

def absClock (rev : Bool) (g h : K) := if rev then 1-g-h else g+h
def donorSum (rev : Bool) (g : K) := if rev then 2-4*g else 4*g
def donorTerm (rev : Bool) (g B : K) := if rev then -1+4*g-2*g^2-B else -2*g^2-B

def quadraticRead (s t : K) : List K→K×K
  | []=>(0,0)
  | a::p=>let v:=quadraticRead s t p; (a+t*v.2,v.1+s*v.2)

theorem quadratic_eval (s t x : K) (rel : x^2=s*x+t) (f : List K) :
    eval x f=(quadraticRead s t f).1+x*(quadraticRead s t f).2 := by
  induction f with
  | nil=>simp [eval,quadraticRead]
  | cons a p ih=>
    simp only [eval,quadraticRead,ih]
    linear_combination (quadraticRead s t p).2*rel

theorem donor_absolute (rev : Bool) (g B h : K) (eq : donor g B h=0) :
    (absClock rev g h)^2=donorSum rev g*absClock rev g h+donorTerm rev g B := by
  unfold donor at eq
  cases rev <;> simp only [absClock,donorSum,donorTerm,Bool.false_eq_true,ite_false,ite_true] <;>
    linear_combination eq

structure Score (K : Type*) where
  source : K
  donor : K
  first : K
  second : K
def blank : Score K:=⟨0,0,0,0⟩

structure ShapeReads (f : List K) (rev : Bool) (g B h j : K) (q : Score K) : Prop where
  source : eval (absClock rev g 0) f=q.source
  donors : quadraticRead (donorSum rev g) (donorTerm rev g B) f=(q.donor,0)
  first : eval (absClock rev g h) f=q.first
  second : eval (absClock rev g j) f=q.second

structure PaidScores (T : Jet K) (g B h j : K) (q : Score K) : Prop where
  source : q.source=g^2
  donor : q.donor=B
  leftUnit : massCoeff T g B h j≠0
  leftFit : massCoeff T g B h j*q.first=cornerRead T g B h j
  rightUnit : massCoeff T g B j h≠0
  rightFit : massCoeff T g B j h*q.second=cornerRead T g B j h

theorem ShapeReads.at_root {f : List K} {rev : Bool} {g B h j : K} {q : Score K}
    (fit : ShapeReads f rev g B h j q) (a : K) (ok : donor g B a=0) :
    eval (absClock rev g a) f=q.donor := by
  rw [quadratic_eval _ _ _ (donor_absolute rev g B a ok),fit.donors]
  simp

end RKResearch.Certified.MomentWindow
