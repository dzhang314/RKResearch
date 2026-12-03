module

public import RKCert.ReviewedNative.TwoSiteWeightedDefectSquare
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace RKResearch.Certified.TwoSiteSquare
open scoped BigOperators
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]

def kappa (g h : R):=g^2+2*g*h-h^2

/-- The seven affordable scalar moments suffice; no recovery of an
individual mass, clock difference, or squared signed component is needed. -/
structure Jet (R : Type*) where
  m : ℕ→R
  y0 : R
  y1 : R

def measured (r z h Y : I→R) : Jet R :=
  ⟨fun n=>∑ l,r l*z l*(h l)^n,∑ l,r l*Y l,∑ l,h l*(r l*Y l)⟩

def markRead (T : Jet R) (g B j : R) : R :=
  T.m 4-(2*g+j)*T.m 3+(2*g*j+B-g^2)*T.m 2-(B-g^2)*j*T.m 1

def squareRead (T : Jet R) (g : R) : R :=
  T.m 4-4*g*T.m 3+2*g^2*T.m 2+4*g^3*T.m 1+g^4*T.m 0

def gate (T : Jet R) (g B x y : R) : R :=
  let L:=x-y
  let a:=T.y1-y*T.y0
  let b:=x*T.y0-T.y1
  let mx:=markRead T g B y
  let my:=markRead T g B x
  (L^2*squareRead T g+4*L*(kappa g x*a+kappa g y*b))*mx*my+
    4*a^2*contact g B y x*my+4*b^2*contact g B x y*mx

omit [DecidableEq I] in
theorem mark_paid (r z h Y : I→R) (g B j : R) :
    markRead (measured r z h Y) g B j=∑ l,r l*z l*contact g B j (h l) := by
  unfold markRead measured
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  unfold contact donor
  ring

omit [DecidableEq I] in
theorem square_paid (r z h Y : I→R) (g : R) :
    squareRead (measured r z h Y) g=∑ l,r l*z l*(kappa g (h l))^2 := by
  unfold squareRead measured
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  unfold kappa
  ring

/-- The original five-site statement expressed entirely in the small
moment jet. It is valid with repeated clocks and arbitrary zero masses. -/
theorem gate_zero {r z h Y q : I→R} {g B : R} {i j : I} (ne : i≠j)
    (defect : ∀ l,z l*(q l-kappa g (h l))=2*Y l)
    (square : (∑ l,r l*z l*(q l)^2)=0)
    (sites : ∀ l,r l≠0 → l≠i → l≠j → h l=0 ∨ donor g B (h l)=0)
    (supp : ∀ l,l≠i → l≠j → r l*Y l=0) :
    gate (measured r z h Y) g B (h i) (h j)=0 := by
  let T:=measured r z h Y
  have ci : markRead T g B (h j)=r i*z i*contact g B (h j) (h i):=
    (mark_paid r z h Y g B _).trans (contact_read sites)
  have cj : markRead T g B (h i)=r j*z j*contact g B (h i) (h j):=
    (mark_paid r z h Y g B _).trans (contact_read (fun l v a b=>sites l v b a))
  have u:=two_site_square ne defect square supp ci cj
  rw [←square_paid r z h Y g] at u
  have v : T.y0=r i*Y i+r j*Y j:=sum_at_two ne supp
  have w : T.y1=h i*(r i*Y i)+h j*(r j*Y j):=
    sum_at_two ne (fun l a b=>by rw [supp l a b,mul_zero])
  change gate T _ _ _ _=0
  unfold gate
  rw [v,w]
  change (squareRead T g+_)*_*_+_+_=0 at u
  linear_combination (h i-h j)^2*u

end RKResearch.Certified.TwoSiteSquare
