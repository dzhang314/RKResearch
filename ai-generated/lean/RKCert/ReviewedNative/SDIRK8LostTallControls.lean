module

public import RKCert.ReviewedNative.GradedSuffixTallRead
public import RKCert.ReviewedNative.SDIRK8FiveSlotLostHeads
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace RKResearch.Certified.Graded.DepthEight.LostHead
open ShiftedWords
variable {K : Type*} [Field K]

structure Tall (K : Type*) where
  a : K
  b : K
  c : K
  d : K
  e : K

def origins (g : K) (v : ℕ→K) : Tall K :=
  ⟨scan [.hop g] v 0,scan [.hop g,.hop g] v 0,scan [.hop g,.hop g,.hop g] v 0,
    scan [.hop g,.hop g,.hop g,.hop g] v 0,scan [.hop g,.hop g,.hop g,.hop g,.hop g] v 0⟩

def sTest (t : Tall K) := t.a*t.d^2-2*t.b*t.c*t.d+t.c^3
def rTest (g : K) (t : Tall K) :=
  -t.c*t.d^2+2*g*t.c^2*t.d+2*g^2*t.c^3-3*g^2*t.b*t.c*t.d-4*g*t.b*t.d^2

def oneSite (i : Fin 4) : Fin 4→Bool := fun j=>decide (j=i)
def twoSites (i k : Fin 4) : Fin 4→Bool := fun j=>decide (j=i ∨ j=k)

def LegalZeros (g : K) (v : ℕ→K) (c : Fin 4→K) (q : Fin 4) :=
  ∀f : Fin 4→Bool,f q=false → scan (five g c f) v 0=0

theorem remove_two_clocks {D U V X Y Z M a b : K} (ha : U-a*D=0)
    (hb : V-b*D=0) (pair : M-a*X-b*Y+a*b*Z=0) :
    D^2*M-D*(U*X+V*Y)+U*V*Z=0 := by
  rw [sub_eq_zero.mp ha,sub_eq_zero.mp hb]
  linear_combination D^2*pair

theorem recover_two {z w a b m n : K} (ha : a≠0) (hb : b≠0) (hd : m≠n)
    (u : a*(z+m*w)=0) (v : b*(z+n*w)=0) : z=0 ∧ w=0 := by
  have x:=(mul_eq_zero.mp u).resolve_left ha
  have y:=(mul_eq_zero.mp v).resolve_left hb
  have e : (m-n)*w=0:=by linear_combination x-y
  have zero:=(mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hd)
  exact ⟨by simpa [zero] using x,zero⟩

end RKResearch.Certified.Graded.DepthEight.LostHead
