module

public import RKCert.ReviewedNative.GradedAdjacentSingletonPencil
import Mathlib.Tactic.Ring

@[expose] public section

/-! On two consecutive singleton levels the strict read has rank at most
one, and both its mixed determinants with the identity and clock reads
vanish. No invertibility of either restricted frame is required. -/
namespace RKResearch.Certified.GradedPathHeight.MiddlePencil
open scoped Matrix
variable {I K : Type*} [Fintype I] [DecidableEq I] [CommRing K]
variable {N : Matrix I I K} {b : I→K} {height : ℕ}

abbrev Two (K : Type*) := Bool→Bool→K

def detTwo (a : Two K) :=
  a false false*a true true-a false true*a true false

def polar (a t : Two K) :=
  a false false*t true true+t false false*a true true-
  a false true*t true false-t false true*a true false

def massRead (r e : Bool→I→K) : Two K:=fun a j=>r a ⬝ᵥ e j
def clockRead (c : I→K) (r e : Bool→I→K) : Two K:=fun a j=>r a ⬝ᵥ (fun i=>c i*e j i)
def hopRead (N : Matrix I I K) (r e : Bool→I→K) : Two K:=fun a j=>r a ⬝ᵥ (N *ᵥ e j)

structure Gates (m c t : Two K) : Prop where
  strict : detTwo t=0
  mixedMass : polar m t=0
  mixedClock : polar c t=0

theorem on_two_levels (D : Profile N b height) {k : ℕ} {i j : I}
    (left : D.Alone k i) (right : D.Alone (k+1) j)
    (c : I→K) (r e : Bool→I→K) (hr : ∀s,D.Row (k+1) (r s)) (he : ∀s,D.Col k (e s)) :
    Gates (massRead r e) (clockRead c r e) (hopRead N r e) := by
  have m (a u : Bool) : massRead r e a u=r a i*e u i+r a j*e u j :=
    D.adjacent_dot left right (hr a) (he u)
  have ccol (u : Bool) : D.Col k (fun s=>c s*e u s):=by
    intro s hs nz
    change c s*e u s≠0 at nz
    exact he u s hs (fun z=>nz (by rw [z,mul_zero]))
  have clock (a u : Bool) : clockRead c r e a u=r a i*(c i*e u i)+r a j*(c j*e u j) :=
    D.adjacent_dot left right (hr a) (ccol u)
  have strict (a u : Bool) : hopRead N r e a u=r a j*(N j i*e u i) := by
    simpa only [hopRead,pow_one] using D.two_cut (n:=1) rfl left right (hr a) (he u)
  constructor
  · simp only [detTwo,strict];ring
  · simp only [polar,m,strict];ring
  · simp only [polar,clock,strict];ring

end RKResearch.Certified.GradedPathHeight.MiddlePencil
