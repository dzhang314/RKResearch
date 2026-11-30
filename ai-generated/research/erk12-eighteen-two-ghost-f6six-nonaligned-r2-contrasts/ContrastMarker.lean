module

public import Init

@[expose] public section
namespace RKResearch.ERK12RankTwoContrastMarker

open Lean

/-- Cleared two scalar adjoints at a true raw ghost with only one
earlier nonzero ordinary reflected clock t. -/
theorem rawGhostTooEarly {R : Type u} [Grind.CommRing R]
    (r t s : R) (split : ∀ a b : R, a*b=0 → a=0 ∨ b=0)
    (hr : r≠0) (ht : t≠0) (h₁ : 2*s = -r)
    (h₂ : 3*(t*s) = -t*r) : False := by
  have h : t*r=0 := by
    calc
      t*r = 2*(3*(t*s))-3*t*(2*s) := by rw [h₂,h₁]; grind only
      _ = 0 := by grind only
  exact hr ((split _ _ h).resolve_left ht)

def d4 (x : Int) : Int := 1+x*(-14+x*(56+x*(-84+x*42)))
def d5 (x : Int) : Int := -1+x*(20+x*(-120+x*(300+x*(-330+x*132))))
def d5p (x : Int) : Int := 20+x*(-240+x*(900+x*(-1320+x*660)))
def roots : List Int := [52,81,91,101,130]

theorem adjacentJacobiSplit :
    roots.Nodup ∧ (132:Int)%181≠0 ∧ (42:Int)%181≠0 ∧
    roots.map (fun x => d5 x % 181) = [0,0,0,0,0] ∧
    roots.all (fun x => x != 0 && x != 1 && d5p x % 181 != 0)=true ∧
    roots.map (fun x => d4 x % 181) = [21,172,68,172,21] := by decide

end RKResearch.ERK12RankTwoContrastMarker

#print axioms RKResearch.ERK12RankTwoContrastMarker.rawGhostTooEarly
#print axioms RKResearch.ERK12RankTwoContrastMarker.adjacentJacobiSplit
