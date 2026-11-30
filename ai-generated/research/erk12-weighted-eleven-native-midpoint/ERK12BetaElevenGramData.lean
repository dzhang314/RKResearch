module
public import Init

@[expose] public section
namespace RKResearch.Certified.Graded.WeightedNative.BetaFiveData

/-- Fin 2 indexes weight shifts 1 and 2, in that order. -/
def den (s : Fin 2) : Int := if s.val = 0 then 27720 else 55440

def gridOne : Array (Array Int) := #[
  #[4620,2310,1386,924,660],
  #[2310,1386,924,660,495],
  #[1386,924,660,495,385],
  #[924,660,495,385,308],
  #[660,495,385,308,252]]

def gridTwo : Array (Array Int) := #[
  #[2310,924,462,264,165],
  #[924,462,264,165,110],
  #[462,264,165,110,77],
  #[264,165,110,77,56],
  #[165,110,77,56,42]]

def inverseOne : Array (Array Int) := #[
  #[630,-6720,22680,-30240,13860],
  #[-6720,81480,-294840,410760,-194040],
  #[22680,-294840,1116360,-1605240,776160],
  #[-30240,410760,-1605240,2363760,-1164240],
  #[13860,-194040,776160,-1164240,582120]]

def inverseTwo : Array (Array Int) := #[
  #[1680,-20160,75600,-110880,55440],
  #[-20160,277200,-1118880,1718640,-887040],
  #[75600,-1118880,4742640,-7539840,3991680],
  #[-110880,1718640,-7539840,12307680,-6652800],
  #[55440,-887040,3991680,-6652800,3659040]]

def matGet (M : Array (Array Int)) (i j : Fin 5) : Int :=
  ((M[i.val]? ).getD #[])[j.val]?.getD 0

def grid (s : Fin 2) : Fin 5 → Fin 5 → Int :=
  matGet (if s.val = 0 then gridOne else gridTwo)

def inverse (s : Fin 2) : Fin 5 → Fin 5 → Int :=
  matGet (if s.val = 0 then inverseOne else inverseTwo)

/-- An Init-only factorial for the exact cleared moments. -/
def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

def clearedMul (s : Fin 2) (i j : Fin 5) : Int :=
  inverse s i 0*grid s 0 j+
  (inverse s i 1*grid s 1 j+
  (inverse s i 2*grid s 2 j+
  (inverse s i 3*grid s 3 j+inverse s i 4*grid s 4 j)))

theorem denominator_live : ∀ s : Fin 2, den s ≠ 0 := by decide

theorem cleared_moment : ∀ (s : Fin 2) (i j : Fin 5),
    grid s i j * (fac (s.val+1+(i.val+j.val+2)) : Int) =
      den s * (fac (i.val+j.val+1) : Int) := by decide

theorem cleared_inverse : ∀ (s : Fin 2) (i j : Fin 5),
    clearedMul s i j = if i=j then den s else 0 := by decide

#print axioms denominator_live
#print axioms cleared_moment
#print axioms cleared_inverse

end RKResearch.Certified.Graded.WeightedNative.BetaFiveData
end
