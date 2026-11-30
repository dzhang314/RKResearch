module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.SecondQuietPrimitive

abbrev Aff := Int × Int

def addA (u v : Aff) : Aff := (u.1+v.1,u.2+v.2)
def scaleA (n : Int) (u : Aff) : Aff := (n*u.1,n*u.2)

def addP : List Aff → List Aff → List Aff
  | [], b => b
  | a, [] => a
  | h::t, k::u => addA h k :: addP t u

def mulP : List Int → List Aff → List Aff
  | [], _ => []
  | h::t, b => addP (b.map (scaleA h)) ((0,0)::mulP t b)

def tenG : List Aff := [(4,3),(-12,-12),(0,10),(10,0)]

def primitive60 (f : List Aff) : List Aff :=
  (0,0)::List.zipWith scaleA [60,30,20,15,12,10] f

/-- Coefficients in Z, each affine in the scaled cubic parameter a. -/
theorem secondFactor :
    primitive60 (mulP [0,-1,1] tenG) =
      mulP [0,0,10,-20,10] [(-12,-9),(8,12),(10,0)] :=
  by decide

theorem guardedDegrees :
    (16*12-10*9-8*12 : Int)=6 ∧
    32+32+20+16+2*16+120=252 ∧
    (List.sum [1,1,7,36,75] : Nat)=120 := by decide

theorem trueCosts :
    3+2=5 ∧ 4+1=5 ∧ 5+1=6 ∧ 4+7=11 ∧ 5+3=8 := by decide

end RKCert.Research.ERK12.SecondQuietPrimitive
