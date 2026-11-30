module
public import Init.Grind

@[expose] public section
namespace RKResearch.Certified.SDIRKSevenHiddenScalar

open Lean.Grind
variable {R : Type u} [CommRing R]

def headSeed (u : R) : R := 1+2*u-u^2

def headCubic (u : R) : R := 4*u^3-12*u^2+3*u+2

def headCloneDet (u x : R) : R :=
  let k := headSeed u
  (k*(k-1)-2*x*u)*(1+4*u+12*u^2-4*x*u)-(-k-4*x*u)*(4*u^2-2*x*u)

def firstReduced (u : R) : R := -4*u^2+5*u+2

def secondReduced (u : R) : R := -152*u^2+109*u+46

theorem headCloneDet_first (u : R) :
    headCloneDet u 0=headSeed u*u*(4*firstReduced u-3*headCubic u) := by
  simp only [headCloneDet,headSeed,firstReduced,headCubic]
  grind

theorem headCloneDet_second (u : R) :
    4*headCloneDet u u=u*(secondReduced u+(8*u^2-4*u-19)*headCubic u) := by
  simp only [headCloneDet,headSeed,secondReduced,headCubic]
  grind

/-- Pivots for the two physical clones use small integer Bézout
constants, not external root isolation or floating point. -/
theorem headClone_first_bezout (u : R) :
    (20*u-33)*headCubic u+(20*u^2-68*u+39)*firstReduced u=12 := by
  simp only [headCubic,firstReduced]
  grind

theorem headClone_second_bezout (u : R) :
    (97736*u-102007)*headCubic u+(2572*u^2-8556*u+4625)*secondReduced u=8736 := by
  simp only [headCubic,secondReduced]
  grind

#print axioms headCloneDet_first
#print axioms headCloneDet_second
#print axioms headClone_first_bezout
#print axioms headClone_second_bezout
end RKResearch.Certified.SDIRKSevenHiddenScalar
end
