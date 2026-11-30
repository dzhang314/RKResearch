module
public import SDIRKSevenFourClockGZProgram
public import SDIRKSevenCausalPseudoProgram
public import SDIRKSevenSingularSpectralProgram

@[expose] public section
namespace RKResearch.Certified.MixedResidue.AAFour

open TowerVector

section Tape
variable {A : Type u} [Arithmetic A]

/-- Integral clearance in the scaled clock y=Lz. For m,n bank columns
the fixed actual scale has exponent (m−1)+(n−1). -/
def fourGScaledBeta {m n : Nat} (y l : A) (h : Fin m→A) (k : Fin n→A) (d : Nat) : A :=
  ghostSum (List.ofFn (fun i=>ghostSum (List.ofFn (fun j=>
    h i*k j*(y⇈(i.val+j.val))*(l⇈(m-1+(n-1)-(i.val+j.val)))*
      numR (ghostBetaWeight i.val j.val d)))))

def fourGPairTape (y l u v : A) : A×A :=
  let h := ghostBank false u
  let k := simpleGBank v
  let f := ghostAdvance h
  let g := ghostAdvance k
  let t := fourGScaledBeta y l h g 0
  let h₁ := fourGScaledBeta y l h g 1
  let k₁ := fourGScaledBeta y l f k 1
  (fourGScaledBeta y l f g 0,
    fourGScaledBeta y l h k 2*t⇈2 ⊖
        (h₁+k₁)*fourGScaledBeta y l h k 1*t+h₁*k₁*fourGScaledBeta y l h k 0)

def fourGPseudoA (q p : List A) : List A := causalFixedPseudoRemainder p q 9 3
def fourGPseudoB (q p : List A) : List A := causalFixedPseudoRemainder q (fourGPseudoA q p) 3 2

def fourGPseudoConst (q p : List A) : A :=
  let a := fourGPseudoA q p
  let b := fourGPseudoB q p
  let b₀ := b[0]?.getD (numR 0)
  let b₁ := b[1]?.getD (numR 0)
  a[2]?.getD (numR 0)*(b₀⇈2) ⊖ a[1]?.getD (numR 0)*b₀*b₁+
    a[0]?.getD (numR 0)*(b₁⇈2)
end Tape

local instance : Arithmetic Int := coeffIntArith
abbrev GVVec := TowerVector.Vec Int 2
abbrev GZVec := TowerVector.Vec GVVec 5

def fourGVRel : GVVec := ⟨[-2,1,4],by decide⟩
@[implicit_reducible] def fourGVOps : Arithmetic GVVec := gOps (·==0) fourGVRel
local instance : Arithmetic GVVec := fourGVOps

def fourGVRoot : GVVec := gRoot 1
def fourGVZero (a : GVVec) : Bool := a.val.all (·==0)
def fourGVLoad (x : List Int) : GVVec := ⟨x.take 3,List.length_take_le _ _⟩

def fourGZRel : GZVec :=
  ⟨[fourGVLoad [45875200, -183500800, -321126400],fourGVLoad [0, -51609600, -68812800],fourGVLoad [-1658880, -5468160, -4669440],fourGVLoad [-172800, -277120, -117760],fourGVLoad [-6720, -6720, -960],fourGVLoad [-120, -60, 0]],by decide⟩

@[implicit_reducible] def fourGZOps : Arithmetic GZVec := gOps fourGVZero fourGZRel
local instance : Arithmetic GZVec := fourGZOps

def fourGZRoot : GZVec := gRoot 4
def fourGZZero (a : GZVec) : Bool := a.val.all fourGVZero

def fourGLoad (s : String) : GZVec :=
  ⟨((singularDecodePower s).take 6).map fourGVLoad,by rw [List.length_map]; exact List.length_take_le _ _⟩

def fourGPolys : List GZVec×List GZVec :=
  letI : Arithmetic (List GZVec) := listArith GZVec
  let y : List GZVec := [fourGZRoot]
  let l : List GZVec := (-8:Int)
  let u : List GZVec := [numR 0,numR 1]
  let v : List GZVec := [gConst fourGVRoot]
  fourGPairTape y l u v

def fourGConst : GZVec := fourGPseudoConst fourGPolys.1 fourGPolys.2

def fourGTailPassed : Bool :=
  ((fourGPseudoA fourGPolys.1 fourGPolys.2).drop 3).all fourGZZero &&
  ((fourGPseudoB fourGPolys.1 fourGPolys.2).drop 2).all fourGZZero

def fourGUnitPassed (weight : GZVec) (n : Int) : Bool :=
  fourGZZero (weight*fourGConst ⊖ (n:GZVec))

end RKResearch.Certified.MixedResidue.AAFour
end
