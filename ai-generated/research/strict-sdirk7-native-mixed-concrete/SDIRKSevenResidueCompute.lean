module
public import Init

@[expose] public section

/-! # Executable checked arithmetic at a monic polynomial relation -/
namespace RKResearch.Certified.MixedResidue

abbrev Vec := List Nat

def addR (p : Nat) : Vec → Vec → Vec
  | [], b => b
  | a, [] => a
  | a::as,b::bs => (a+b)%p::addR p as bs

def scaleR (p k : Nat) (a : Vec) : Vec :=
  if k=0 then [] else a.map (fun i => (k*i)%p)

def fromInt (p : Nat) (i : Int) : Nat := (i % (p:Int)).toNat

def pad (d : Nat) (a : Vec) : Vec := a ++ List.replicate (d-a.length) 0

def splitTop : Nat → Vec → Vec × Nat
  | 0,a => ([],a.headD 0)
  | _+1,[] => ([],0)
  | d+1,c::cs => let r:=splitTop d cs; (c::r.1,r.2)

/-- `rel` is the ascending coefficient list for the right side of X^(d+1). -/
def shiftR (p d : Nat) (rel a : Vec) : Vec :=
  if a.isEmpty then [] else
  let r:=splitTop d a
  addR p (0::r.1) (scaleR p r.2 rel)

def mulR (p d : Nat) (rel a b : Vec) : Vec :=
  a.foldr (fun c t => addR p (scaleR p c b) (shiftR p d rel t)) []

structure Config where
  prime : Nat
  lowWidth : Nat
  rel : Vec
  inverses : List (Vec × Vec)

def Config.width (c : Config) : Nat := c.lowWidth+1

structure Value where
  coeffs : Vec
  passed : Bool
  deriving Repr

def iConst (c : Config) (n : Int) : Value :=
  ⟨[fromInt c.prime n],true⟩

def vRoot (_c : Config) : Value := ⟨[0,1],true⟩

def vAdd (c : Config) (a b : Value) : Value :=
  ⟨addR c.prime a.coeffs b.coeffs,a.passed && b.passed⟩

def vNeg (c : Config) (a : Value) : Value :=
  ⟨a.coeffs.map (fun (n : Nat) =>fromInt c.prime (-(Int.ofNat n))),a.passed⟩

def vMul (c : Config) (a b : Value) : Value :=
  ⟨mulR c.prime c.lowWidth c.rel a.coeffs b.coeffs,a.passed && b.passed⟩

def invCandidate (c : Config) (a : Vec) : Vec :=
  ((c.inverses.find? (fun q=>q.1==a)).map Prod.snd).getD []

def vInv (c : Config) (a : Value) : Value :=
  let u:=invCandidate c (pad c.width a.coeffs)
  ⟨u,a.passed && (u.length == c.width) &&
    (pad c.width (mulR c.prime c.lowWidth c.rel a.coeffs u) == pad c.width [1])⟩

/-- Only these five program operations are abstract. On the residue
side an inverse is accepted by a tested multiplication, not by lookup alone. -/
class Arithmetic (R : Type u) extends IntCast R, Add R, Mul R, Neg R, Inv R

@[implicit_reducible] def vOps (c : Config) : Arithmetic Value where
  intCast := iConst c
  add := vAdd c
  mul := vMul c
  neg := vNeg c
  inv := vInv c

section Program
variable {R : Type u} [Arithmetic R]
def numR (n : Nat) : R := (Int.ofNat n:R)
def subR (x y : R) : R := x+(-y)
def divR (x y : R) : R := x*y⁻¹

scoped infixl:65 " ⊖ " => subR
scoped infixl:70 " ⊘ " => divR

def powR (x : R) : Nat → R
  | 0 => numR 1
  | n+1 => x * powR x n
scoped infixr:80 " ⇈ " => powR

def horner (x : R) (a : List Int) : R := a.foldr (fun (t:Int) (y:R) => (t:R)+x*y) (numR 0)

def bihorner (z v : R) (a : List (List Int)) : R :=
  a.foldr (fun t y=>horner z t+v*y) (numR 0)

def addCoeffs : List R → List R → List R
  | [], b => b
  | a, [] => a
  | a::as,b::bs => (a+b)::addCoeffs as bs

def nodalCons (x : R) (a : List R) : List R :=
  addCoeffs (numR 0::a) (a.map (fun b=> -x*b))

def nodalCoeffs (xs : List R) : List R := xs.foldr nodalCons [numR 1]

def meanFrom (z : R) : Nat → List R → R
  | _, [] => numR 0
  | j, a::as => a*((z ⇈ j) ⊘ numR (j+1))+meanFrom z (j+1) as

def withP₂ (f : List R) : List R :=
  addCoeffs (f.map (fun x=>numR 2*x)) (addCoeffs (numR 0::f.map (fun x=> -(numR 4)*x)) (numR 0::numR 0::f))

structure Trio (R : Type u) where
  r0 : R
  r1 : R
  r2 : R

def Trio.map (f : R→R) (a : Trio R) : Trio R := ⟨f a.r0,f a.r1,f a.r2⟩
def Trio.zip (f : R→R→R) (a b : Trio R) : Trio R := ⟨f a.r0 b.r0,f a.r1 b.r1,f a.r2 b.r2⟩

def samples (v : R) : Trio R :=
  ⟨(v ⇈ 2)*(v ⊖ numR 1), -v*(v ⊖ numR 2)*(numR 2*v ⊖ numR 1), ((v ⊖ numR 2)*((v ⊖ numR 1) ⇈ 2)) ⊘ numR 2⟩

def seedAt (h : Trio R) (y : R) : R := h.r0+h.r1*y+h.r2*(y ⇈ 2)

def primitiveAt (h : Trio R) (y : R) : R :=
  -h.r0+(h.r0 ⊖ h.r1)*y+((h.r1 ⊘ numR 2) ⊖ h.r2)*(y ⇈ 2)+(h.r2 ⊘ numR 3)*(y ⇈ 3)

def kappa (v : R) : R := numR 1+numR 2*v ⊖ (v ⇈ 2)

def lerp3 (r : Trio R) (c : R) (f : Trio R) : R :=
  f.r0*((c ⊖ r.r1)*(c ⊖ r.r2)) ⊘ ((r.r0 ⊖ r.r1)*(r.r0 ⊖ r.r2))+
  f.r1*((c ⊖ r.r0)*(c ⊖ r.r2)) ⊘ ((r.r1 ⊖ r.r0)*(r.r1 ⊖ r.r2))+
  f.r2*((c ⊖ r.r0)*(c ⊖ r.r1)) ⊘ ((r.r2 ⊖ r.r0)*(r.r2 ⊖ r.r1))

def det3 (u v f : Trio R) : R :=
  u.r0*(v.r1*f.r2 ⊖ v.r2*f.r1) ⊖ u.r1*(v.r0*f.r2 ⊖ v.r2*f.r0)+u.r2*(v.r0*f.r1 ⊖ v.r1*f.r0)

/-- The six fixed physical clock positions, written with their true anchor
shifts. The two omitted head clocks are not assigned synthetic values. -/
def anchorCoreOn (z v a c : R) (r : Trio R) : R × R :=
  let r0:=r.r0
  let r1:=r.r1
  let r2:=r.r2
  let h := samples v
  let kr := r.map (fun x=>seedAt h (z ⊖ x) ⊘ seedAt h (numR 1))
  let gc := primitiveAt h (z ⊖ c)
  let e1 := -primitiveAt h (numR 1)
  let e2 := -primitiveAt h (numR 1+v) ⊘ kappa v
  let ec := e1+((e2 ⊖ e1) ⊘ v)*(z ⊖ c ⊖ numR 1)
  let μ := meanFrom z 0
  let B := μ (nodalCoeffs [a,c,r0,r1,r2])
  let D := μ (nodalCons (numR 1) (nodalCoeffs [a,c,r0,r1,r2]))
  let nC := nodalCoeffs [a,r0,r1,r2]
  let nR : Trio (List R) := ⟨nodalCoeffs [a,c,r1,r2],nodalCoeffs [a,c,r0,r2],nodalCoeffs [a,c,r0,r1]⟩
  let V : Trio R := ⟨μ (nodalCons (numR 1) nR.r0),μ (nodalCons (numR 1) nR.r1),μ (nodalCons (numR 1) nR.r2)⟩
  let Vc := μ (nodalCons (numR 1) nC)
  let U := kr.zip (·*·) ⟨(r0 ⊖ numR 1)*μ (withP₂ nR.r0),(r1 ⊖ numR 1)*μ (withP₂ nR.r1),(r2 ⊖ numR 1)*μ (withP₂ nR.r2)⟩
  let α := ec*lerp3 r c kr+gc
  let b := ec*lerp3 r c (kr.zip (·*·) V)+gc*Vc
  let η := -b ⊘ α
  let Vr := kr.zip (fun k w=>k*(w+η)) V
  let Fr := r.map (fun x=>B+D*(x ⊖ numR 1) ⊖ η*((x ⇈ 2) ⊖ numR 4*x+numR 2))
  (α,det3 U Vr Fr)

def anchorCore (z v a c : R) : R×R :=
  anchorCoreOn z v a c ⟨z ⊖ numR 1 ⊖ numR 2*v,z ⊖ numR 1 ⊖ v,z ⊖ numR 1⟩

end Program

end RKResearch.Certified.MixedResidue
end
