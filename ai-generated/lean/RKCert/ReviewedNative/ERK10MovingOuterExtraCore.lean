module

public import Init

/-! Exact direct moment-row and split tests for extra projective residues. -/

@[expose] public section
namespace RKCert.MovingOuterExtraCore
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def rem (p : Nat) (a : Int) : Int := a % Int.ofNat p

def inv (p n : Nat) : Int :=
  Int.ofNat (((List.range p).find? fun u => (n*u)%p == 1).getD 0)

def getCoeff (xs : List Int) (n : Nat) : Int := xs[n]?.getD 0

def momentWeights (p : Nat) : List Int :=
  (List.range 9).map (fun j => rem p (inv p (j+1)-inv p (j+2)))

def factorY (p : Nat) (q : List Int) (f g : Nat) : List Int :=
  (0::q).zipWith (fun a b => rem p (Int.ofNat g*a-Int.ofNat f*b)) (q++[0])

def rows (p : Nat) (ww : List Int) (c d f g : Nat) : List (List Int) :=
  let C : Int := Int.ofNat c
  let A := rem p (C*(C-1))
  let B := rem p (C*(210*C^3-336*C^2+168*C-29)+2)
  let M := if d==0 then [0,0,1] else [0,0,rem p (C*C),rem p (-2*C),1]
  let H := if d==0 then [0,0,0,1] else [0,rem p (-C*A),rem p (A-C*B),B]
  let JM := 0 :: M.zipIdx.map (fun (mi, i) => rem p (mi*inv p (i+1)))
  [JM,factorY p M f g,factorY p H f g].map (fun q =>
    (List.range 4).map (fun j => rem p
      (q.zipIdx.foldl (fun acc (a,i)=>acc+a*getCoeff ww (i+j)) 0)))

def det (M : List (List Int)) (i j k : Nat) : Int :=
  let a:=M[0]?.getD []
  let b:=M[1]?.getD []
  let c:=M[2]?.getD []
  getCoeff a i*(getCoeff b j*getCoeff c k-getCoeff b k*getCoeff c j) -
    getCoeff a j*(getCoeff b i*getCoeff c k-getCoeff b k*getCoeff c i) +
    getCoeff a k*(getCoeff b i*getCoeff c j-getCoeff b j*getCoeff c i)

def kernel (p : Nat) (M : List (List Int)) : List Int :=
  [rem p (det M 1 2 3),rem p (-(det M 0 2 3)),rem p (det M 0 1 3),rem p (-(det M 0 1 2))]

def reject (p : Nat) (a qs : List Int) : Bool :=
  let u := getCoeff a 0
  let v := getCoeff a 1
  let w := getCoeff a 2
  let z := getCoeff a 3
  z != 0 && !(List.range p).any (fun i =>
    let r := Int.ofNat i
    let s := w+r*z
    let t := v+r*s
    rem p (u+r*t)==0 && qs.contains (rem p (s*s-4*z*t)))

def sweep (p clock : Nat) (fixedF : Bool) : Bool :=
  let qs := (List.range p).map (fun i => rem p (Int.ofNat (i*i)))
  let ww := momentWeights p
  let proj := ((List.range p).map fun j => (j,1)) ++ [(1,0)]
  proj.all (fun (j,k) => reject p
    (kernel p (if fixedF then rows p ww j k clock 1 else rows p ww clock 1 j k)) qs)

theorem second_17_14 : sweep 17 14 true = true := by decide +kernel
theorem first_53_38 : sweep 53 38 false = true := by decide +kernel
theorem first_89_86 : sweep 89 86 false = true := by decide +kernel
theorem first_127_94 : sweep 127 94 false = true := by decide +kernel
theorem first_131_34 : sweep 131 34 false = true := by decide +kernel

end RKCert.MovingOuterExtraCore
#print axioms RKCert.MovingOuterExtraCore.second_17_14
#print axioms RKCert.MovingOuterExtraCore.first_53_38
#print axioms RKCert.MovingOuterExtraCore.first_89_86
#print axioms RKCert.MovingOuterExtraCore.first_127_94
#print axioms RKCert.MovingOuterExtraCore.first_131_34
