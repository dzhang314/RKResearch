module

public import Init

@[expose] public section

namespace RKCert.OriginReciprocalPacked

/-- All integrations are multiplied by 27720. The largest denominator
needed for these inputs is 11, including the constant reciprocal row. -/
abbrev VPoly := List Int
def atc (P : VPoly) (i : Nat) : Int := P[i]?.getD 0
def addP (P Q : VPoly) : VPoly :=
  (List.range (max P.length Q.length)).map (fun i=>atc P i+atc Q i)
def scaleP (a : Int) (P : VPoly) : VPoly := P.map (a * ·)
def subP (P Q : VPoly) : VPoly := addP P (scaleP (-1) Q)
def mulP (P Q : VPoly) : VPoly :=
  (List.range (P.length+Q.length-1)).map (fun k=>
    (List.range (k+1)).foldl (fun z i=>z+atc P i*atc Q (k-i)) 0)
def moment (P : VPoly) (k : Nat) : Int :=
  P.zipIdx.foldl (fun z (a,i)=>z+a*Int.ofNat (27720/(i+k+1))) 0
def monom (k : Nat) : VPoly := List.replicate k 0++[1]
def omega (c : Int) : Int := 210*c^3-336*c^2+168*c-28
def vc (c : Int) : VPoly :=
  [75*c^3-108*c^2+45*c-5,
   -3*(175*c^3-244*c^2+97*c-10),
   3*(350*c^3-476*c^2+183*c-18),
   -15*(42*c^3-56*c^2+21*c-2)]
def baseB (c : Int) : VPoly := [0,c,-(1+c),1]
def outer (c R : Int) (T : VPoly) : Int × Int :=
  let W := mulP (mulP (baseB c) [-R,1]) T
  let a := moment W 0
  let b := moment W 1
  let d := moment W 2
  (d-c*b,c*(c-1)*a+(2+c*omega c-c)*b)

def cbasis (c R : Int) (k : Nat) : VPoly :=
  let (u1,u2):=outer c R (monom 0)
  let (v1,v2):=outer c R (monom 1)
  let (w1,w2):=outer c R (monom k)
  let d:=u1*v2-v1*u2
  [v1*w2-v2*w1,v1*0+u2*w1-u1*w2,if k==2 then d else 0,if k==3 then d else 0]

def rows (c R tau : Int) (T : VPoly) : List (List Int) :=
  let B:=baseB c
  let V:=vc c
  let P:=[tau,tau*omega c-c,1]
  let W:=mulP (mulP B T) P
  let E0:=moment W 0
  let E1:=moment W 1
  let BT:=mulP (mulP B [-R,1]) T
  let f0:=moment BT 0
  let f1:=moment BT 1
  let f3:=moment BT 3
  let k:=tau*(f1-c*f0)
  let Psi:=mulP (mulP (mulP [-1,1] [-c,1]) P)
    (subP (scaleP (atc T 0) V) (scaleP (atc V 0) T))
  let EV:=mulP (mulP B [-1,1]) V
  let e1:=moment EV 1
  let e3:=moment EV 3
  let G:=mulP (mulP B (subP (scaleP f1 V) (scaleP e1 T))) P
  [[E0*R*c*c-2*k*c, E0*(-R*c-c*c)+E1*c+(c+2)*k, -E1*R*c*c+k*c*c],
   [-moment Psi 1,moment Psi 0,moment Psi 2],
   [moment G 1,-moment G 0,f1*e3-e1*f3-moment G 2]]

def det (rows : List (List Int)) : Int :=
  let a:=rows[0]?.getD []
  let b:=rows[1]?.getD []
  let c:=rows[2]?.getD []
  atc a 0*(atc b 1*atc c 2-atc b 2*atc c 1)-
    atc a 1*(atc b 0*atc c 2-atc b 2*atc c 0)+
    atc a 2*(atc b 0*atc c 1-atc b 1*atc c 0)

def base : Int := 2^384
def packedC : Int := base
def packedR : Int := base^64
def packedTau : Int := base^1024
def packed (x y : Int) : Int :=
  det (rows packedC packedR packedTau
    (addP (scaleP x (cbasis packedC packedR 2)) (scaleP y (cbasis packedC packedR 3))))

set_option maxHeartbeats 0
set_option maxRecDepth 50000

theorem packed_side2 : packed 1 0=0 := by decide +kernel
theorem packed_side3 : packed 0 1=0 := by decide +kernel
theorem packed_sum : packed 1 1=0 := by decide +kernel
theorem packed_difference : packed 1 (-1)=0 := by decide +kernel

end RKCert.OriginReciprocalPacked

#print axioms RKCert.OriginReciprocalPacked.packed_side2
#print axioms RKCert.OriginReciprocalPacked.packed_side3
#print axioms RKCert.OriginReciprocalPacked.packed_sum
#print axioms RKCert.OriginReciprocalPacked.packed_difference
