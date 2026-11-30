module

public import Init

@[expose] public section

namespace RKCert.MovingOuterCore

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def coefficients : List (List (List Int)) := [[[0,0,-60],[0,60,1410],[5,-1725,-12576],[40,16692,56136],[-534,-78396,-137418],[1314,201984,185388],[-900,-289590,-127260],[0,214200,34020],[0,-63000,0]],[[0,0,360],[0,-360,-8712],[-30,10560,80160],[-198,-105108,-367872],[2994,507180,922530],[-7566,-1337952,-1271676],[5250,1957620,890820],[0,-1474200,-243180],[0,441000,0]],[[0,0,-648],[0,648,15984],[54,-19260,-150048],[306,195228,701316],[-5118,-958860,-1788108],[13188,2570064,2503284],[-9240,-3814440,-1780380],[0,2910600,493920],[0,-882000,0]],[[0,0,360],[0,-360,-9000],[-30,10800,85680],[-150,-110880,-405720],[2730,551460,1047060],[-7140,-1495200,-1483020],[5040,2242800,1067220],[0,-1728720,-299880],[0,529200,0]]]
def cuts : List (Nat × Nat) := [(13,7),(13,9),(13,11),(17,4),(23,5),(23,11),(29,3),(29,19),(31,20),(37,9),(41,13)]
def D : List Int := [1,-28,168,-336,210]
def Q5 : List Int := [-6,93,-463,1021,-1050,420]

def residues (p : Nat) : List (Nat × Nat) :=
  ((List.range p).map fun j=>(j,1))++[(1,0)]
def modPow (x d : Nat) (p : Nat) : Int := (Int.ofNat (x^d))%(Int.ofNat p)

def scalarCut (xs : List Int) (p : Nat) : Bool :=
  (xs.getLast?.getD 0) % Int.ofNat p != 0 &&
  (List.range p).all (fun j => (xs.zipIdx.foldl (fun z (a,k)=> z+a*modPow j k p) 0) % Int.ofNat p != 0)

def contract (p c : Nat) : List (List Int) :=
  let cp:=(List.range 9).map (fun i=>modPow c i p)
  coefficients.map (fun col => (List.range 3).map (fun j=>
    (col.zip cp).foldl (fun z (row,s)=>z+s*(row[j]?.getD 0)) 0 % Int.ofNat p))

def evaluate (p : Nat) (Q : List (List Int)) (f g : Nat) : List Int :=
  let fp:=[Int.ofNat (g*g),Int.ofNat (f*g),Int.ofNat (f*f)]
  Q.map (fun row=>(row.zip fp).foldl (fun t (a,b)=>t+a*b) 0 % Int.ofNat p)

def split (p : Nat) (a : List Int) : Bool :=
  let u:=a[0]?.getD 0
  let v:=a[1]?.getD 0
  let w:=a[2]?.getD 0
  let z:=a[3]?.getD 0
  let sq := (List.range p).map (fun i=>Int.ofNat (i*i) % Int.ofNat p)
  if z==0 then w==0 || sq.contains ((v*v-4*u*w)%Int.ofNat p)
  else (List.range p).any (fun i =>
    let r:=Int.ofNat i
    let s:=w+r*z
    let t:=v+r*s
    (u+r*t)%Int.ofNat p==0 && sq.contains ((s*s-4*z*t)%Int.ofNat p))

/-- A zero vector is retained by split; missing leading coefficients
are projective roots at infinity. -/
def rejects (p : Nat) (Q : List (List Int)) : Bool :=
  (residues p).all (fun (f,g)=> !(split p (evaluate p Q f g)))

def excluded (p c : Nat) : Bool := rejects p (contract p c)

theorem rank_D_no_projective_root : scalarCut D 11 = true := by decide +kernel
theorem rank_Q5_no_projective_root : scalarCut Q5 17 = true := by decide +kernel
#print axioms RKCert.MovingOuterCore.rank_D_no_projective_root
#print axioms RKCert.MovingOuterCore.rank_Q5_no_projective_root

def cut_13_7_coeff : List (List Int) := [[8,0,7],[9,7,6],[11,6,2],[0,9,9]]
theorem cut_13_7_contract : contract 13 7 = cut_13_7_coeff := by decide +kernel
theorem cut_13_7_split : rejects 13 cut_13_7_coeff = true := by decide +kernel
theorem cut_13_7 : excluded 13 7 = true := by
  rw [excluded,cut_13_7_contract,cut_13_7_split]
#print axioms RKCert.MovingOuterCore.cut_13_7

def cut_13_9_coeff : List (List Int) := [[7,9,12],[6,4,1],[5,12,3],[7,9,12]]
theorem cut_13_9_contract : contract 13 9 = cut_13_9_coeff := by decide +kernel
theorem cut_13_9_split : rejects 13 cut_13_9_coeff = true := by decide +kernel
theorem cut_13_9 : excluded 13 9 = true := by
  rw [excluded,cut_13_9_contract,cut_13_9_split]
#print axioms RKCert.MovingOuterCore.cut_13_9

def cut_13_11_coeff : List (List Int) := [[6,11,3],[9,11,5],[3,10,3],[10,11,0]]
theorem cut_13_11_contract : contract 13 11 = cut_13_11_coeff := by decide +kernel
theorem cut_13_11_split : rejects 13 cut_13_11_coeff = true := by decide +kernel
theorem cut_13_11 : excluded 13 11 = true := by
  rw [excluded,cut_13_11_contract,cut_13_11_split]
#print axioms RKCert.MovingOuterCore.cut_13_11

def cut_17_4_coeff : List (List Int) := [[0,0,0],[7,16,6],[6,4,10],[3,2,5]]
theorem cut_17_4_contract : contract 17 4 = cut_17_4_coeff := by decide +kernel
theorem cut_17_4_split : rejects 17 cut_17_4_coeff = true := by decide +kernel
theorem cut_17_4 : excluded 17 4 = true := by
  rw [excluded,cut_17_4_contract,cut_17_4_split]
#print axioms RKCert.MovingOuterCore.cut_17_4

def cut_23_5_coeff : List (List Int) := [[12,7,8],[22,9,7],[13,21,1],[7,6,20]]
theorem cut_23_5_contract : contract 23 5 = cut_23_5_coeff := by decide +kernel
theorem cut_23_5_split : rejects 23 cut_23_5_coeff = true := by decide +kernel
theorem cut_23_5 : excluded 23 5 = true := by
  rw [excluded,cut_23_5_contract,cut_23_5_split]
#print axioms RKCert.MovingOuterCore.cut_23_5

def cut_23_11_coeff : List (List Int) := [[17,16,4],[19,3,18],[16,11,20],[18,21,11]]
theorem cut_23_11_contract : contract 23 11 = cut_23_11_coeff := by decide +kernel
theorem cut_23_11_split : rejects 23 cut_23_11_coeff = true := by decide +kernel
theorem cut_23_11 : excluded 23 11 = true := by
  rw [excluded,cut_23_11_contract,cut_23_11_split]
#print axioms RKCert.MovingOuterCore.cut_23_11

def cut_29_3_coeff : List (List Int) := [[16,9,14],[5,1,8],[12,14,25],[3,18,28]]
theorem cut_29_3_contract : contract 29 3 = cut_29_3_coeff := by decide +kernel
theorem cut_29_3_split : rejects 29 cut_29_3_coeff = true := by decide +kernel
theorem cut_29_3 : excluded 29 3 = true := by
  rw [excluded,cut_29_3_contract,cut_29_3_split]
#print axioms RKCert.MovingOuterCore.cut_29_3

def cut_29_19_coeff : List (List Int) := [[22,24,14],[25,22,8],[5,16,19],[11,12,7]]
theorem cut_29_19_contract : contract 29 19 = cut_29_19_coeff := by decide +kernel
theorem cut_29_19_split : rejects 29 cut_29_19_coeff = true := by decide +kernel
theorem cut_29_19 : excluded 29 19 = true := by
  rw [excluded,cut_29_19_contract,cut_29_19_split]
#print axioms RKCert.MovingOuterCore.cut_29_19

def cut_31_20_coeff : List (List Int) := [[19,18,8],[5,8,7],[27,6,13],[2,28,9]]
theorem cut_31_20_contract : contract 31 20 = cut_31_20_coeff := by decide +kernel
theorem cut_31_20_split : rejects 31 cut_31_20_coeff = true := by decide +kernel
theorem cut_31_20 : excluded 31 20 = true := by
  rw [excluded,cut_31_20_contract,cut_31_20_split]
#print axioms RKCert.MovingOuterCore.cut_31_20

def cut_37_9_coeff : List (List Int) := [[3,8,12],[22,34,14],[28,13,1],[15,3,23]]
theorem cut_37_9_contract : contract 37 9 = cut_37_9_coeff := by decide +kernel
theorem cut_37_9_split : rejects 37 cut_37_9_coeff = true := by decide +kernel
theorem cut_37_9 : excluded 37 9 = true := by
  rw [excluded,cut_37_9_contract,cut_37_9_split]
#print axioms RKCert.MovingOuterCore.cut_37_9

def cut_41_13_coeff : List (List Int) := [[15,32,19],[31,6,1],[11,18,3],[19,5,35]]
theorem cut_41_13_contract : contract 41 13 = cut_41_13_coeff := by decide +kernel
theorem cut_41_13_split : rejects 41 cut_41_13_coeff = true := by decide +kernel
theorem cut_41_13 : excluded 41 13 = true := by
  rw [excluded,cut_41_13_contract,cut_41_13_split]
#print axioms RKCert.MovingOuterCore.cut_41_13


end RKCert.MovingOuterCore
