module

public import Init

@[expose] public section

namespace RKResearch.DIRK14.M5InvariantExactSupport

open Lean.Grind

variable {R : Type} [CommRing R]

theorem localCenter (p B Bw Bw2 L : R)
    (hp : p*B = p*L+Bw) (hw : Bw2=p*Bw) :
    p*B-Bw=p*L ∧ p*Bw-Bw2=0 := by
  grind only

theorem gradeCount (w v a d : Nat) (hd : d≤3) (hn : 14-d≤v)
    (hw : v≤w) (ha : d+1≤a) (h : 17=2+w+a) :
    w=14-d ∧ v=w ∧ a=d+1 := by
  omega

def D : List Int := [1,-27,225,-825,1485,-1287,429]
def L : List Int := [-1,56,-756,4200,-11550,16632,-12012,3432]
def H : List Int := [0,-1,28,-252,1050,-2310,2772,-1716,429]
def I : List Int := [-15,3516,-63588,399672,-1166550,1727880,-1261260,360360]
def Q : List Int :=
  [0,-243936,8635872,-86120832,377844096,-853776000,1037984640,-645765120,161441280]

def coeff (f : List Int) (j : Nat) : Int := f[j]?.getD 0

def mul (f g : List Int) : List Int :=
  (List.range (f.length+g.length-1)).map fun j =>
    (List.range (j+1)).foldl (fun s i => s+coeff f i*coeff g (j-i)) 0

def derivative (f : List Int) : List Int :=
  f.tail.zipIdx.map (fun (c,j) => c*((j:Int)+1))

def integratedQuotient840 (f : List Int) : List Int :=
  (List.range (f.length-1)).map (fun k =>
    (List.range (f.length-1-k)).foldl (fun s j =>
       s+coeff f (k+j+1)*(840/((j:Int)+1))) 0)

def constantSubtract (f : List Int) (x : Int) : List Int :=
  (f.headD 0 - x)::f.tail

theorem literalCardinalPolynomial :
    mul [0,-1,1] D=H ∧ derivative H=L ∧
    integratedQuotient840 H=I ∧
    constantSubtract ((mul I L).map (56 * ·)) 840=mul D Q := by
  decide

end RKResearch.DIRK14.M5InvariantExactSupport

#print axioms RKResearch.DIRK14.M5InvariantExactSupport.gradeCount
#print axioms RKResearch.DIRK14.M5InvariantExactSupport.literalCardinalPolynomial
