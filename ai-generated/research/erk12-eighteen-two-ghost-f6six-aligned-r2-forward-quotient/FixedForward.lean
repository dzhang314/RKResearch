module

public import Init

@[expose] public section
namespace RKResearch.ERK12AlignedForwardQuotient

abbrev Poly := List Int

def coeff (p : Poly) (i : Nat) : Int := p[i]?.getD 0

def add (p q : Poly) : Poly :=
  (List.range (max p.length q.length)).map (fun i => coeff p i + coeff q i)

def scale (k : Int) (p : Poly) : Poly := p.map (k * ·)

def sub (p q : Poly) : Poly := add p (scale (-1) q)

def mul (p q : Poly) : Poly :=
  (List.range (p.length+q.length)).map fun i =>
    (List.range (i+1)).foldl (fun acc j => acc + coeff p j * coeff q (i-j)) 0

def equal (p q : Poly) : Bool :=
  (List.range (max p.length q.length)).all fun i => coeff p i == coeff q i

/- The fixed multipliers are divisible at all primitive coefficients used. -/
def primitive (n : Int) (p : Poly) : Poly :=
  0 :: p.zipIdx.map (fun (a,j) => n*a / Int.ofNat (j+1))

def exactPrimitive (n : Int) (p : Poly) : Bool :=
  p.zipIdx.all (fun (a,j) => (n*a) % Int.ofNat (j+1) == 0)

def value (p : Poly) (x : Int) : Int := p.reverse.foldl (fun z a => x*z+a) 0

def homogeneous (p : Poly) (x y : Int) (n : Nat) : Int :=
  p.zipIdx.foldl (fun z (a,j) => z+a*x^j*y^(n-j)) 0

def XsubOne : Poly := [-1,1]
def twelveXsubSeven : Poly := [-7,12]

def D : Poly := [-1, 20, -120, 300, -330, 132]
def U : Poly := [0, 0, 20, -240, 900, -1320, 660]
def FT : Poly := [0, -1, 20, -120, 300, -330, 132]
def Fin : Poly := [0, 175, -1850, 5600, -6300, 2310]
def f0 : Poly := [0, -5, 70, -280, 420, -210]
def q0 : Poly := [0, 5, -10]
def r0 : Poly := [0, -35]
def f1 : Poly := [0, 5, -80, 360, -600, 330]
def q1 : Poly := [0, -5]
def r1 : Poly := [0, 50]
def f2 : Poly := [0, -20, 360, -1800, 3300, -1980]
def q2 : Poly := [0, -20]
def r2 : Poly := [0, -600]
def qFin : Poly := [0, -175, 1430, -1320]
def qJFT : Poly := [0, 0, 1]
def qLast : Poly := [0, 1225, -2100]

theorem fixedDenominators :
    homogeneous D 7 12 5=21732 ∧ exactPrimitive 42 FT=true ∧
    exactPrimitive 48 Fin=true ∧ exactPrimitive 14700 FT=true ∧
    exactPrimitive 60 f0=true ∧ exactPrimitive 60 f1=true ∧
    exactPrimitive 60 f2=true := by decide

theorem anchoredProfiles :
    equal (sub f0 (scale 2 (mul U XsubOne))) (mul D q0)=true ∧
    equal (sub f1 U) (mul D q1)=true ∧
    equal (sub (mul XsubOne f2) U) (mul D q2)=true ∧
    equal (sub (primitive 60 f0) (mul [7,-12] f0)) (mul D r0)=true ∧
    equal (sub (primitive 60 f1) (mul [10,-10] f1)) (mul D r1)=true ∧
    equal (sub (primitive 60 f2) (mul [30,-30] f2)) (mul D r2)=true := by decide

theorem genuineAlias :
    equal (sub Fin (scale 22 (mul (mul U XsubOne) twelveXsubSeven)))
        (mul D qFin)=true ∧
    equal (sub (primitive 42 FT) (mul XsubOne U)) (mul D qJFT)=true ∧
    equal (add (sub (primitive 48 Fin) (primitive 14700 FT))
               (mul twelveXsubSeven Fin)) (mul D qLast)=true ∧
    value (primitive 42 FT) 1=1 := by decide

end RKResearch.ERK12AlignedForwardQuotient

#print axioms RKResearch.ERK12AlignedForwardQuotient.fixedDenominators
#print axioms RKResearch.ERK12AlignedForwardQuotient.anchoredProfiles
#print axioms RKResearch.ERK12AlignedForwardQuotient.genuineAlias
