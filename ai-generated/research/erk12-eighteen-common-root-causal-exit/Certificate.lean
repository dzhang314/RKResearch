module

public import Init

@[expose] public section

namespace RKResearch.ERK12CommonRootExit

def m (x : Int) : Int := x % 181
def mul (x y : Int) : Int := m (x*y)
def inv (x : Int) : Int :=
  let a := m x
  let a2 := mul a a
  let a4 := mul a2 a2
  let a8 := mul a4 a4
  let a16 := mul a8 a8
  let a32 := mul a16 a16
  let a64 := mul a32 a32
  let a128 := mul a64 a64
  mul (mul (mul (mul a128 a32) a16) a2) a

def div (a b : Int) : Int := mul a (inv b)
def D (x : Int) : Int := m (-1+x*(20+x*(-120+x*(300+x*(-330+x*132)))))
def Dp (x : Int) : Int := m (20+x*(-240+x*(900+x*(-1320+x*660))))
def Dpp (x : Int) : Int := m (-240+x*(1800+x*(-3960+x*2640)))
def root : List Int := [52,81,91,101,130]

theorem splitGuard :
    root.Nodup ∧
    (root.map D = [0,0,0,0,0]) ∧
    (root.all (fun x => x != 0 && x != 1 && Dp x != 0) = true) ∧
    m 132 ≠ 0 := by decide

def derivativeEntry (x y : Int) : Int :=
  if x=y then m (div 2 x + div (Dpp x) (2*Dp x))
  else div (x*x*Dp x) (y*y*Dp y*(x-y))

def quotient (y : Int) : List Int :=
  let a4 := m 132
  let a3 := m (-330+y*a4)
  let a2 := m (300+y*a3)
  let a1 := m (-120+y*a2)
  let a0 := m (20+y*a1)
  [a0,a1,a2,a3,a4]

def integralEntry (x y : Int) : Int :=
  (quotient y).zipIdx.foldl (fun acc (a,i) =>
    m (acc+div (a*x^(i+2)) (Int.ofNat (i+2)*y*Dp y))) 0

def H : List (List Int) := root.map (fun x => root.map (derivativeEntry x))
def J : List (List Int) := root.map (fun x => root.map (integralEntry x))

theorem integralTable :
    J = [[35,178,88,134,79],[142,46,6,99,32],[82,48,125,128,53],
         [139,174,138,46,29],[172,73,102,29,35]] := by decide

def dot (a b : List Int) : Int := m ((a.zipWith (·*·) b).foldl (·+·) 0)
def ij (M : List (List Int)) (i j : Nat) : Int :=
  (M[i]?.getD [])[j]?.getD 0
def pmat (M N : List (List Int)) : List (List Int) :=
  (List.range 5).map fun i => (List.range 5).map fun j =>
    dot ((List.range 5).map (fun k => ij M i k))
        ((List.range 5).map (fun k => ij N k j))

theorem anchoredInverse :
    pmat H J = [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]]
    := by decide

def profiles : List (List Int) :=
  ([1,2,3,4] : List Nat).map (fun j => root.map (fun x => m (x^j))) ++
  ([0,1,2] : List Nat).map (fun d => root.map (fun x => div (x*x*Dp x) ((x-1)^d)))

def profileRatios (h : List (List Int)) (v : List Int) : List Int :=
  (h.map (fun row => dot row v)).zipWith div v

def slopes (y : List Int) (skipped : Nat) : Int :=
  let remain := (List.range 5).filter (· != skipped)
  let i := remain[0]?.getD 0
  let j := remain[1]?.getD 0
  let k := remain[2]?.getD 0
  let x := fun j => root[j]?.getD 0
  let get := fun j => y[j]?.getD 0
  m (div (get k-get i) (x k-x i)-div (get j-get i) (x j-x i))

def witness : List (List Int) :=
  let ratios := profiles.map (profileRatios H)
  (List.range 5).map (fun skipped => ratios.map (fun v => slopes v skipped))

theorem switchTable :
    witness = [[160,162,62,143,162,62,143],[125,134,20,87,137,115,93],
               [126,24,36,48,82,123,164],[1,71,16,142,126,8,71],
               [1,71,16,142,126,8,71]] := by decide

end RKResearch.ERK12CommonRootExit

#print axioms RKResearch.ERK12CommonRootExit.splitGuard
#print axioms RKResearch.ERK12CommonRootExit.integralTable
#print axioms RKResearch.ERK12CommonRootExit.anchoredInverse
#print axioms RKResearch.ERK12CommonRootExit.switchTable
