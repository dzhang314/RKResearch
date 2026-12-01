module

public import Init

@[expose] public section

namespace RKResearch.ERK12.AlignedSixHeadCommonQuadratic

set_option maxRecDepth 6500
set_option maxHeartbeats 8000000

def roots : List Int := [52,81,91,101,130]
def sites : List Int := roots ++ [1]
def jacobi : List Int := [-1,20,-120,300,-330,132]

def eval (p : List Int) (x : Int) : Int :=
  ((List.range p.length).map (fun i => p[i]?.getD 0 * x^i)).sum

def rootCheck : Bool :=
  roots.length == 5 && roots.Nodup && (132 : Int) % 181 != 0 &&
  roots.all (fun x => x != 0 && x != 1 && eval jacobi x % 181 == 0)

theorem splitJacobi : rootCheck = true := by decide

def moment (z x : Int) (j : Nat) : Int :=
  (60 / Int.ofNat (j+2))*x^(j+2)-z*(60 / Int.ofNat (j+1))*x^(j+1)

def commonValue (z x k : Int) : Int :=
  let a := moment z x 1
  let b := moment z x 2
  let c := moment z x 3
  let d := moment z x 4
  ((a*c-b*b)*k*k+(b*c-a*d)*k+(b*d-c*c)) % 181

def minor (z x y : Int) (j k l : Nat) : Int :=
  let a := moment z x j
  let b := moment z y j
  let c := x^j
  let d := moment z x k
  let e := moment z y k
  let f := x^k
  let g := moment z x l
  let h := moment z y l
  let i := x^l
  (a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)) % 181

def pivot (z x y : Int) : Int :=
  ([minor z x y 1 2 3, minor z x y 1 2 4,
    minor z x y 1 3 4, minor z x y 2 3 4].find? (· != 0)).getD 0

def cramerGates : List Int :=
  roots.flatMap (fun z => (sites.filter (· != z)).flatMap (fun x =>
    (0::sites).map (fun k => commonValue z x k)))

def pivotGates : List Int :=
  roots.flatMap (fun z => (sites.filter (· != z)).flatMap (fun x =>
    (sites.filter (fun y => y != z && y != x)).map (fun y => pivot z x y)))

def product (xs : List Int) : Int := xs.foldl (fun a b => (a*b)%181) 1

theorem exactCramer : cramerGates.length = 175 ∧ product cramerGates = 131 := by decide
theorem exactPrimRank : pivotGates.length = 100 ∧ product pivotGates = 136 := by decide

end RKResearch.ERK12.AlignedSixHeadCommonQuadratic
