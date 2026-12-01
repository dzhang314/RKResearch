module

public import Init

@[expose] public section

namespace ERK12.FiveHeadFixedCoreTriple

def xi : List Int := [64,163,240,317,416]
def jacobi (x : Int) : Int :=
  132*x^5-330*x^4+300*x^3-120*x^2+20*x-1

def t (p : Int) : Int := (240*p) % 479

def g (p x : Int) : Int :=
  (xi.filter (· != p)).foldl (fun a z => (a*(x-z)) % 479) 1

def a (p : Int) : Int := (g p p+4*g p (t p)) % 479
def b (p : Int) : Int := (g p p*t p+4*g p (t p)*p) % 479
def gate (p z : Int) : Int := (b p-a p*z) % 479

def fixed : List Int :=
  xi.flatMap (fun p => (xi.filter (· != p)).map (gate p))
def special : List Int :=
  xi.flatMap (fun p => [0,1,p,t p].map (gate p))

def checksum (cs : List Int) : Int :=
  cs.foldl (fun a v => (a*v)%479) 1

theorem split :
    (List.range 20).all (fun n => 479%(n+2) != 0) = true ∧
    (0 :: 1 :: xi).Nodup ∧
    (132 : Int) % 479 ≠ 0 ∧ (2*240 : Int)%479 = 1 ∧
    xi.all (fun x => jacobi x % 479 == 0) = true := by decide

theorem fixedFirstFour :
    checksum (xi.map a) = 426 ∧
    checksum (xi.map (fun p => g p (t p))) = 24 ∧
    fixed.length = 20 ∧ checksum fixed = 179 ∧
    special.length = 20 ∧ checksum special = 403 := by decide

end ERK12.FiveHeadFixedCoreTriple
