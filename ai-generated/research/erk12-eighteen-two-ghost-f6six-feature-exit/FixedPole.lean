module

public import Init

@[expose] public section
namespace RKResearch.ERK12TwoGhostFeatureExit

set_option maxRecDepth 32768
set_option maxHeartbeats 0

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
    root.Nodup ∧ root.map D=[0,0,0,0,0] ∧ m 132≠0 ∧
    root.all (fun x => x != 0 && x != 1 && Dp x != 0)=true := by decide

def derivativeEntry (x y : Int) : Int :=
  if x=y then m (div 2 x + div (Dpp x) (2*Dp x))
  else div (x*x*Dp x) (y*y*Dp y*(x-y))

def derivativeSquaredEntry (x y : Int) : Int :=
  m (root.foldl (fun s t => s+derivativeEntry x t*derivativeEntry t y) 0)

def ratio (x y : Int) : Int :=
  div (derivativeSquaredEntry x y) (derivativeEntry x y)

def allRatios : List (List Int) :=
  root.map fun y => (root.filter (· != y)).map (fun x => ratio x y)

def poleRatios : List (List Int) :=
  root.map fun y => (root.filter (· != y)).map
    (fun x => m (div 2 (1-x)-div 2 (x-y)+div 2 y))

theorem doublePoleTable :
    allRatios = [[52,62,179,130],[165,116,170,179],[173,63,116,62],
                 [38,172,63,52],[143,38,173,165]] ∧
    allRatios=poleRatios ∧
    allRatios.all (fun row => decide row.Nodup)=true := by decide

open Lean

/-- Evaluating the cleared constant-ratio identity at the fixed endpoint
leaves the nonzero read 2(1-a), independently of the candidate constant. -/
theorem endpointRead {R : Type u} [Grind.CommRing R] (a c : R) :
    2*(1-a)-2*(1-1)+(c*(1-1))*(1-a)=2*(1-a) := by grind only

end RKResearch.ERK12TwoGhostFeatureExit

#print axioms RKResearch.ERK12TwoGhostFeatureExit.splitGuard
#print axioms RKResearch.ERK12TwoGhostFeatureExit.doublePoleTable
#print axioms RKResearch.ERK12TwoGhostFeatureExit.endpointRead
