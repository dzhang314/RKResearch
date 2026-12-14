module

public import RKCert.ReviewedNative.SDIRK8ACWordWitnessData
public import RKCert.ReviewedNative.SmallIntegerRootResidue
public import RKCert.ReviewedNative.IntegerPackedModularCongruence
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! Candidate leaf residues and one unit check in characteristic 19.
The transfers of the leaves to the selector tableau are separate. -/
namespace RKResearch.Certified.SDIRK8ACWordWitness.ForkGate

open IntegerPolyRootReplay
open IntegerPolyRootReplay.Packing (Expr read)

local infixl:65 " ⊞ " => Packing.Expr.plus
local infixl:65 " ⊟ " => Packing.Expr.minus
local infixl:70 " ⊠ " => Packing.Expr.times
local infixr:72 " ⊙ " => Packing.Expr.coeff

def digits : Nat → Int → ZP
  | 0, _ => []
  | n+1, a => a%19 :: digits n (a/19)

def smallS (i : Fin 5) : ZP :=
  digits (if i.val < 3 then 3 else 28)
    (![6324, 6469, 6256, 263797868812689416227271258847809988, 256728692772877448094249453855039854] i)

def smallQ (i : Fin 5) : ZP :=
  digits 28 (![161574883277374384944260266396555472, 276599880086575006113068359900481995,
    333778238476023001758952653888927082, 357857581096839160901613809392863832,
    506852472216960228108478162089083843] i)

def smallC (i : Fin 3) : ZP :=
  digits 28 (![373671757056208559007966516092482223, 453481860728384717806138203331951428,
    254197000223210151426987038389235831] i)

def smallZ : ZP := digits 2 247

def headExcept (i : Fin 5) : List (Fin 5) := (List.finRange 5).erase i
def pairs (J : List (Fin 5)) : List (Fin 5 × Fin 5) :=
  J.flatMap fun j => (J.filter (fun k => decide (j < k))).map fun k => (j,k)

def product (xs : List Expr) : Expr := xs.foldr Packing.Expr.times (.atom [1])
def total (xs : List Expr) : Expr := xs.foldr Packing.Expr.plus (.atom [])

def cofNum (S Q : Fin 5 → Expr) (z c1 c2 c3 : Expr) : Expr :=
  let t := 4 ⊙ c1 ⊞ z ⊠ (4 ⊙ c2 ⊞ 3 ⊙ (z ⊠ c3))
  total ((List.finRange 5).map fun i =>
    let J := headExcept i
    let u := t ⊞ c3 ⊠ S i
    let q := product (J.map Q)
    let v := product ((pairs J).map fun jk => S jk.1 ⊟ S jk.2)
    (if i.val % 2 = 0 then 1 else -1) ⊙ (u ⊠ u ⊠ q ⊠ v))

def smallNumerator : Expr :=
  cofNum (.atom ∘ smallS) (.atom ∘ smallQ) (.atom smallZ)
    (.atom (smallC 0)) (.atom (smallC 1)) (.atom (smallC 2))

def h : ZP := SmallResidue.reduceCoeffs 19 P
def inv : ZP := Packing.signedDigits 19 28 35903482459978646345082561769381890
def quotient : ZP := Packing.signedDigits 19 301 (-3986537986542596957861897503761418840981655495692276511557442055026146244152650632266858004328476104977182921969124835371503109810992010971595147915567225378478601118505030207940278819309977506686883388304868907275808519668355725055131862130196006534421645866261125461890420872286883097006930542854668094652915987184371797736735575111921729827703933969483532607878500985095879348665314)

def e : Expr := smallNumerator ⊠ .atom inv

def base : Nat := 2^128

def witness : Packing.ModWitness :=
  let B : Int := base
  let c := (read B e - 1 - eval h B * eval quotient B) / 19
  ⟨[1], quotient, Packing.signedDigits base 329 c⟩

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
set_option Elab.async false in
theorem checked : Packing.modCongruenceCheck 19 h e witness = true := by
  decide +kernel

theorem eval_small {R : Type*} [CommRing R] {y : R} (p : eval h y = 0) (hp : (19 : R) = 0) :
    read y smallNumerator * eval inv y = 1 := by
  have hp' : ((19 : Int) : R) = 0 := by simpa only [Int.cast_ofNat] using hp
  have eq := Packing.read_mod_congruence (w := witness) (e := e) y p hp' checked
  change read y smallNumerator * eval inv y = eval [1] y at eq
  simpa only [eval, Int.cast_one, mul_zero, add_zero] using eq

#print axioms checked
#print axioms eval_small
end RKResearch.Certified.SDIRK8ACWordWitness.ForkGate
