module

public import Init

@[expose] public section

namespace RKResearch.ERK12TwoCompletion

set_option maxRecDepth 16384
set_option maxHeartbeats 0

def modP (x : Int) : Int := x % 181

def powLoop : Nat → Nat → Int → Int → Int
  | 0, _, _, z => z
  | fuel + 1, exponent, base, z =>
    if exponent == 0 then z
    else powLoop fuel (exponent / 2) (modP (base * base))
      (if exponent % 2 == 1 then modP (z * base) else z)

def power (x : Int) (n : Nat) : Int := powLoop 12 n (modP x) 1

def modInverse (x : Int) : Int := power x 179

def roots : List Int := [52,81,91,101,130]

def D (x : Int) : Int := modP (-1+x*(20+x*(-120+x*(300+x*(-330+132*x)))))

def others (a : Int) : List Int := roots.filter (· != a)

def coefficient (p : List Int) (i : Nat) : Int := p[i]?.getD 0

def multiplyLinear (p : List Int) (a : Int) : List Int :=
  (List.range (p.length + 1)).map fun i =>
    modP ((if i == 0 then 0 else coefficient p (i - 1)) - a * coefficient p i)

def derivative (a : Int) : Int :=
  (others a).foldl (fun d y => modP (d * (a - y))) 132

def cardinalDenominator (a : Int) : Int :=
  (others a).foldl (fun d y => modP (d * (a - y))) a

def integral (row label : Int) : Int :=
  let p := (others label).foldl multiplyLinear [0,1]
  let value := p.zipIdx.foldl (fun s (a,i) =>
    modP (s + a * power row (i + 1) * modInverse (Int.ofNat (i + 1)))) 0
  modP (value * modInverse (cardinalDenominator label))

def sMoment (gamma delta : Int) (k : Nat) : Int :=
  roots.foldl (fun s x =>
    modP (s + integral delta x * modInverse (derivative x * integral gamma x) *
      (x - gamma) * power x k)) 0

def determinant (gamma delta : Int) : Int :=
  modP (sMoment gamma delta 0 * sMoment gamma delta 2 - (sMoment gamma delta 1)^2)

def determinantList : List Int :=
  roots.flatMap fun gamma => (others gamma).map fun delta => determinant gamma delta

def integralList : List Int :=
  roots.flatMap fun row => roots.map fun label => integral row label

theorem splitPrimeTrial :
    (13 : Nat)^2 < 181 ∧ 181 < (14 : Nat)^2 ∧
    (List.range 12).all (fun d => (181 : Nat) % (d + 2) != 0) = true := by decide

theorem splitGuards :
    roots.Nodup ∧ roots.map D = [0,0,0,0,0] ∧ modP 132 ≠ 0 ∧
    roots.all (fun x => x != 0 && x != 1 && derivative x != 0 &&
      cardinalDenominator x != 0) = true := by decide

theorem allIntegralUnits :
    integralList.length = 25 ∧ integralList.all (· != 0) = true ∧
    integralList.foldl (fun a b => modP (a*b)) 1 = 149 := by decide

theorem allOrderedCompletions :
    determinantList =
      [158,6,121,99,152,45,87,90,116,73,59,15,42,52,70,162,29,25,135,90] ∧
    determinantList.all (· != 0) = true ∧
    determinantList.foldl (fun a b => modP (a*b)) 1 = 8 := by decide

theorem saturatedHeadLabels (r u m n : Nat) (hm : m + 1 = r + u)
    (hn : n + u ≤ m + 3) (hlo : r + 2 ≤ n) : n = r + 2 := by omega

theorem twoCompletionsPaid (r h k : Nat) (hh : h + 3 ≤ r)
    (hearly : h + k ≥ r + 1) : 4 ≤ k := by omega

theorem onlyOneExtraMark (r s k h : Nat)
    (hs : s = 3) (hcut : k + s + 1 = r) (hmax : h + 3 ≤ r)
    (hused : k ≤ h) : h - k ≤ 1 := by omega

end RKResearch.ERK12TwoCompletion

#print axioms RKResearch.ERK12TwoCompletion.splitPrimeTrial
#print axioms RKResearch.ERK12TwoCompletion.splitGuards
#print axioms RKResearch.ERK12TwoCompletion.allIntegralUnits
#print axioms RKResearch.ERK12TwoCompletion.allOrderedCompletions
#print axioms RKResearch.ERK12TwoCompletion.saturatedHeadLabels
#print axioms RKResearch.ERK12TwoCompletion.twoCompletionsPaid
#print axioms RKResearch.ERK12TwoCompletion.onlyOneExtraMark
