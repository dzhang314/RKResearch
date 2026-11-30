module

public import Init

@[expose] public section

namespace RKCert.Research.ERK12.QuietLowDegreeGates

def coeff : List Int := [1,-42,420,-1680,3150,-2772,924]
def roots : List Int := [37,47,51,143,147,157]
def eval (f : List Int) (x : Int) : Int := f.foldr (fun a b => a+x*b) 0

def pick2 : List Int → List (Int × Int)
  | [] => []
  | u::us => us.map (u, ·) ++ pick2 us

def detGate (x u v : Int) : Int :=
  50*u^2*v^2-60*u*v*(u+v)*x+
    (15*(u^2+v^2)+75*u*v)*x^2-20*(u+v)*x^3+6*x^4

def gates : List Int :=
  roots.flatMap fun x => (pick2 (roots.filter (· != x))).map fun (u,v) => detGate x u v

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem LegendreSixFixed :
    roots.Nodup ∧
    roots.all (fun x => x != 0 && eval coeff x % 193 == 0) = true ∧
    (924 : Int) % 193 != 0 ∧ (3600 : Int) % 193 != 0 ∧
    gates.length = 60 ∧
    gates.foldl (fun q g => (q*g)%193) 1 = 38 := by decide

theorem quietRealCounts (a d : Nat) (hd : d ≤ 2) :
    (8 < d+2*a → d ≤ 1 → 4 ≤ a) ∧
    (9 < d+2*a → d ≤ 1 → 5 ≤ a) ∧
    (9 < d+2*a → 4 ≤ a) := by omega

theorem trueGradeBudget :
    4+7 = 11 ∧ 5+6 = 11 ∧ 2+3 = 5 ∧ 5+4 = 9 ∧
    4+5 = 9 := by decide

end RKCert.Research.ERK12.QuietLowDegreeGates
