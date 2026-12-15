module

public import RKCert.ReviewedNative.RootedWordScalar
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The actual strict hop and marked clock on the ordinary order-eight tableau. -/
namespace RKResearch.Certified.Graded.SDIRKEightDepth
open RKResearch SDIRKSix ScalarWordMoments
open scoped Matrix
variable {K : Type*} [Field K] {s : ℕ}

def hop (g : K) : Op K := .sub .prim (.scale g .ident)
def hp (g : K) : ℕ → Op K
  | 0 => .ident
  | n+1 => .mul (hop g) (hp g n)

def asix (g : K) (r : ℕ) : K := 6*g+(r:K)*(1-2*g)
def mark (g : K) (r : ℕ) : Op K := .sub (.scale 6 .clock) (.scale (asix g r) .ident)
def single (g : K) (r : ℕ) : Op K := .mul (hp g (6-r)) (.mul .clock (hp g r))
def pair (g : K) (r t : ℕ) : Op K :=
  .mul (hp g (6-t)) (.mul (mark g t) (.mul (hp g (t-r-1)) (.mul (mark g r) (hp g r))))

def L (g : K) : K := 1-56*g+1176*g^2-11760*g^3+58800*g^4-141120*g^5+141120*g^6-40320*g^7
def M (g : K) : K := 1-42*g+630*g^2-4200*g^3+12600*g^4-15120*g^5+5040*g^6
def P (g : K) : K := 8-336*g+4480*g^2-22848*g^3+40320*g^4-13440*g^5

/-- Literal identities, not conditions imposed on a candidate. -/
theorem eval_hop (A : Matrix (Fin s) (Fin s) K) (g : K) (v : Fin s → K) :
    Op.eval A (hop g) v = mat A v - g • v := rfl

theorem eval_mark (A : Matrix (Fin s) (Fin s) K) (g : K) (r : ℕ) (v : Fin s → K) (i : Fin s) :
    Op.eval A (mark g r) v i = (6*nodes A i-asix g r)*v i := by
  change 6*(nodes A i * v i) - asix g r * v i = _
  ring

@[simp] theorem height_hp (g : K) (n : ℕ) : Op.height (hp g n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [hp, Op.height, hop, ih, Nat.add_comm]

theorem single_paid (g : K) {r : ℕ} (hr : r ≤ 6) : Op.height (single g r)+1 ≤ 8 := by
  simp only [single, Op.height, height_hp]
  omega

theorem pair_paid (g : K) {r t : ℕ} (hrt : r<t) (ht : t≤6) : Op.height (pair g r t)+1 ≤ 8 := by
  simp only [pair, mark, Op.height, height_hp]
  omega

end RKResearch.Certified.Graded.SDIRKEightDepth
