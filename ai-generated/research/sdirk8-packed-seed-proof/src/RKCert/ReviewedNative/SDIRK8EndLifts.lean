module

public import RKCert.ReviewedNative.SDIRK8WordPackets

@[expose] public section

/-! The two boundary lifts, their model primitives, and the single
two-by-two comparison needed at the center of a seven-letter word. -/
namespace RKResearch.Certified.SDIRK8WordPackets

open scoped Matrix BigOperators

variable {K : Type*} [Field K]

def liftF (x g : K) : K :=
  -18 + 33*x - (19/2)*x^2 + (2/3)*x^3 + ((17/6)*x-9)*g

def liftG (a x g : K) : K :=
  (x-a)*(18 - 15*x + 2*x^2 - 5*g)

def lift (x g : Fin 10 → K) (a : K) : Bool → Fin 10 → K
  | false, i => liftF (x i) (g i)
  | true, i => liftG a (x i) (g i)

def primitiveLift (a : K) : Bool → K → K
  | false, x => -18*x + (33/2)*x^2 - (19/6)*x^3 + (1/6)*x^4
  | true, x => -18*a*x + ((18+15*a)/2)*x^2 - ((15+2*a)/3)*x^3 + (1/2)*x^4

def CenterMatch (B : Matrix (Fin 10) (Fin 10) K) (b x g : Fin 10 → K) (a : K) : Prop :=
  ∀ i j : Bool, read b (lift x g a i) (B *ᵥ lift x g a j) =
    read b (lift x g a i) (fun k => primitiveLift a j (x k))

/-- Only the last row uses two defects. Its powers are ordinary, not
centered: the odd centered powers cancel by reflection. -/
structure PacketMoments (b x g : Fin 10 → K) (z : K) : Prop where
  weight : ∀ i, b i.rev = b i
  mirror : ∀ i, x i.rev = z - x i
  plain : ∀ n : ℕ, n ≤ 7 → (∑ i, b i*x i^n) = z^n / ((n+1 : ℕ) : K)
  single : ∀ n : ℕ, n ≤ 5 → (∑ i, b i*g i*x i^n) = 0
  double : ∀ n : ℕ, n ≤ 3 → (∑ i, b i*(g i.rev*g i)*x i^n) = 0

end RKResearch.Certified.SDIRK8WordPackets
