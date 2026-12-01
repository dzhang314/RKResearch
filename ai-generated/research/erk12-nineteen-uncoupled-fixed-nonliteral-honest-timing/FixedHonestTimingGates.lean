module

public import Init

@[expose] public section

namespace ERK12.UncoupledFixedNonliteralHonestTiming

def xi : List Int := [64, 163, 240, 317, 416]

def jacobi (x : Int) : Int :=
  132*x^5 - 330*x^4 + 300*x^3 - 120*x^2 + 20*x - 1

def jf (x : Int) : Int :=
  (-210*x^2 + 2800*x^3 - 12600*x^4 + 25200*x^5 - 23100*x^6 + 7920*x^7) % 479

def jq (a x : Int) : Int :=
  let q5 := (132 : Int)
  let q4 := a*q5 - 330
  let q3 := a*q4 + 300
  let q2 := a*q3 - 120
  let q1 := a*q2 + 20
  let q0 := a*q1 - 1
  (420*q0*x + 210*q1*x^2 + 140*q2*x^3 + 105*q3*x^4 + 84*q4*x^5 + 70*q5*x^6) % 479

def numerator (x y a : Int) : Int :=
  (jf x * jq a y - jf y * jq a x) % 479

def block (x y : Int) : List Int :=
  (xi.filter (fun z => z != x && z != y)).flatMap (fun z =>
    (xi.filter (fun b => b != x && b != y && b != z)).map (fun b =>
      (numerator x y z * numerator x z b - numerator x y b * numerator x z z) % 479))

def prod479 (xs : List Int) : Int := xs.foldl (fun a b => (a*b)%479) 1

def checked (x y r : Int) : Prop :=
  (block x y).length = 6 ∧ (block x y).all (· != 0) = true ∧ prod479 (block x y) = r

instance (x y r : Int) : Decidable (checked x y r) :=
  inferInstanceAs (Decidable ((block x y).length = 6 ∧ (block x y).all (· != 0) = true ∧
    prod479 (block x y) = r))

theorem split :
    (List.range 20).all (fun n => 479 % (n+2) != 0) = true ∧
    (0 :: 1 :: xi).Nodup ∧ (132 : Int) % 479 ≠ 0 ∧ (420 : Int) % 479 ≠ 0 ∧
    xi.all (fun x => jacobi x % 479 == 0 && jf x != 0) = true := by decide

theorem indices :
    xi.flatMap (fun x => (xi.filter (· != x)).map (fun y => (x,y))) =
    [(64,163),(64,240),(64,317),(64,416),(163,64),(163,240),(163,317),(163,416),
     (240,64),(240,163),(240,317),(240,416),(317,64),(317,163),(317,240),(317,416),
     (416,64),(416,163),(416,240),(416,317)] := by decide

theorem minors :
    checked 64 163 436 ∧ checked 64 240 5 ∧ checked 64 317 225 ∧ checked 64 416 384 ∧
    checked 163 64 70 ∧ checked 163 240 249 ∧ checked 163 317 171 ∧ checked 163 416 3 ∧
    checked 240 64 121 ∧ checked 240 163 463 ∧ checked 240 317 78 ∧ checked 240 416 85 ∧
    checked 317 64 262 ∧ checked 317 163 268 ∧ checked 317 240 127 ∧ checked 317 416 199 ∧
    checked 416 64 35 ∧ checked 416 163 99 ∧ checked 416 240 26 ∧ checked 416 317 124 :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

theorem total :
    prod479 [436,5,225,384,70,249,171,3,121,463,78,85,262,268,127,199,35,99,26,124]
      = 147 := by decide

end ERK12.UncoupledFixedNonliteralHonestTiming
