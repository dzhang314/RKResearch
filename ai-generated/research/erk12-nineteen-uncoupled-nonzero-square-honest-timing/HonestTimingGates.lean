module

public import Init

@[expose] public section

namespace ERK12.UncoupledNonzeroSquareHonestTiming

def xi : List Int := [52, 81, 91, 101, 130]

def jacobi (x : Int) : Int :=
  132*x^5 - 330*x^4 + 300*x^3 - 120*x^2 + 20*x - 1

def jf (x : Int) : Int :=
  (-210*x^2 + 2800*x^3 - 12600*x^4 + 25200*x^5 - 23100*x^6 + 7920*x^7) % 181

-- The scaled primitive of the polynomial divided difference of F = X D.
def jq (a x : Int) : Int :=
  let q5 := (132 : Int)
  let q4 := a*q5 - 330
  let q3 := a*q4 + 300
  let q2 := a*q3 - 120
  let q1 := a*q2 + 20
  let q0 := a*q1 - 1
  (420*q0*x + 210*q1*x^2 + 140*q2*x^3 + 105*q3*x^4 + 84*q4*x^5 + 70*q5*x^6) % 181

def gate (x y a : Int) : Int :=
  (jf x * jq a y - jf y * jq a x) % 181

def pairBlock (x y : Int) : List Int :=
  (xi.filter (· != x)).map (gate x y)

def minorBlock (x y : Int) : List Int :=
  (xi.filter (fun z => z != x && z != y)).flatMap (fun z =>
    (xi.filter (fun a => a != x && a != y && a != z)).flatMap (fun a =>
      (xi.filter (fun b => b != x && b != y && b != z && b != a)).map (fun b =>
        (gate x y a * gate x z b - gate x y b * gate x z a) % 181)))

def prod181 (xs : List Int) : Int :=
  xs.foldl (fun a b => (a*b)%181) 1

def checked (length : Nat) (residue : Int) (xs : List Int) : Prop :=
  xs.length = length ∧ xs.all (· != 0) = true ∧ prod181 xs = residue

instance (length : Nat) (residue : Int) (xs : List Int) :
    Decidable (checked length residue xs) :=
  inferInstanceAs (Decidable (xs.length = length ∧ xs.all (· != 0) = true ∧
    prod181 xs = residue))

theorem split :
    (List.range 12).all (fun n => 181 % (n+2) != 0) = true ∧
    (0 :: 1 :: xi).Nodup ∧ (132 : Int) % 181 ≠ 0 ∧ (420 : Int) % 181 ≠ 0 ∧
    xi.all (fun x => jacobi x % 181 == 0 && jf x != 0) = true := by decide

-- The 20 ordered pairs below are precisely the distinct pair indices.
theorem indices :
    xi.flatMap (fun x => (xi.filter (· != x)).map (fun y => (x,y))) =
    [(52,81),(52,91),(52,101),(52,130),(81,52),(81,91),(81,101),(81,130),
     (91,52),(91,81),(91,101),(91,130),(101,52),(101,81),(101,91),(101,130),
     (130,52),(130,81),(130,91),(130,101)] := by decide

-- Check four contacts or six minors at a time, retaining stock default limits.
theorem pairs :
    checked 4 66 (pairBlock 52 81) ∧ checked 4 166 (pairBlock 52 91) ∧
    checked 4 111 (pairBlock 52 101) ∧ checked 4 172 (pairBlock 52 130) ∧
    checked 4 22 (pairBlock 81 52) ∧ checked 4 99 (pairBlock 81 91) ∧
    checked 4 65 (pairBlock 81 101) ∧ checked 4 66 (pairBlock 81 130) ∧
    checked 4 76 (pairBlock 91 52) ∧ checked 4 29 (pairBlock 91 81) ∧
    checked 4 90 (pairBlock 91 101) ∧ checked 4 116 (pairBlock 91 130) ∧
    checked 4 154 (pairBlock 101 52) ∧ checked 4 126 (pairBlock 101 81) ∧
    checked 4 24 (pairBlock 101 91) ∧ checked 4 45 (pairBlock 101 130) ∧
    checked 4 54 (pairBlock 130 52) ∧ checked 4 5 (pairBlock 130 81) ∧
    checked 4 58 (pairBlock 130 91) ∧ checked 4 48 (pairBlock 130 101) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

theorem minors :
    checked 6 137 (minorBlock 52 81) ∧ checked 6 165 (minorBlock 52 91) ∧
    checked 6 79 (minorBlock 52 101) ∧ checked 6 178 (minorBlock 52 130) ∧
    checked 6 148 (minorBlock 81 52) ∧ checked 6 14 (minorBlock 81 91) ∧
    checked 6 170 (minorBlock 81 101) ∧ checked 6 121 (minorBlock 81 130) ∧
    checked 6 45 (minorBlock 91 52) ∧ checked 6 38 (minorBlock 91 81) ∧
    checked 6 45 (minorBlock 91 101) ∧ checked 6 169 (minorBlock 91 130) ∧
    checked 6 70 (minorBlock 101 52) ∧ checked 6 126 (minorBlock 101 81) ∧
    checked 6 121 (minorBlock 101 91) ∧ checked 6 14 (minorBlock 101 130) ∧
    checked 6 34 (minorBlock 130 52) ∧ checked 6 62 (minorBlock 130 81) ∧
    checked 6 16 (minorBlock 130 91) ∧ checked 6 14 (minorBlock 130 101) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

theorem totals :
    prod181 [66,166,111,172,22,99,65,66,76,29,90,116,154,126,24,45,54,5,58,48]
      = 170 ∧
    prod181 [137,165,79,178,148,14,170,121,45,38,45,169,70,126,121,14,34,62,16,14]
      = 42 := by decide

end ERK12.UncoupledNonzeroSquareHonestTiming
