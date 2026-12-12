module

public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-! Integer quadratic-pair powers and the shared high-band weight
table for the two first quadratic centres. Each closed check is
one multiplication of two literal integer pairs. -/
namespace RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace

abbrev QuadraticPair := ℤ × ℤ

def quadraticPairMul (d : ℤ) (p q : QuadraticPair) : QuadraticPair :=
  (p.1*q.1+d*(p.2*q.2),p.1*q.2+p.2*q.1)

def quadraticPairPower (d : ℤ) (p : QuadraticPair) : ℕ → QuadraticPair
  | 0 => (1,0)
  | n+1 => quadraticPairMul d (quadraticPairPower d p n) p

def quadraticPairValue {R : Type*} [CommRing R] (x : R) (p : QuadraticPair) : R :=
  (p.1:R)+(p.2:R)*x

private theorem quadratic_pair_mul_assoc (d : ℤ) (p q r : QuadraticPair) :
    quadraticPairMul d (quadraticPairMul d p q) r=
      quadraticPairMul d p (quadraticPairMul d q r) := by
  apply Prod.ext <;> simp only [quadraticPairMul] <;> ring

theorem quadratic_pair_power_add (d : ℤ) (p : QuadraticPair) (m n : ℕ) :
    quadraticPairPower d p (m+n)=
      quadraticPairMul d (quadraticPairPower d p m) (quadraticPairPower d p n) := by
  induction n with
  | zero => simp [quadraticPairPower,quadraticPairMul]
  | succ n ih =>
    change quadraticPairMul d (quadraticPairPower d p (m+n)) p=
      quadraticPairMul d (quadraticPairPower d p m) (quadraticPairMul d (quadraticPairPower d p n) p)
    rw [ih,quadratic_pair_mul_assoc]

theorem quadratic_pair_value_mul {R : Type*} [CommRing R] (d : ℤ) (x : R)
    (hx : x^2=(d:R)) (p q : QuadraticPair) :
    quadraticPairValue x (quadraticPairMul d p q)=
      quadraticPairValue x p*quadraticPairValue x q := by
  simp only [quadraticPairValue,quadraticPairMul,Int.cast_add,Int.cast_mul]
  linear_combination -((p.2:R)*(q.2:R))*hx

theorem quadratic_pair_value_power {R : Type*} [CommRing R] (d : ℤ) (x : R)
    (hx : x^2=(d:R)) (p : QuadraticPair) (n : ℕ) :
    quadraticPairValue x (quadraticPairPower d p n)=(quadraticPairValue x p)^n := by
  induction n with
  | zero => simp [quadraticPairPower,quadraticPairValue]
  | succ n ih =>
    change quadraticPairValue x (quadraticPairMul d (quadraticPairPower d p n) p)=
      (quadraticPairValue x p)^(n+1)
    rw [quadratic_pair_value_mul d x hx,ih,pow_succ]

private theorem quadratic_pair_cell {d : ℤ} {p l r out : QuadraticPair} {m n : ℕ}
    (hl : quadraticPairPower d p m=l) (hr : quadraticPairPower d p n=r)
    (cell : quadraticPairMul d l r=out) : quadraticPairPower d p (m+n)=out :=
  (quadratic_pair_power_add d p m n).trans ((congrArg₂ (quadraticPairMul d) hl hr).trans cell)

private theorem quadratic_pair_value_of {R : Type*} [CommRing R] (d : ℤ) (x : R)
    (hx : x^2=(d:R)) {p q : QuadraticPair} {n : ℕ} (h : quadraticPairPower d p n=q) :
    (quadraticPairValue x p)^n=quadraticPairValue x q := by
  rw [←quadratic_pair_value_power d x hx p n,h]

private theorem opening1 : quadraticPairPower 2 (1,1) 1=(1,1) := by decide
private theorem opening2 : quadraticPairPower 2 (1,1) 2=(3,2) :=
  quadratic_pair_cell opening1 opening1 (by decide)
private theorem opening4 : quadraticPairPower 2 (1,1) 4=(17,12) :=
  quadratic_pair_cell opening2 opening2 (by decide)
private theorem opening8 : quadraticPairPower 2 (1,1) 8=(577,408) :=
  quadratic_pair_cell opening4 opening4 (by decide)
private theorem opening16 : quadraticPairPower 2 (1,1) 16=(665857,470832) :=
  quadratic_pair_cell opening8 opening8 (by decide)
private theorem opening17 : quadraticPairPower 2 (1,1) 17=(1607521,1136689) :=
  quadratic_pair_cell opening16 opening1 (by decide)
private theorem opening18 : quadraticPairPower 2 (1,1) 18=(3880899,2744210) :=
  quadratic_pair_cell opening16 opening2 (by decide)

private theorem centre1 : quadraticPairPower 3 (2,1) 1=(2,1) := by decide
private theorem centre2 : quadraticPairPower 3 (2,1) 2=(7,4) :=
  quadratic_pair_cell centre1 centre1 (by decide)
private theorem centre4 : quadraticPairPower 3 (2,1) 4=(97,56) :=
  quadratic_pair_cell centre2 centre2 (by decide)
private theorem centre6 : quadraticPairPower 3 (2,1) 6=(1351,780) :=
  quadratic_pair_cell centre4 centre2 (by decide)
private theorem centre7 : quadraticPairPower 3 (2,1) 7=(5042,2911) :=
  quadratic_pair_cell centre6 centre1 (by decide)
private theorem centre8 : quadraticPairPower 3 (2,1) 8=(18817,10864) :=
  quadratic_pair_cell centre4 centre4 (by decide)
private theorem centre9 : quadraticPairPower 3 (2,1) 9=(70226,40545) :=
  quadratic_pair_cell centre8 centre1 (by decide)

private theorem centre_odd7 : quadraticPairMul 3 (5042,2911) (3,1)=(23859,13775) := by decide
private theorem centre_odd8 : quadraticPairMul 3 (18817,10864) (3,1)=(89043,51409) := by decide

def quadraticHighOpeningPair : Bool → QuadraticPair
  | false => (1607521,1136689)
  | true => (3880899,2744210)

noncomputable def quadraticHighCentrePower {K : Type*} [Field K] (b : K) : Fin 5 → K :=
  ![(3/2:K)^7*quadraticPairValue b (5042,2911),
    ((3/2:K)^7/2)*quadraticPairValue b (23859,13775),
    (3/2:K)^8*quadraticPairValue b (18817,10864),
    ((3/2:K)^8/2)*quadraticPairValue b (89043,51409),
    (3/2:K)^9*quadraticPairValue b (70226,40545)]

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem quadratic_high_opening_power_read (a : K) (ha : a^2=2) (late : Bool) :
    (1+a)^(if late then 18 else 17)=quadraticPairValue a (quadraticHighOpeningPair late) := by
  have h : a^2=((2:ℤ):K) := by simpa using ha
  have av : quadraticPairValue a (1,1)=1+a := by norm_num [quadraticPairValue]
  cases late
  · change (1+a)^17=quadraticPairValue a (1607521,1136689)
    simpa only [av] using (quadratic_pair_value_of 2 a h opening17)
  · change (1+a)^18=quadraticPairValue a (3880899,2744210)
    simpa only [av] using (quadratic_pair_value_of 2 a h opening18)

theorem quadratic_high_centre_power_read (b : K) (hb : b^2=3) (j : Fin 5) :
    ((3+b)/2)^(14+j.val)=quadraticHighCentrePower b j := by
  let c := (3+b)/2
  have h : b^2=((3:ℤ):K) := by simpa using hb
  have bv : quadraticPairValue b (2,1)=2+b := by norm_num [quadraticPairValue]
  have b3 : quadraticPairValue b (3,1)=3+b := by norm_num [quadraticPairValue]
  have b7 : (2+b)^7=quadraticPairValue b (5042,2911) := by
    simpa only [bv] using (quadratic_pair_value_of 3 b h centre7)
  have b8 : (2+b)^8=quadraticPairValue b (18817,10864) := by
    simpa only [bv] using (quadratic_pair_value_of 3 b h centre8)
  have b9 : (2+b)^9=quadraticPairValue b (70226,40545) := by
    simpa only [bv] using (quadratic_pair_value_of 3 b h centre9)
  have c2 : c^2=(3/2:K)*(2+b) := by
    unfold c
    linear_combination (1/4:K)*hb
  have even (m : ℕ) : c^(2*m)=(3/2:K)^m*(2+b)^m := by
    rw [pow_mul,c2,mul_pow]
  have c14 : c^14=(3/2:K)^7*quadraticPairValue b (5042,2911) := by
    change c^(2*7)=_
    rw [even,b7]
  have c16 : c^16=(3/2:K)^8*quadraticPairValue b (18817,10864) := by
    change c^(2*8)=_
    rw [even,b8]
  have c18 : c^18=(3/2:K)^9*quadraticPairValue b (70226,40545) := by
    change c^(2*9)=_
    rw [even,b9]
  have c15 : c^15=((3/2:K)^7/2)*quadraticPairValue b (23859,13775) := by
    calc
      c^15 = c^14*c := pow_succ c 14
      _ = _ := by
        rw [c14,←centre_odd7,quadratic_pair_value_mul 3 b h,b3]
        unfold c
        ring
  have c17 : c^17=((3/2:K)^8/2)*quadraticPairValue b (89043,51409) := by
    calc
      c^17 = c^16*c := pow_succ c 16
      _ = _ := by
        rw [c16,←centre_odd8,quadratic_pair_value_mul 3 b h,b3]
        unfold c
        ring
  fin_cases j
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18

def quadraticHighCentreIndex (late : Bool) (k : Fin 4) : Fin 5 :=
  ⟨(if late then 4 else 3)-k.val,(Nat.sub_le _ _).trans_lt (by cases late <;> decide)⟩

/-- The signed diagonal heads are left separate. This is just
the common algebraic power in the original outer offsets 17, 18. -/
theorem quadratic_high_outer_power_read (a b : K) (ha : a^2=2) (hb : b^2=3)
    (late : Bool) (k : Fin 4) :
    (1+a)^(if late then 18 else 17)*((3+b)/2)^((if late then 18 else 17)-k.val)=
      quadraticPairValue a (quadraticHighOpeningPair late)*
        quadraticHighCentrePower b (quadraticHighCentreIndex late k) := by
  have e : (if late then 18 else 17)-k.val=14+(quadraticHighCentreIndex late k).val := by
    cases late <;> fin_cases k <;> rfl
  rw [quadratic_high_opening_power_read a ha late,e,quadratic_high_centre_power_read b hb]

end RKResearch.Certified.Graded.DepthNine.Legendre.CleanOpening.NearZeroQuadraticFace
