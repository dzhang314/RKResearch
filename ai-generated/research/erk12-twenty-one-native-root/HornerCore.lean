module

public import Init

/-! Exact integer-coefficient arithmetic, portable without Mathlib. -/

@[expose] public section
namespace ERK12Native
open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

def ev {K : Type u} [CommRing K] (x : K) : List Int → K
  | [] => 0
  | a :: p => (Int.cast a : K) + x * ev x p

def add : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a+b) :: add p q

def smul (a : Int) : List Int → List Int
  | [] => []
  | b :: p => (a*b) :: smul a p

def mul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

theorem ev_add {K : Type u} [CommRing K] (x : K) (p q : List Int) :
    ev x (add p q) = ev x p + ev x q := by
  induction p generalizing q with
  | nil => simp [add,ev,AddCommMonoid.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [add,ev,Semiring.add_zero]
    | cons b q =>
      simp only [add,ev,Ring.intCast_add,ih]
      grind only

theorem ev_scale {K : Type u} [CommRing K] (x : K) (a : Int) (p : List Int) :
    ev x (smul a p) = (Int.cast a : K) * ev x p := by
  induction p with
  | nil => simp [smul,ev,Semiring.mul_zero]
  | cons b p ih =>
    change ev x ((a*b)::smul a p) = (Int.cast a : K) * ev x (b::p)
    simp only [ev,Ring.intCast_mul,ih]
    grind only

theorem ev_mul {K : Type u} [CommRing K] (x : K) (p q : List Int) :
    ev x (mul p q) = ev x p * ev x q := by
  induction p with
  | nil => simp [mul,ev,Semiring.zero_mul]
  | cons a p ih =>
    simp only [mul,ev_add,ev_scale,ev,Ring.intCast_zero,ih]
    grind only

theorem ev_shift {K : Type u} [CommRing K] (x : K) (n : Nat) (p : List Int) :
    ev x (List.replicate n 0 ++ p) = x^n * ev x p := by
  induction n with
  | zero => simp [Semiring.pow_zero,Semiring.one_mul]
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append,ev,Ring.intCast_zero,
      AddCommMonoid.zero_add,ih,Semiring.pow_succ]
    grind only

/-- Last degree shift for a monic modulus. Soundness only requires its value to be zero;
    even a bad or nonmonic modulus cannot create a false equality. -/
def step (p f : List Int) : List Int :=
  add f (smul (-f.getLastD 0) (List.replicate (f.length-p.length) 0++p))

theorem step_eval {K : Type u} [CommRing K] (x : K) (p f : List Int) (h : ev x p=0) :
    ev x (step p f) = ev x f := by
  simp [step,ev_add,ev_scale,ev_shift,h,Semiring.mul_zero,Semiring.add_zero]

private theorem ev_dropLast {K : Type u} [CommRing K] (x : K) (xs : List Int)
    (h : xs.getLastD 0=0) : ev x xs.dropLast=ev x xs := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    cases xs with
    | nil =>
      have hz : j=0 := by simpa using h
      subst j
      simp [ev,Ring.intCast_zero,Semiring.mul_zero,Semiring.add_zero]
    | cons i xs =>
      have hs : (i::xs).getLastD 0=0 := by simpa using h
      simpa only [List.dropLast_cons_cons,ev] using
        congrArg (fun v : K=>(Int.cast j : K)+x*v) (ih hs)

def drop (p : List Int) : List Int := if p.getLastD 0=0 then p.dropLast else p

theorem ev_drop {K : Type u} [CommRing K] (x : K) (p : List Int) :
    ev x (drop p)=ev x p := by
  unfold drop
  split
  · exact ev_dropLast _ _ ‹_›
  · rfl

def reduce (p : List Int) : Nat → List Int → List Int
  | 0, f => f
  | n+1, f => if f.length<p.length then f else reduce p n (drop (step p f))

theorem ev_reduce {K : Type u} [CommRing K] (x : K) (p : List Int) (hx : ev x p=0)
    (n : Nat) (f : List Int) : ev x (reduce p n f)=ev x f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    unfold reduce
    split
    · rfl
    · rw [ih,ev_drop,step_eval _ _ _ hx]

def hnum (a d : Int) : List Int → Int
  | [] => 0
  | c::cs => c*d^(cs.length+1)+a*hnum a d cs

/-- Homogenized Horner numerator for every integral or rational point. -/
theorem hnum_eq {K : Type u} [CommRing K] (x : K) (a d : Int)
    (h : x*(Int.cast d : K)=(Int.cast a : K)) (p : List Int) :
    (Int.cast (hnum a d p) : K) = ev x p * (Int.cast d : K)^p.length := by
  induction p with
  | nil => simp [hnum,ev,Ring.intCast_zero,Semiring.zero_mul]
  | cons c p ih =>
    simp only [hnum,ev,Ring.intCast_add,Ring.intCast_mul,Ring.intCast_pow,ih,List.length_cons]
    rw [Semiring.pow_succ (Int.cast d : K) p.length]
    calc
      (Int.cast c : K) * ((Int.cast d : K)^p.length * (Int.cast d : K)) + (Int.cast a : K) * (ev x p * (Int.cast d : K)^p.length)
          = ((Int.cast c : K)+x*ev x p) * ((Int.cast d : K)^p.length*(Int.cast d : K)) := by
        rw [←h]
        grind only

/-- Same-length nonnegative and nonpositive parts for a polynomial interval. -/
def pos (p : List Int) : List Int := p.map (fun a=>max a 0)
def neg (p : List Int) : List Int := p.map (fun a=>min a 0)
def lowerNum (p : List Int) (a b d : Int) : Int := hnum a d (pos p)+hnum b d (neg p)
def upperNum (p : List Int) (a b d : Int) : Int := hnum b d (pos p)+hnum a d (neg p)

theorem eval_split {K : Type u} [CommRing K] (x : K) (p : List Int) :
    ev x p = ev x (pos p)+ev x (neg p) := by
  induction p with
  | nil => simp [pos,neg,ev,AddCommMonoid.zero_add]
  | cons a p ih =>
    change (Int.cast a : K)+x*ev x p =
      (Int.cast (max a 0) : K)+x*ev x (pos p)+((Int.cast (min a 0) : K)+x*ev x (neg p))
    rw [ih]
    have em : max a 0+min a 0=a := by omega
    have ea : (Int.cast (max a 0) : K)+(Int.cast (min a 0) : K)=(Int.cast a : K) := by
      rw [←Ring.intCast_add,em]
    grind only

abbrev Pair := List Int × List Int
def pairEv {K : Type u} [CommRing K] (x s : K) (p : Pair) :=
  ev x p.1 + s*ev x p.2
def pairAdd (p q : Pair) : Pair := (add p.1 q.1,add p.2 q.2)
def pairMul (s2 : List Int) (p q : Pair) : Pair :=
  (add (mul p.1 q.1) (mul s2 (mul p.2 q.2)), add (mul p.1 q.2) (mul p.2 q.1))

theorem pairEv_add {K : Type u} [CommRing K] (x s : K) (p q : Pair) :
    pairEv x s (pairAdd p q)=pairEv x s p+pairEv x s q := by
  simp only [pairEv,pairAdd,ev_add]
  grind only

theorem pairEv_mul {K : Type u} [CommRing K] (x s : K) (s2 : List Int)
    (hs : ev x s2=s*s) (p q : Pair) :
    pairEv x s (pairMul s2 p q)=pairEv x s p*pairEv x s q := by
  simp only [pairEv,pairMul,ev_add,ev_mul,hs]
  grind only

def pairReduce (p : List Int) (steps : Nat) (a : Pair) : Pair :=
  (reduce p steps a.1,reduce p steps a.2)
theorem pairEv_reduce {K : Type u} [CommRing K] (x s : K) (p : List Int) (hp : ev x p=0)
    (n : Nat) (a : Pair) : pairEv x s (pairReduce p n a)=pairEv x s a := by
  simp only [pairEv,pairReduce,ev_reduce x p hp]

end ERK12Native
#print axioms ERK12Native.hnum_eq
#print axioms ERK12Native.ev_reduce
#print axioms ERK12Native.pairEv_mul
