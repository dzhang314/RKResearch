module

public import RKCert.ReviewedNative.IndexedBilinearReceipts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! Transfer a raw bilinear expression to shared scalar representatives, including
zero representatives and opposite product orientations. Only the explicitly
nonzero natural scale is cancelled; no tableau coefficient is divided out. -/
namespace RKResearch.Certified.IndexedBilinearReceipts

structure Ratio where
  index : Nat
  numerator : ℤ
  denominator : Nat
deriving DecidableEq

variable {K : Type*} [Field K]

def Ratio.value (r : Ratio) (a : Nat → K) : K :=
  (r.numerator : K)*a r.index/(r.denominator : K)

def Ratio.cleared (r : Ratio) (N : Nat) : ℤ :=
  r.numerator*(N/r.denominator : Nat)

def Ratio.covers (r : Ratio) (N : Nat) : Bool :=
  decide (r.denominator*(N/r.denominator)=N)

theorem Ratio.cleared_sound [CharZero K] (r : Ratio) (N : Nat) (hN : N ≠ 0)
    (hr : r.covers N=true) (a : Nat → K) :
    (r.cleared N : K)*a r.index=(N : K)*r.value a := by
  have hv : r.denominator*(N/r.denominator)=N := of_decide_eq_true hr
  have hn : r.denominator ≠ 0 := by
    intro h
    exact hN (by simpa only [h,zero_mul] using hv.symm)
  have hu : (r.denominator : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hk : (r.denominator : K)*((N/r.denominator : Nat) : K)=(N : K) := by exact_mod_cast hv
  rw [← hk]
  simp only [Ratio.cleared,Int.cast_mul,Int.cast_natCast,Ratio.value]
  field_simp [hu]

def clearTerm (s : Nat → Ratio) (N : Nat) (m : Monomial) : Monomial :=
  ⟨m.coefficient*(s m.left).cleared N*(s m.right).cleared N,(s m.left).index,(s m.right).index⟩

def scaleTerm (c : ℤ) (m : Monomial) : Monomial := ⟨c*m.coefficient,m.left,m.right⟩

theorem read_scaleTerm (a : Nat → K) (c : ℤ) (xs : List Monomial) :
    read a (xs.map (scaleTerm c))=(c : K)*read a xs := by
  induction xs with
  | nil => simp [read]
  | cons m xs ih =>
    simp only [List.map_cons,read,ih,scaleTerm,Monomial.value,Int.cast_mul]
    ring

def covered (s : Nat → Ratio) (N : Nat) (m : Monomial) : Bool :=
  (s m.left).covers N && (s m.right).covers N

theorem read_cleared [CharZero K] (s : Nat → Ratio) (N : Nat) (hN : N ≠ 0)
    (a : Nat → K) (xs : List Monomial) (h : xs.all (covered s N)=true) :
    read a (xs.map (clearTerm s N))=(N : K)^2*read (fun i => (s i).value a) xs := by
  induction xs with
  | nil => simp [read]
  | cons m xs ih =>
    obtain ⟨hHead,hTail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hHead
    have l := (s m.left).cleared_sound N hN hl a
    have r := (s m.right).cleared_sound N hN hr a
    rw [List.map_cons,read,ih hTail,read]
    simp only [clearTerm,Monomial.value,Int.cast_mul]
    calc
      _ = (m.coefficient : K)*((s m.left).cleared N*a (s m.left).index)*
          ((s m.right).cleared N*a (s m.right).index) +
          (N : K)^2*read (fun i => (s i).value a) xs := by ring
      _ = _ := by rw [l,r]; ring

structure Payment where
  index : Nat
  coefficient : ℤ
deriving DecidableEq

def agrees (s : Nat → Ratio) (N nullIndex : Nat) (xs : List Monomial)
    (target : Nat → List Monomial) (p : Payment) : Bool :=
  xs.all (covered s N) && congruent nullIndex (xs.map (clearTerm s N))
    ((target p.index).map (scaleTerm p.coefficient))

theorem agrees_sound [CharZero K] (s : Nat → Ratio) (N nullIndex : Nat)
    (hN : N ≠ 0) (a : Nat → K) (hz : a nullIndex=0) (xs : List Monomial)
    (target : Nat → List Monomial) (p : Payment) (h : agrees s N nullIndex xs target p=true)
    (fine : read a (target p.index)=0) : read (fun i => (s i).value a) xs=0 := by
  obtain ⟨hc,hf⟩ := Bool.and_eq_true_iff.mp h
  have q := congruent_sound a nullIndex hz _ _ hf
  rw [read_cleared s N hN a xs hc,read_scaleTerm,fine,mul_zero] at q
  exact (mul_eq_zero.mp q).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN))

end RKResearch.Certified.IndexedBilinearReceipts
